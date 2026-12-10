/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron
public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerronSimplex
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# The growth rate of a source–sink metapopulation as a variational formula

A species lives on finitely many habitat patches with discrete, non-overlapping generations and
no density dependence. An individual in patch $i$ leaves on average $m_i > 0$ offspring, and each
offspring moves from patch $i$ to patch $j$ with probability $d_{ij}$; the dispersal matrix
$D = (d_{ij})$ is the transition matrix of the *random disperser*, a Markov chain on the patches.
When $D$ is irreducible, the mean matrix $A = (m_i d_{ij})$, that is $\operatorname{diag}(m)\,D$,
has an eigenvector with positive entries, and its eigenvalue $\rho > 0$, the Perron root of $A$,
is the spectral radius of $A$ and the growth rate of the metapopulation. Bansaye and Lambert write
$\log\rho$ as the best trade-off between the reward $R(f) = \sum_i f_i \log m_i$ of occupancy
frequencies $f$ in the simplex $\mathcal F$ of vectors with $f_i \ge 0$ and $\sum_i f_i = 1$, and
the Donsker–Varadhan rate function $I$ of the random disperser.

## Main definitions

* `rateFunction D f`: $I(f) = \sup_{v} \sum_i f_i \log(v_i/(vD)_i)$ over row vectors $v$ with
  positive entries, with values in $[-\infty, \infty]$.

## Main results

For an irreducible $D$ with nonnegative entries, positive means $m_i$ and the eigenvalue $\rho$ of
an eigenvector of $A$ with positive entries:

* `isGreatest_reward_sub_rateFunction`: $\rho$ is the spectral radius of $A$, and
  $\log\rho = \max_{f \in \mathcal F} (R(f) - I(f))$.
* `existsUnique_reward_sub_rateFunction_eq`: the maximum is attained at exactly one
  $\varphi \in \mathcal F$.
* `eq_stationary_iff`: if moreover $D$ is stochastic and $u \in \mathcal F$ is a stationary
  distribution of $D$, then $\sum_i u_i \log m_i \le \log\rho$, the maximizer $\varphi$ equals $u$
  exactly when equality holds, and $\varphi = u$ when all $m_i$ are equal.

## Implementation notes

The patches range over a nonempty finite type. Irreducibility is Mathlib's
`Matrix.IsIrreducible`: nonnegative entries, and from every patch a path of positive length along
positive entries to every patch. The logarithm of a real $x$ is $\log|x|$, with $\log 0 = 0$, and a
quotient by $0$ is $0$; for an irreducible $D$ and $v$ with positive entries every $(vD)_i$ is
positive, and these conventions do not enter the results. The formula and the uniqueness hold for
every irreducible $D$, stochastic or not; the source's aperiodicity of $D$ and its moment
condition on the offspring numbers enter none of the results here.

The maximizer is $\varphi_i = w_i x_i / \sum_k w_k x_k$, for left and right eigenvectors $w$ and
$x$ of $A$ with positive entries. Taking $v_i = m_i w_i$ in $I$ bounds $R - I$ by $\log\rho$. For
the reverse bound at $\varphi$, write $t_i = v_i/(m_i w_i)$: then
$m_j (vD)_j / v_j = \rho\,(Qt)_j / t_j$ for the stochastic matrix
$Q_{ji} = m_i d_{ij} w_i / (\rho w_j)$, of which $\varphi$ is a stationary distribution, and
Jensen's inequality for the logarithm gives $\sum_j \varphi_j \log(m_j (vD)_j / v_j) \ge \log\rho$.
A maximizer $f$ satisfies $(fQ)_k \ge f_k$ for each $k$ (test $t = 1 + s e_k$ as $s \to 0^+$),
which forces $fQ = f$; then $(f_i / w_i)_i$ is an eigenvector of $A$ for $\rho$, a multiple of
$x$, which gives uniqueness. The case $m = 1$ shows $I(u) = 0$.

The source states that $\varphi$ coincides with $u$ only if $m_1 = \dots = m_K$; that direction
fails, already for an aperiodic $D$: the tests give three patches with $m = (1, 2, 1/2)$ and
$\varphi = u$.

Not stated here: the convergence in probability, conditionally on survival, of the occupancy
frequencies of the ancestral line of a randomly chosen survivor to $\varphi$ (the second claim of
the source's Theorem 4.1), the growth of the population like $\rho^n$ on survival, and the results
for fluctuating environments.

## References

* V. Bansaye and A. Lambert, "New approaches to source–sink metapopulations decoupling
  demography and dispersal", *Theoretical Population Biology* 88 (2013), 31–46,
  <https://doi.org/10.1016/j.tpb.2013.06.003> (not read).
* V. Bansaye and A. Lambert, "New approaches of source-sink metapopulations decoupling the roles
  of demography and dispersal", arXiv:1210.4641v1 (2012), <https://arxiv.org/abs/1210.4641v1>,
  the version read: Section 4.1, equation (2) and Theorem 4.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Ecology.SourceSinkMetapopulation

open Finset Matrix
open MetaMathlibExt.Matrix (IsSupportIrreducible)

variable {ι : Type*} [Fintype ι]

/-- **Donsker–Varadhan rate function of a finite Markov chain.** Let $D = (d_{ij})$ be a real
square matrix indexed by a finite set, the transition matrix of a Markov chain, and $f$ a real
vector indexed by the same set, the occupancy frequencies. The rate function of the chain at $f$
is

$$I(f) = \sup_{v} \sum_i f_i \log\frac{v_i}{(vD)_i} \in [-\infty, \infty],$$

the supremum over row vectors $v$ with positive entries, where $(vD)_i = \sum_j v_j d_{ji}$. Here
the logarithm of a real $x$ is $\log|x|$, with $\log 0 = 0$, and a quotient by $0$ is $0$; when
$D$ has nonnegative entries and a positive entry in every column, as an irreducible $D$ does,
every $(vD)_i$ is positive.

Source: introduced here, for the rate function $I$ of V. Bansaye and A. Lambert, "New approaches of
source-sink metapopulations decoupling the roles of demography and dispersal", arXiv:1210.4641v1
(2012), Section 4.1, equation (2), where $f$ ranges over the simplex of occupancy frequencies and
$D$ is the transition matrix of the random disperser. -/
noncomputable def rateFunction (D : Matrix ι ι ℝ) (f : ι → ℝ) : EReal :=
  ⨆ (v : ι → ℝ) (_ : ∀ i, 0 < v i), ((∑ i, f i * Real.log (v i / (v ᵥ* D) i) : ℝ) : EReal)

section

variable [DecidableEq ι] {D : Matrix ι ι ℝ} {m : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- Every column of an irreducible matrix has a positive entry. -/
private theorem exists_pos_col (hD : D.IsIrreducible) (j : ι) : ∃ i, 0 < D i j := by
  let : Quiver ι := Matrix.toQuiver D
  obtain ⟨p, hp⟩ := hD.connected j j
  cases p with
  | nil => simp at hp
  | cons q e => exact ⟨_, e.down⟩

omit [DecidableEq ι] in
private theorem vecMul_pos (hD : D.IsIrreducible) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (j : ι) :
    0 < (v ᵥ* D) j := by
  obtain ⟨i, hi⟩ := exists_pos_col hD j
  simp only [vecMul, dotProduct]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hv k).le (hD.nonneg k j))
    ⟨i, Finset.mem_univ _, mul_pos (hv i) hi⟩

private theorem diagonal_mul_nonneg (hD : D.IsIrreducible) (hm : ∀ i, 0 < m i) (i j : ι) :
    0 ≤ (diagonal m * D) i j := by
  rw [diagonal_mul]
  exact mul_nonneg (hm i).le (hD.nonneg i j)

/-- The mean matrix `diag(m) D` is support-irreducible. -/
private theorem isSupportIrreducible_diagonal_mul (hD : D.IsIrreducible) (hm : ∀ i, 0 < m i) :
    IsSupportIrreducible (diagonal m * D) := by
  intro i j
  refine Relation.ReflTransGen.mono (r := fun k l => k ≠ l ∧ D k l ≠ 0) (fun k l hkl => ?_) i j
    (hD.isSupportIrreducible i j)
  exact ⟨hkl.1, by rw [diagonal_mul]; exact mul_ne_zero (hm k).ne' hkl.2⟩

/-- A positive left eigenvector for the eigenvalue of a positive right eigenvector. -/
private theorem exists_left [Nonempty ι] (hD : D.IsIrreducible) (hm : ∀ i, 0 < m i) {ρ : ℝ}
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hAx : (diagonal m * D) *ᵥ x = ρ • x) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* (diagonal m * D) = ρ • w := by
  obtain ⟨r, w, v, hw, -, -, hwA⟩ := (isSupportIrreducible_diagonal_mul hD hm).exists_perron
    fun i j _ => diagonal_mul_nonneg hD hm i j
  have hρ : ρ = r := MetaMathlibExt.Matrix.eigenvalue_eq_of_dotProduct_ne_zero
    (Finset.sum_pos (fun i _ => mul_pos (hw i) (hx i)) Finset.univ_nonempty).ne' hAx hwA
  exact ⟨w, hw, hρ ▸ hwA⟩

/-- The eigenvalue of a positive eigenvector of `diag(m) D` is positive. -/
private theorem rho_pos [Nonempty ι] (hD : D.IsIrreducible) (hm : ∀ i, 0 < m i) {ρ : ℝ}
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hAx : (diagonal m * D) *ᵥ x = ρ • x) : 0 < ρ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j, hj⟩ := exists_pos_col hD.transpose i
  have hAxi := congrFun hAx i
  simp only [mulVec, dotProduct, diagonal_mul, Pi.smul_apply, smul_eq_mul] at hAxi
  have hpos : 0 < ∑ k, m i * D i k * x k :=
    Finset.sum_pos' (fun k _ => mul_nonneg (mul_nonneg (hm i).le (hD.nonneg i k)) (hx k).le)
      ⟨j, Finset.mem_univ _, mul_pos (mul_pos (hm i) hj) (hx j)⟩
  rw [hAxi] at hpos
  exact pos_of_mul_pos_left hpos (hx i).le

/-- The weights `q j i = m i D i j w i / (ρ w j)` of the tilted chain sum to `1` over `i`. -/
private theorem sum_tilt {w : ι → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : 0 < ρ)
    (hwA : w ᵥ* (diagonal m * D) = ρ • w) (j : ι) :
    ∑ i, m i * D i j * w i / (ρ * w j) = 1 := by
  have h := congrFun hwA j
  simp only [vecMul, dotProduct, diagonal_mul, Pi.smul_apply, smul_eq_mul] at h
  rw [← Finset.sum_div, div_eq_one_iff_eq (mul_pos hρ (hw j)).ne', ← h]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
private theorem sum_tilt_mul {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hm : ∀ i, 0 < m i) {ρ : ℝ}
    (v : ι → ℝ) (j : ι) :
    ∑ i, m i * D i j * w i / (ρ * w j) * (v i / (m i * w i)) = (v ᵥ* D) j / (ρ * w j) := by
  simp only [vecMul, dotProduct]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (hm i).ne'
  have := (hw i).ne'
  field_simp

omit [DecidableEq ι] in
/-- Jensen's inequality for the logarithm with probability weights `q`. -/
private theorem sum_mul_log_le {q t : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (ht : ∀ i, 0 < t i) : ∑ i, q i * Real.log (t i) ≤ Real.log (∑ i, q i * t i) := by
  have := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := q) (p := t)
    (fun i _ => hq i) hq1 (fun i _ => Set.mem_Ioi.2 (ht i))
  simpa only [smul_eq_mul] using this

omit [DecidableEq ι] in
/-- The logarithm of `m j (vD)_j / v_j` through the tilted chain, with `t i = v i / (m i w i)`. -/
private theorem log_ratio (hD : D.IsIrreducible) (hm : ∀ i, 0 < m i) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : 0 < ρ) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (j : ι) :
    Real.log (m j * (v ᵥ* D) j / v j) = Real.log ρ +
      Real.log (∑ i, m i * D i j * w i / (ρ * w j) * (v i / (m i * w i))) -
        Real.log (v j / (m j * w j)) := by
  rw [sum_tilt_mul hw hm v j]
  have h1 := (hm j).ne'
  have h2 := (hw j).ne'
  have h3 := (vecMul_pos hD hv j).ne'
  have h4 := (hv j).ne'
  have h5 := hρ.ne'
  rw [Real.log_div (mul_ne_zero h1 h3) h4, Real.log_mul h1 h3, Real.log_div h3 (mul_ne_zero h5 h2),
    Real.log_mul h5 h2, Real.log_div h4 (mul_ne_zero h1 h2), Real.log_mul h1 h2]
  ring

/-- **Lower bound at the product of the Perron vectors.** -/
private theorem log_le_sum_log [Nonempty ι] (hD : D.IsIrreducible) (hm : ∀ i, 0 < m i)
    {w x : ι → ℝ} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) {ρ : ℝ} (hρ : 0 < ρ)
    (hwA : w ᵥ* (diagonal m * D) = ρ • w) (hAx : (diagonal m * D) *ᵥ x = ρ • x)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    Real.log ρ ≤ ∑ j, w j * x j / (∑ k, w k * x k) * Real.log (m j * (v ᵥ* D) j / v j) := by
  set S := ∑ k, w k * x k with hSdef
  have hS : 0 < S := Finset.sum_pos (fun i _ => mul_pos (hw i) (hx i)) Finset.univ_nonempty
  set q : ι → ι → ℝ := fun j i => m i * D i j * w i / (ρ * w j) with hqdef
  set t : ι → ℝ := fun i => v i / (m i * w i) with htdef
  have ht : ∀ i, 0 < t i := fun i => div_pos (hv i) (mul_pos (hm i) (hw i))
  have hq0 : ∀ j i, 0 ≤ q j i := fun j i =>
    div_nonneg (mul_nonneg (mul_nonneg (hm i).le (hD.nonneg i j)) (hw i).le)
      (mul_pos hρ (hw j)).le
  have hφ1 : ∑ j, w j * x j / S = 1 := by rw [← Finset.sum_div, div_self hS.ne']
  -- stationarity of `φ` for the tilted chain
  have hstat : ∀ i, ∑ j, w j * x j / S * q j i = w i * x i / S := by
    intro i
    have h := congrFun hAx i
    simp only [mulVec, dotProduct, diagonal_mul, Pi.smul_apply, smul_eq_mul] at h
    calc ∑ j, w j * x j / S * q j i = w i / (ρ * S) * ∑ j, m i * D i j * x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := (hw j).ne'
          simp only [hqdef]
          field_simp
      _ = w i * x i / S := by
          rw [h]
          field_simp
  have key : ∑ j, w j * x j / S * Real.log (t j) ≤
      ∑ j, w j * x j / S * Real.log (∑ i, q j i * t i) := by
    calc ∑ j, w j * x j / S * Real.log (t j)
        = ∑ i, (∑ j, w j * x j / S * q j i) * Real.log (t i) := by
          exact Finset.sum_congr rfl fun i _ => by rw [hstat i]
      _ = ∑ j, w j * x j / S * ∑ i, q j i * Real.log (t i) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j, w j * x j / S * Real.log (∑ i, q j i * t i) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (sum_mul_log_le (hq0 j) (sum_tilt hw hρ hwA j) ht)
            (div_nonneg (mul_pos (hw j) (hx j)).le hS.le)
  calc Real.log ρ = ∑ j, w j * x j / S * Real.log ρ := by rw [← Finset.sum_mul, hφ1, one_mul]
    _ ≤ ∑ j, w j * x j / S * (Real.log ρ + Real.log (∑ i, q j i * t i) - Real.log (t j)) := by
        have : ∑ j, w j * x j / S * (Real.log ρ + Real.log (∑ i, q j i * t i) - Real.log (t j))
            = ∑ j, w j * x j / S * Real.log ρ + (∑ j, w j * x j / S *
              Real.log (∑ i, q j i * t i) - ∑ j, w j * x j / S * Real.log (t j)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        linarith
    _ = ∑ j, w j * x j / S * Real.log (m j * (v ᵥ* D) j / v j) :=
        Finset.sum_congr rfl fun j _ => by rw [log_ratio hD hm hw hρ hv j]

/-- At `v = m ⊙ w` the rate function's expression is `R f - log ρ`; this bounds `I f` below. -/
private theorem le_rateFunction (hm : ∀ i, 0 < m i) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : 0 < ρ) (hwA : w ᵥ* (diagonal m * D) = ρ • w)
    {f : ι → ℝ} (hf1 : ∑ i, f i = 1) :
    ((∑ i, f i * Real.log (m i) - Real.log ρ : ℝ) : EReal) ≤ rateFunction D f := by
  have hv : ∀ i, 0 < m i * w i := fun i => mul_pos (hm i) (hw i)
  have hvD : ∀ j, ((fun i => m i * w i) ᵥ* D) j = ρ * w j := by
    intro j
    have h := congrFun hwA j
    simp only [vecMul, dotProduct, diagonal_mul, Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine le_iSup₂_of_le (f := fun (v : ι → ℝ) (_ : ∀ i, 0 < v i) =>
    ((∑ i, f i * Real.log (v i / (v ᵥ* D) i) : ℝ) : EReal)) (fun i => m i * w i) hv
    (le_of_eq ?_)
  congr 1
  have : ∀ i, Real.log (m i * w i / ((fun i => m i * w i) ᵥ* D) i) = Real.log (m i) - Real.log ρ :=
    fun i => by
      rw [hvD i, mul_div_mul_right _ _ (hw i).ne', Real.log_div (hm i).ne' hρ.ne']
  simp only [this, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hf1, one_mul]

omit [DecidableEq ι] in
private theorem sum_log_split (hD : D.IsIrreducible) (hm : ∀ i, 0 < m i) {f v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    ∑ i, f i * Real.log (v i / (v ᵥ* D) i) =
      ∑ i, f i * Real.log (m i) - ∑ j, f j * Real.log (m j * (v ᵥ* D) j / v j) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := (hm i).ne'
  have h3 := (vecMul_pos hD hv i).ne'
  have h4 := (hv i).ne'
  rw [Real.log_div h4 h3, Real.log_div (mul_ne_zero h1 h3) h4, Real.log_mul h1 h3]
  ring

omit [DecidableEq ι] in
/-- If `log ρ ≤ ∑ⱼ fⱼ log(mⱼ (vD)ⱼ / vⱼ)` for every positive `v`, then `I f ≤ R f - log ρ`. -/
private theorem rateFunction_le (hD : D.IsIrreducible) (hm : ∀ i, 0 < m i) {ρ : ℝ}
    {f : ι → ℝ}
    (h : ∀ v : ι → ℝ, (∀ i, 0 < v i) →
      Real.log ρ ≤ ∑ j, f j * Real.log (m j * (v ᵥ* D) j / v j)) :
    rateFunction D f ≤ ((∑ i, f i * Real.log (m i) - Real.log ρ : ℝ) : EReal) := by
  refine iSup₂_le fun v hv => EReal.coe_le_coe_iff.2 ?_
  rw [sum_log_split hD hm hv]
  linarith [h v hv]

/-- **Uniqueness of the maximizer.** A probability vector `f` with
`log ρ ≤ ∑ⱼ fⱼ log(mⱼ (vD)ⱼ / vⱼ)` for every positive `v` is the normalized product of the
Perron vectors. -/
private theorem eq_of_forall_log_le [Nonempty ι] (hD : D.IsIrreducible) (hm : ∀ i, 0 < m i)
    {w x : ι → ℝ} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) {ρ : ℝ} (hρ : 0 < ρ)
    (hwA : w ᵥ* (diagonal m * D) = ρ • w) (hAx : (diagonal m * D) *ᵥ x = ρ • x)
    {f : ι → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∑ i, f i = 1)
    (h : ∀ v : ι → ℝ, (∀ i, 0 < v i) →
      Real.log ρ ≤ ∑ j, f j * Real.log (m j * (v ᵥ* D) j / v j)) :
    f = fun i => w i * x i / ∑ k, w k * x k := by
  classical
  obtain ⟨q, hqdef⟩ : ∃ q : ι → ι → ℝ, ∀ j i, q j i = m i * D i j * w i / (ρ * w j) :=
    ⟨_, fun _ _ => rfl⟩
  have hq0 : ∀ j i, 0 ≤ q j i := fun j i => by
    rw [hqdef]
    exact div_nonneg (mul_nonneg (mul_nonneg (hm i).le (hD.nonneg i j)) (hw i).le)
      (mul_pos hρ (hw j)).le
  have hq1 : ∀ j, ∑ i, q j i = 1 := fun j => by
    simp only [hqdef]
    exact sum_tilt hw hρ hwA j
  -- the hypothesis in the coordinates `t = v / (m ⊙ w)`
  have ht : ∀ t : ι → ℝ, (∀ i, 0 < t i) →
      0 ≤ ∑ j, f j * (Real.log (∑ i, q j i * t i) - Real.log (t j)) := by
    intro t ht
    have hv : ∀ i, 0 < m i * w i * t i := fun i => mul_pos (mul_pos (hm i) (hw i)) (ht i)
    have hmain := h (fun i => m i * w i * t i) hv
    have e : ∀ i, m i * w i * t i / (m i * w i) = t i := fun i => by
      have := (hm i).ne'
      have := (hw i).ne'
      field_simp
    simp only [log_ratio hD hm hw hρ hv, e, ← hqdef] at hmain
    have : ∑ j, f j * (Real.log ρ + Real.log (∑ i, q j i * t i) - Real.log (t j)) =
        (∑ j, f j) * Real.log ρ + ∑ j, f j * (Real.log (∑ i, q j i * t i) - Real.log (t j)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hf1, one_mul] at hmain
    linarith
  -- each coordinate of `f Q` is at least that of `f`
  have hge : ∀ k, f k ≤ ∑ j, f j * q j k := by
    intro k
    by_contra hlt
    push Not at hlt
    set a := ∑ j, f j * q j k with hadef
    have ha0 : 0 ≤ a := Finset.sum_nonneg fun j _ => mul_nonneg (hf0 j) (hq0 j k)
    have hfk : 0 < f k := lt_of_le_of_lt ha0 hlt
    set s := (f k - a) / (2 * f k) with hsdef
    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
    have htpos : ∀ i, 0 < 1 + (if i = k then s else 0) := fun i => by
      split_ifs <;> linarith
    have hineq := ht (fun i => 1 + if i = k then s else 0) htpos
    have hsum : ∀ j, ∑ i, q j i * (1 + if i = k then s else 0) = 1 + s * q j k := by
      intro j
      simp only [mul_add, mul_one, Finset.sum_add_distrib, hq1 j, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hlogt : ∀ j, Real.log (1 + if j = k then s else 0) =
        if j = k then Real.log (1 + s) else 0 := fun j => by
      split_ifs <;> simp
    simp only [hsum, hlogt] at hineq
    have hle1 : ∀ j, Real.log (1 + s * q j k) ≤ s * q j k := fun j => by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + s * q j k by
        have := mul_nonneg hs0.le (hq0 j k); linarith)
      linarith
    have hupper : ∑ j, f j * (Real.log (1 + s * q j k) - if j = k then Real.log (1 + s) else 0)
        ≤ s * a - f k * Real.log (1 + s) := by
      have e2 : ∑ j, f j * (if j = k then Real.log (1 + s) else 0) = f k * Real.log (1 + s) := by
        simp [mul_ite]
      calc ∑ j, f j * (Real.log (1 + s * q j k) - if j = k then Real.log (1 + s) else 0)
          = ∑ j, f j * Real.log (1 + s * q j k) -
              ∑ j, f j * (if j = k then Real.log (1 + s) else 0) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j, f j * (s * q j k) - f k * Real.log (1 + s) := by
            rw [e2]
            exact sub_le_sub_right
              (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle1 j) (hf0 j)) _
        _ = s * a - f k * Real.log (1 + s) := by
            rw [hadef, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by ring
    have hlog1 : s / (1 + s) ≤ Real.log (1 + s) := by
      have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + s by linarith)
      have e3 : 1 - (1 + s)⁻¹ = s / (1 + s) := by field_simp; ring
      linarith
    -- `f k s / (1 + s) ≤ s a`, so `f k ≤ a (1 + s)`
    have h1 : f k * (s / (1 + s)) ≤ s * a := by
      have := mul_le_mul_of_nonneg_left hlog1 hfk.le
      linarith
    have h2 : f k ≤ a * (1 + s) := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)] at h1
      nlinarith
    have h3 : a * s ≤ f k * s := mul_le_mul_of_nonneg_right hlt.le hs0.le
    have h4 : f k * s = (f k - a) / 2 := by rw [hsdef]; field_simp
    nlinarith
  have hsumeq : ∑ k, f k = ∑ k, ∑ j, f j * q j k := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hq1, mul_one, hf1]
  have heq : ∀ k, f k = ∑ j, f j * q j k := fun k =>
    (Finset.sum_eq_sum_iff_of_le fun k _ => hge k).1 hsumeq k (Finset.mem_univ k)
  -- `f / w` is an eigenvector of `diag(m) D` for `ρ`
  have hg : (diagonal m * D) *ᵥ (fun j => f j / w j) = ρ • fun j => f j / w j := by
    funext i
    have hi := heq i
    simp only [mulVec, dotProduct, diagonal_mul, Pi.smul_apply, smul_eq_mul]
    have hwi := (hw i).ne'
    have : ∑ j, f j * q j i = w i / ρ * ∑ j, m i * D i j * (f j / w j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := (hw j).ne'
      rw [hqdef]
      field_simp
    rw [this] at hi
    field_simp at hi ⊢
    linarith
  obtain ⟨a, ha⟩ := (isSupportIrreducible_diagonal_mul hD hm).eq_smul_of_mulVec_eq_smul
    (fun i j _ => diagonal_mul_nonneg hD hm i j) hx hAx hg
  have hfa : ∀ i, f i = a * (w i * x i) := fun i => by
    have := congrFun ha i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have hwi := (hw i).ne'
    field_simp at this
    linarith
  have hS : 0 < ∑ k, w k * x k :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hx i)) Finset.univ_nonempty
  have haS : a * ∑ k, w k * x k = 1 := by
    rw [Finset.mul_sum, ← hf1]
    exact Finset.sum_congr rfl fun i _ => (hfa i).symm
  funext i
  rw [hfa i, eq_div_iff hS.ne']
  linear_combination (w i * x i) * haS

/-- The mean matrix `diag(m) D` is irreducible. -/
private theorem isIrreducible_diagonal_mul (hD : D.IsIrreducible) (hm : ∀ i, 0 < m i) :
    (diagonal m * D).IsIrreducible := by
  have hA0 := diagonal_mul_nonneg hD hm
  have key : ∀ k i j, 0 < (D ^ k) i j → 0 < ((diagonal m * D) ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j h; simpa using h
    | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply] at h ⊢
      obtain ⟨l, -, hl⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
        (by simpa using h)
      have h1 : 0 < (D ^ k) i l := lt_of_le_of_ne (Matrix.pow_apply_nonneg hD.nonneg k i l)
        fun h0 => by rw [← h0, zero_mul] at hl; exact lt_irrefl _ hl
      have h2 : 0 < D l j := lt_of_le_of_ne (hD.nonneg l j)
        fun h0 => by rw [← h0, mul_zero] at hl; exact lt_irrefl _ hl
      refine Finset.sum_pos' (fun l' _ => mul_nonneg (Matrix.pow_apply_nonneg hA0 k i l')
        (hA0 l' j)) ⟨l, Finset.mem_univ _, mul_pos (ih i l h1) ?_⟩
      rw [diagonal_mul]
      exact mul_pos (hm l) h2
  rw [Matrix.isIrreducible_iff_exists_pow_pos hA0]
  intro i j
  obtain ⟨k, hk, hkpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hD.nonneg).1 hD i j
  exact ⟨k, hk, key k i j hkpos⟩

/-- The eigenvalue `ρ` of a positive eigenvector of `diag(m) D` is its spectral radius. -/
private theorem spectralRadius_eq [Nonempty ι] (hD : D.IsIrreducible) (hm : ∀ i, 0 < m i)
    {w x : ι → ℝ} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) {ρ : ℝ} (hρ : 0 < ρ)
    (hwA : w ᵥ* (diagonal m * D) = ρ • w) (hAx : (diagonal m * D) *ᵥ x = ρ • x) :
    spectralRadius ℂ ((diagonal m * D).map (algebraMap ℝ ℂ)) = ENNReal.ofReal ρ := by
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hμ
    rcases hμ with hμ | rfl
    · have h := (MetaMathlibExt.Matrix.norm_le_of_mem_spectrum_of_vecMul_eq_smul
        (isIrreducible_diagonal_mul hD hm) hw hwA).2 μ hμ
      have h1 : ‖μ‖₊ ≤ ρ.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hρ.le, coe_nnNorm]
        exact h
      exact ENNReal.coe_le_coe.2 h1
    · simp
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact Matrix.le_spectralRadius_of_smul_le_mulVec (diagonal_mul_nonneg hD hm)
      (fun i => (hx i).le) (fun h0 => (hx i₀).ne' (by simp [h0])) hρ.le hAx.ge

/-- A maximizer of `R - I` on the simplex is the normalized product of the Perron vectors. -/
private theorem eq_of_value_eq [Nonempty ι] (hD : D.IsIrreducible) (hm : ∀ i, 0 < m i)
    {w x : ι → ℝ} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) {ρ : ℝ} (hρ : 0 < ρ)
    (hwA : w ᵥ* (diagonal m * D) = ρ • w) (hAx : (diagonal m * D) *ᵥ x = ρ • x)
    {f : ι → ℝ} (hf : f ∈ {f : ι → ℝ | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1})
    (hval : ((∑ i, f i * Real.log (m i) : ℝ) : EReal) - rateFunction D f = Real.log ρ) :
    f = fun i => w i * x i / ∑ k, w k * x k := by
  refine eq_of_forall_log_le hD hm hw hx hρ hwA hAx hf.1 hf.2 fun v hv => ?_
  have hI : rateFunction D f ≤ ((∑ i, f i * Real.log (m i) - Real.log ρ : ℝ) : EReal) := by
    cases h : rateFunction D f using EReal.rec with
    | bot => exact bot_le
    | top =>
      rw [h, EReal.sub_top] at hval
      exact absurd hval.symm (EReal.coe_ne_bot _)
    | coe b =>
      rw [h, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hval
      exact EReal.coe_le_coe_iff.2 (by linarith)
  have hterm : ((∑ i, f i * Real.log (v i / (v ᵥ* D) i) : ℝ) : EReal) ≤ rateFunction D f :=
    le_iSup₂_of_le (f := fun (v : ι → ℝ) (_ : ∀ i, 0 < v i) =>
      ((∑ i, f i * Real.log (v i / (v ᵥ* D) i) : ℝ) : EReal)) v hv le_rfl
  have h := EReal.coe_le_coe_iff.1 (hterm.trans hI)
  rw [sum_log_split hD hm hv] at h
  linarith

end

/-- **Variational formula for the growth rate of a source–sink metapopulation.** Let the patches
form a nonempty finite set, let $D = (d_{ij})$ be an irreducible matrix (nonnegative entries, and
from every patch a path of positive length along positive entries to every patch), let $m_i > 0$
be the mean offspring numbers, and let $\rho$ be the eigenvalue of an eigenvector with positive
entries of the mean matrix $A = (m_i d_{ij})$. Then $\rho$ is the spectral radius of $A$ (the
largest modulus of a complex eigenvalue), and

$$\log\rho = \max_{f \in \mathcal F} \bigl(R(f) - I(f)\bigr), \qquad
  R(f) = \sum_i f_i \log m_i,$$

where $\mathcal F$ is the set of vectors $f$ with $f_i \ge 0$ for all $i$ and $\sum_i f_i = 1$ and
$I$ is the rate function of $D$; the difference is taken in $[-\infty, \infty]$, and the maximum is
attained.

Source: derived here, for the first claim of Theorem 4.1 of V. Bansaye and A. Lambert, "New
approaches of source-sink metapopulations decoupling the roles of demography and dispersal",
arXiv:1210.4641v1 (2012), stated there for a stochastic, irreducible and aperiodic $D$ and offspring
numbers $N_i$ with $\mathbb E(N_i \log^+ N_i) < \infty$; the formula needs neither stochasticity nor
aperiodicity of $D$, nor the moment condition. -/
theorem isGreatest_reward_sub_rateFunction [Nonempty ι] [DecidableEq ι] {D : Matrix ι ι ℝ}
    (hD : D.IsIrreducible) {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {ρ : ℝ} {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hAx : (diagonal m * D) *ᵥ x = ρ • x) :
    spectralRadius ℂ ((diagonal m * D).map (algebraMap ℝ ℂ)) = ENNReal.ofReal ρ ∧
      IsGreatest ((fun f => ((∑ i, f i * Real.log (m i) : ℝ) : EReal) - rateFunction D f) ''
        {f : ι → ℝ | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}) (Real.log ρ) := by
  have hρ := rho_pos hD hm hx hAx
  obtain ⟨w, hw, hwA⟩ := exists_left hD hm hx hAx
  refine ⟨spectralRadius_eq hD hm hw hx hρ hwA hAx, ?_⟩
  have hS : 0 < ∑ k, w k * x k :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hx i)) Finset.univ_nonempty
  have hφ : (fun i => w i * x i / ∑ k, w k * x k) ∈ {f : ι → ℝ | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1} :=
    ⟨fun i => (div_pos (mul_pos (hw i) (hx i)) hS).le, by
      simp only; rw [← Finset.sum_div, div_self hS.ne']⟩
  have hI := le_antisymm
    (rateFunction_le hD hm fun v hv => log_le_sum_log hD hm hw hx hρ hwA hAx hv)
    (le_rateFunction hm hw hρ hwA hφ.2)
  refine ⟨⟨_, hφ, ?_⟩, ?_⟩
  · simp only [hI, ← EReal.coe_sub, sub_sub_cancel]
  · rintro y ⟨f, hf, rfl⟩
    calc ((∑ i, f i * Real.log (m i) : ℝ) : EReal) - rateFunction D f
        ≤ ((∑ i, f i * Real.log (m i) : ℝ) : EReal) -
            ((∑ i, f i * Real.log (m i) - Real.log ρ : ℝ) : EReal) :=
          EReal.sub_le_sub le_rfl (le_rateFunction hm hw hρ hwA hf.2)
      _ = Real.log ρ := by rw [← EReal.coe_sub, sub_sub_cancel]

/-- **Uniqueness of the maximizer in the variational formula.** Let the patches form a nonempty
finite set, let $D = (d_{ij})$ be an irreducible matrix, $m_i > 0$, and $\rho$ the eigenvalue of
an eigenvector with positive entries of the mean matrix $A = (m_i d_{ij})$. Then exactly one vector
$\varphi$ with $\varphi_i \ge 0$ for all $i$ and $\sum_i \varphi_i = 1$ satisfies
$R(\varphi) - I(\varphi) = \log\rho$, where $R(f) = \sum_i f_i \log m_i$ and $I$ is the rate
function of $D$, the difference taken in $[-\infty, \infty]$.

Source: derived here, for Theorem 4.1 of V. Bansaye and A. Lambert, "New approaches of source-sink
metapopulations decoupling the roles of demography and dispersal", arXiv:1210.4641v1 (2012), where
$\varphi$ is characterized as the only vector of the simplex with
$\log\rho = R(\varphi) - I(\varphi)$. -/
theorem existsUnique_reward_sub_rateFunction_eq [Nonempty ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.IsIrreducible) {m : ι → ℝ} (hm : ∀ i, 0 < m i) {ρ : ℝ}
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hAx : (diagonal m * D) *ᵥ x = ρ • x) :
    ∃! φ : ι → ℝ, (∀ i, 0 ≤ φ i) ∧ ∑ i, φ i = 1 ∧
      ((∑ i, φ i * Real.log (m i) : ℝ) : EReal) - rateFunction D φ = Real.log ρ := by
  have hρ := rho_pos hD hm hx hAx
  obtain ⟨w, hw, hwA⟩ := exists_left hD hm hx hAx
  obtain ⟨-, ⟨φ, hφ, hval⟩, -⟩ := isGreatest_reward_sub_rateFunction hD hm hx hAx
  refine ⟨φ, ⟨hφ.1, hφ.2, hval⟩, fun f hf => ?_⟩
  rw [eq_of_value_eq hD hm hw hx hρ hwA hAx ⟨hf.1, hf.2.1⟩ hf.2.2,
    eq_of_value_eq hD hm hw hx hρ hwA hAx hφ hval]

/-- **The maximizer and the stationary distribution of the random disperser.** Let the patches
form a nonempty finite set, let $D = (d_{ij})$ be an irreducible stochastic matrix (rows summing
to $1$), $m_i > 0$, and $\rho$ the eigenvalue of an eigenvector with positive entries of the mean
matrix $A = (m_i d_{ij})$. Let $u$ be a stationary distribution of $D$ ($u_i \ge 0$,
$\sum_i u_i = 1$ and $uD = u$), and $\varphi$, with $\varphi_i \ge 0$ and $\sum_i \varphi_i = 1$, a
maximizer: $R(\varphi) - I(\varphi) = \log\rho$, where $R(f) = \sum_i f_i \log m_i$ and $I$ is the
rate function of $D$. Then $\sum_i u_i \log m_i \le \log\rho$; $\varphi = u$ if and only if
$\sum_i u_i \log m_i = \log\rho$; and $\varphi = u$ if $m_i = m_j$ for all $i$ and $j$.

Source: derived here, for the last claim of Theorem 4.1 of V. Bansaye and A. Lambert, "New
approaches of source-sink metapopulations decoupling the roles of demography and dispersal",
arXiv:1210.4641v1 (2012), which states that $\varphi$ coincides with $u$ if and only if all $m_i$
are equal, the "if" in parentheses; the "only if" direction fails, as a counterexample in this
module's tests shows. -/
theorem eq_stationary_iff [Nonempty ι] [DecidableEq ι] {D : Matrix ι ι ℝ}
    (hD : D.IsIrreducible) (hD1 : ∀ i, ∑ j, D i j = 1) {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {ρ : ℝ} {x : ι → ℝ} (hx : ∀ i, 0 < x i) (hAx : (diagonal m * D) *ᵥ x = ρ • x)
    {u : ι → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i, u i = 1) (huD : u ᵥ* D = u)
    {φ : ι → ℝ} (hφ0 : ∀ i, 0 ≤ φ i) (hφ1 : ∑ i, φ i = 1)
    (hmax : ((∑ i, φ i * Real.log (m i) : ℝ) : EReal) - rateFunction D φ = Real.log ρ) :
    ∑ i, u i * Real.log (m i) ≤ Real.log ρ ∧
      (φ = u ↔ ∑ i, u i * Real.log (m i) = Real.log ρ) ∧
      ((∀ i j, m i = m j) → φ = u) := by
  have hρ := rho_pos hD hm hx hAx
  obtain ⟨w, hw, hwA⟩ := exists_left hD hm hx hAx
  -- the rate function vanishes at the stationary distribution: the case `m = 1`
  have hIu : rateFunction D u = 0 := by
    have hm1 : ∀ i : ι, (0 : ℝ) < (fun _ => (1 : ℝ)) i := fun _ => one_pos
    have hA1 : diagonal (fun _ : ι => (1 : ℝ)) * D = D := by
      rw [show diagonal (fun _ : ι => (1 : ℝ)) = 1 from diagonal_one, one_mul]
    have hx1 : (diagonal (fun _ : ι => (1 : ℝ)) * D) *ᵥ (fun _ => (1 : ℝ)) =
        (1 : ℝ) • fun _ => (1 : ℝ) := by
      rw [hA1, one_smul]
      funext i
      simp [mulVec, dotProduct, hD1 i]
    obtain ⟨w₁, hw₁, hw₁A⟩ := exists_left hD hm1 (fun _ => one_pos) hx1
    have hw₁D : w₁ ᵥ* D = (1 : ℝ) • w₁ := by rw [← hA1]; exact hw₁A
    obtain ⟨-, hu⟩ := MetaMathlibExt.Matrix.IsSupportIrreducible.eq_of_vecMul_eq_smul
      hD.isSupportIrreducible (fun i j _ => hD.nonneg i j) hw₁ hw₁D hu0 hu1
      (show u ᵥ* D = (1 : ℝ) • u by rw [one_smul]; exact huD)
    have hu_eq : u = fun i => w₁ i * 1 / ∑ k, w₁ k * 1 := by
      rw [hu]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      ring
    have h := le_antisymm
      (rateFunction_le hD hm1 (f := u) fun v hv => by
        have := log_le_sum_log hD hm1 hw₁ (fun _ => one_pos) one_pos hw₁A hx1 hv
        rw [hu_eq]
        exact this)
      (le_rateFunction hm1 hw₁ one_pos hw₁A hu1)
    simpa using h
  have hval_u : ((∑ i, u i * Real.log (m i) : ℝ) : EReal) - rateFunction D u =
      ((∑ i, u i * Real.log (m i) : ℝ) : EReal) := by rw [hIu, sub_zero]
  have hle : ∑ i, u i * Real.log (m i) ≤ Real.log ρ := by
    have := (isGreatest_reward_sub_rateFunction hD hm hx hAx).2.2 ⟨u, ⟨hu0, hu1⟩, rfl⟩
    simp only [hval_u] at this
    exact EReal.coe_le_coe_iff.1 this
  have hiff : φ = u ↔ ∑ i, u i * Real.log (m i) = Real.log ρ := by
    constructor
    · rintro rfl
      rw [hval_u] at hmax
      exact EReal.coe_eq_coe_iff.1 hmax
    · intro h
      have hu_max : ((∑ i, u i * Real.log (m i) : ℝ) : EReal) - rateFunction D u =
          Real.log ρ := by rw [hval_u, h]
      rw [eq_of_value_eq hD hm hw hx hρ hwA hAx ⟨hφ0, hφ1⟩ hmax,
        eq_of_value_eq hD hm hw hx hρ hwA hAx ⟨hu0, hu1⟩ hu_max]
  refine ⟨hle, hiff, fun hconst => hiff.2 ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmc : m = fun _ => m i₀ := funext fun i => hconst i i₀
  have h1 : (diagonal m * D) *ᵥ (fun _ => (1 : ℝ)) = m i₀ • fun _ => (1 : ℝ) := by
    funext i
    simp only [mulVec, dotProduct, diagonal_mul, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hD1 i, mul_one, hconst i i₀]
  have hc : m i₀ = ρ := MetaMathlibExt.Matrix.eigenvalue_eq_of_dotProduct_ne_zero
    (Finset.sum_pos (fun i _ => by simpa using hw i) Finset.univ_nonempty).ne' h1 hwA
  rw [hmc, ← Finset.sum_mul, hu1, one_mul, hc]

end Domains.Biology.Ecology.SourceSinkMetapopulation
