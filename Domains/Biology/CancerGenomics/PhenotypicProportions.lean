/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Phenotypic proportions of the linear multitype cell population model

Jiang, Wang and Zhou (2017) model cells of $n$ phenotypes by a multitype branching process whose
mean population vector $x(t)$, a row vector, solves the linear system $\dot x = x A$, where
$a_{ij}$ ($i \ne j$) is the rate at which cells of phenotype $i$ give rise to cells of phenotype
$j$. The phenotype proportions $p = x / |x|$, $|x| = \sum_i x_i$, then solve
$\dot p = p\,[A - (p \cdot b) I]$, with $b_i = \sum_j a_{ij}$ the net growth rate of phenotype $i$.
This module proves the source's Theorem 1: the proportions satisfy an equation $\dot p = p Q$ with
a matrix $Q$ whose rows sum to zero exactly when all phenotypes have the same net growth rate $k$,
and then $Q = A - k I$; when the off-diagonal entries of $A$ are non-negative, $A - k I$ is a rate
matrix, and $\dot p = p Q$ is the Kolmogorov forward equation of the Markov chain with rate
matrix $Q$.

## Main results

* `exists_isKolmogorov_iff_and_eq`: some $Q$ with zero row sums gives $\dot p = p Q$ along every
  solution from a positive initial state if and only if all row sums of $A$ are equal, and then
  $Q = A - k I$ for their common value $k$; with equal row sums $k$, $\dot p = p (A - k I)$
  holds along every solution, from any initial state; and $A - k I$ is a rate matrix
  (`ProbabilityTheory.IsRateMatrix`) when the off-diagonal entries of $A$ are non-negative.

## Implementation notes

* Solutions are functions $x : \mathbb R \to \mathbb R^n$ with derivative $x(t) A$ at every
  $t \ge 0$ (`IsLinearSolution`), and the proportions are $|x(t)|^{-1} x(t)$ (`proportions`);
  the equation $\dot p = p Q$ is asked at every $t \ge 0$ with $|x(t)| \ne 0$ (`IsKolmogorov`).
* The matrix $A$ is any real matrix and $Q$ any real matrix with zero row sums. Such a $Q$ is the
  rate matrix of a Markov chain only when its off-diagonal entries are also non-negative; the
  source's $A$ has non-negative off-diagonal entries, and then $Q = A - k I$ is a rate matrix.
* The necessity asks $\dot p = p Q$ only of the solutions from positive initial states; the
  sufficiency holds for every solution.
* For $n = 0$ both sides of the equivalence hold.
* The proof of necessity uses, for each positive initial state $x_0$, the solution
  $t \mapsto x_0 \exp(t A)$ (`ProbabilityTheory.ctmcTransition`), at $t = 0$.

## References

* D.-Q. Jiang, Y. Wang and D. Zhou, *Phenotypic equilibrium as probabilistic convergence in
  multi-phenotype cell population dynamics*, PLoS ONE 12 (2017), e0170916,
  <https://doi.org/10.1371/journal.pone.0170916>, read as the Europe PMC full text
  (PMC5300154): Section 2 (the deterministic model, Eq. (1)) and Section 3 (Eqs. (2)–(4) and
  Theorem 1).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.CancerGenomics.PhenotypicProportions

open Matrix

variable {ι : Type*} [Fintype ι]

-- A solution of the linear model `x' = x A` on `[0, ∞)`, with `x` a row vector.
@[nolint docBlame]
def IsLinearSolution (A : Matrix ι ι ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (x t ᵥ* A) t

-- The phenotype proportions `x(t) / |x(t)|`, with `|x| = ∑ i, x i`.
@[nolint docBlame]
noncomputable def proportions (x : ℝ → ι → ℝ) (t : ℝ) : ι → ℝ :=
  (∑ i, x t i)⁻¹ • x t

-- The rows of `Q` sum to zero, and the proportions of every solution from a positive initial
-- state satisfy `p' = p Q` at every `t ≥ 0` with `|x(t)| ≠ 0`.
@[nolint docBlame]
def IsKolmogorov (A Q : Matrix ι ι ℝ) : Prop :=
  (∀ i, ∑ j, Q i j = 0) ∧ ∀ x : ℝ → ι → ℝ, IsLinearSolution A x → (∀ i, 0 < x 0 i) →
    ∀ t, 0 ≤ t → ∑ i, x t i ≠ 0 → HasDerivAt (proportions x) (proportions x t ᵥ* Q) t

/-- The proportion equation `p' = p A - (p ⬝ b) p`, `b = A 1`, at a time where `|x| ≠ 0`. -/
private theorem hasDerivAt_proportions {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {t : ℝ}
    (hx : HasDerivAt x (x t ᵥ* A) t) (hs : ∑ i, x t i ≠ 0) :
    HasDerivAt (proportions x)
      (proportions x t ᵥ* A - (proportions x t ⬝ᵥ (A *ᵥ fun _ => 1)) • proportions x t) t := by
  have hsum : HasDerivAt (fun t => ∑ i, x t i) (∑ i, (x t ᵥ* A) i) t := by
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hasDerivAt_pi.1 hx i
  refine hasDerivAt_pi.2 fun j => ?_
  have hj := (hsum.inv hs).mul (hasDerivAt_pi.1 hx j)
  have hfun : (fun u => proportions x u j) = fun u => (∑ i, x u i)⁻¹ * x u j := by
    ext u
    simp [proportions]
  rw [hfun]
  convert hj using 1
  have h1 : ∑ i, (∑ k, x t k)⁻¹ * x t i * A i j = (∑ k, x t k)⁻¹ * ∑ i, x t i * A i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, (∑ k, x t k)⁻¹ * x t i * ∑ l, A i l =
      (∑ k, x t k)⁻¹ * ∑ i, x t i * ∑ l, A i l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i, ∑ k, x t k * A k i = ∑ k, x t k * ∑ i, A k i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  simp only [proportions, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct, mulVec, vecMul,
    mul_one, Pi.inv_apply]
  rw [h1, h2, h3]
  field_simp
  ring

/-- `t ↦ x₀ exp (t A)` solves the linear model from `x₀`. -/
private theorem isLinearSolution_exp (A : Matrix ι ι ℝ) [DecidableEq ι] (x₀ : ι → ℝ) :
    IsLinearSolution A (fun t => x₀ ᵥ* ProbabilityTheory.ctmcTransition A t) ∧
      x₀ ᵥ* ProbabilityTheory.ctmcTransition A 0 = x₀ := by
  refine ⟨fun t _ => ?_, by simp [ProbabilityTheory.ctmcTransition]⟩
  have h := ProbabilityTheory.hasDerivAt_ctmcTransition_forward A t
  have he : ∀ i j, HasDerivAt (fun t => ProbabilityTheory.ctmcTransition A t i j)
      ((ProbabilityTheory.ctmcTransition A t * A) i j) t := fun i j =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j
  refine hasDerivAt_pi.2 fun j => ?_
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (he i j).const_mul (x₀ i)
  convert hs using 1
  · rfl
  · rw [Matrix.vecMul_vecMul]
    rfl

/-- At a positive initial state `x₀`, a `Q` with the Kolmogorov property satisfies
`|x₀| (x₀ (A - Q))_j = (x₀ ⬝ b) x₀_j`. -/
private theorem key [Nonempty ι] {A Q : Matrix ι ι ℝ} (hK : IsKolmogorov A Q) {x₀ : ι → ℝ}
    (hx₀ : ∀ i, 0 < x₀ i) (j : ι) :
    (∑ i, x₀ i) * ∑ i, x₀ i * (A - Q) i j = (∑ i, x₀ i * ∑ l, A i l) * x₀ j := by
  classical
  obtain ⟨hsol, h0⟩ := isLinearSolution_exp A x₀
  set x : ℝ → ι → ℝ := fun t => x₀ ᵥ* ProbabilityTheory.ctmcTransition A t with hxdef
  have hx0 : x 0 = x₀ := h0
  have hpos : 0 < ∑ i, x 0 i := by
    rw [hx0]
    exact Finset.sum_pos (fun i _ => hx₀ i) Finset.univ_nonempty
  have hQ := hK.2 x hsol (by rw [hx0]; exact hx₀) 0 le_rfl hpos.ne'
  have hA := hasDerivAt_proportions (hsol 0 le_rfl) hpos.ne'
  have heq := hQ.unique hA
  have hj := congrFun heq j
  rw [hx0] at hpos
  simp only [proportions, hx0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct, mulVec,
    vecMul, mul_one] at hj
  have hs := hpos.ne'
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have e1 : ∑ i, (∑ k, x₀ k)⁻¹ * x₀ i * Q i j = (∑ k, x₀ k)⁻¹ * ∑ i, x₀ i * Q i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (∑ k, x₀ k)⁻¹ * x₀ i * A i j = (∑ k, x₀ k)⁻¹ * ∑ i, x₀ i * A i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, (∑ k, x₀ k)⁻¹ * x₀ i * ∑ l, A i l =
      (∑ k, x₀ k)⁻¹ * ∑ i, x₀ i * ∑ l, A i l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3] at hj
  field_simp at hj
  linear_combination -hj

/-- The test vector `1 + c eₘ`. -/
private theorem sum_test [DecidableEq ι] (f : ι → ℝ) (m : ι) (c : ℝ) :
    ∑ i, (1 + c * (if i = m then 1 else 0)) * f i = ∑ i, f i + c * f m := by
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

/-- The algebraic content of necessity: `A - Q` is the diagonal matrix of the row sums `b` of
`A`, and `n b_j = ∑ b` for every `j`. -/
private theorem core [Nonempty ι] [DecidableEq ι] {A Q : Matrix ι ι ℝ} (hK : IsKolmogorov A Q) :
    (∀ m j, (A - Q) m j = (∑ l, A m l) * (if m = j then 1 else 0)) ∧
      ∀ j, (Fintype.card ι : ℝ) * ∑ l, A j l = ∑ i, ∑ l, A i l := by
  have hE : ∀ (m j : ι) (c : ℝ), 0 ≤ c →
      (Fintype.card ι + c) * (∑ i, (A - Q) i j + c * (A - Q) m j) =
        (∑ i, ∑ l, A i l + c * ∑ l, A m l) * (1 + c * (if j = m then 1 else 0)) := by
    intro m j c hc
    have h := key hK (x₀ := fun i => 1 + c * (if i = m then 1 else 0))
      (fun i => by split_ifs <;> positivity) j
    have h1 := sum_test (fun _ => (1 : ℝ)) m c
    have h2 := sum_test (fun i => (A - Q) i j) m c
    have h3 := sum_test (fun i => ∑ l, A i l) m c
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    rw [h1, h2, h3] at h
    exact h
  have hdiag : ∀ m j, (A - Q) m j = (∑ l, A m l) * (if m = j then 1 else 0) := by
    intro m j
    have e1 := hE m j 1 zero_le_one
    have e2 := hE m j 2 zero_le_two
    have e3 := hE m j 3 (by norm_num)
    have hsym : (if j = m then (1 : ℝ) else 0) = if m = j then 1 else 0 := by
      by_cases h : m = j <;> simp [h, eq_comm]
    rw [hsym] at e1 e2 e3
    linear_combination (e1 - 2 * e2 + e3) / 2
  refine ⟨hdiag, fun j => ?_⟩
  have e0 := hE j j 0 le_rfl
  have hcol : ∑ i, (A - Q) i j = ∑ l, A j l := by
    simp only [hdiag]
    simp
  rw [hcol] at e0
  simp only [zero_mul, add_zero, mul_one] at e0
  linarith

/-- With equal row sums `k`, the proportions of every solution satisfy `p' = p (A - k I)`. -/
private theorem hasDerivAt_proportions_of_rowSum [DecidableEq ι] {A : Matrix ι ι ℝ} {k : ℝ}
    (hk : ∀ i, ∑ j, A i j = k) {x : ℝ → ι → ℝ} (hx : IsLinearSolution A x) {t : ℝ} (ht : 0 ≤ t)
    (hs : ∑ i, x t i ≠ 0) :
    HasDerivAt (proportions x) (proportions x t ᵥ* (A - k • 1)) t := by
  have h := hasDerivAt_proportions (hx t ht) hs
  have hp1 : ∑ i, proportions x t i = 1 := by
    simp only [proportions, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs
  have hb : proportions x t ⬝ᵥ (A *ᵥ fun _ => 1) = k := by
    simp only [dotProduct, mulVec, mul_one]
    simp only [fun i => show ∑ j, A i j = k from hk i]
    rw [← Finset.sum_mul, hp1, one_mul]
  rw [hb] at h
  convert h using 1
  rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one]

/-- **The phenotype proportions follow $\dot p = pQ$ exactly when all net growth rates are equal.**
Let $\iota$ be a finite set of $n$ phenotypes and $A = (a_{ij})$ a real $\iota \times \iota$
matrix, with net growth rates $b_i = \sum_j a_{ij}$. A solution of the linear model
$\dot x = x A$ is a function $x : \mathbb R \to \mathbb R^\iota$, a row vector, with derivative
$x(t) A$ at every $t \ge 0$; its phenotype proportions are $p(t) = x(t) / |x(t)|$, with
$|x| = \sum_i x_i$. For a real $\iota \times \iota$ matrix $Q$, say that the proportions follow
$\dot p = pQ$ when the rows of $Q$ sum to zero and, for every solution $x$ with $x_i(0) > 0$ for
every $i$, $p$ has derivative $p(t) Q$ at every $t \ge 0$ with $|x(t)| \ne 0$. When the
off-diagonal entries of $Q$ are also non-negative, $Q$ is a rate matrix, and $\dot p = pQ$ is the
Kolmogorov forward equation of the Markov chain with rate matrix $Q$. Then:

* some $Q$ makes the proportions follow $\dot p = pQ$ if and only if all net growth rates are
  equal, that is, $b_i = k$ for every $i$ and some real $k$;
* in that case, every such $Q$ is $A - k I$;
* if $b_i = k$ for every $i$, the proportions of every solution, from any initial state, have
  derivative $p(t)(A - k I)$ at every $t \ge 0$ with $|x(t)| \ne 0$;
* if moreover $a_{ij} \ge 0$ for all $i \ne j$, then $A - k I$ is a rate matrix: its off-diagonal
  entries are non-negative and its rows sum to zero.

Source: D.-Q. Jiang, Y. Wang and D. Zhou, "Phenotypic equilibrium as probabilistic convergence in
multi-phenotype cell population dynamics", PLoS ONE 12 (2017), e0170916,
https://doi.org/10.1371/journal.pone.0170916, Section 3, Eqs. (2)–(4) and Theorem 1, which are
stated there for the deterministic model (1), whose off-diagonal entries $a_{ij}$ are
non-negative; here $A$ is any real matrix, the equation $\dot p = pQ$ of the first two items is
asked of every solution from a positive initial state, and the second item, that every such $Q$ is
$A - k I$, the last item and the proof are derived here. -/
theorem exists_isKolmogorov_iff_and_eq [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ((∃ Q, IsKolmogorov A Q) ↔ ∃ k, ∀ i, ∑ j, A i j = k) ∧
      (∀ Q k, IsKolmogorov A Q → (∀ i, ∑ j, A i j = k) → Q = A - k • 1) ∧
      (∀ k, (∀ i, ∑ j, A i j = k) → ∀ x, IsLinearSolution A x → ∀ t, 0 ≤ t →
        ∑ i, x t i ≠ 0 → HasDerivAt (proportions x) (proportions x t ᵥ* (A - k • 1)) t) ∧
      ∀ k, (∀ i j, i ≠ j → 0 ≤ A i j) → (∀ i, ∑ j, A i j = k) →
        ProbabilityTheory.IsRateMatrix (A - k • 1) := by
  have hrate : ∀ k, (∀ i j, i ≠ j → 0 ≤ A i j) → (∀ i, ∑ j, A i j = k) →
      ProbabilityTheory.IsRateMatrix (A - k • 1) := fun k hA hk =>
    ⟨fun i j hij => by simpa [Matrix.sub_apply, Matrix.one_apply_ne hij] using hA i j hij,
      fun i => by simp [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply, hk i]⟩
  have hsuff := fun k (hk : ∀ i, ∑ j, A i j = k) x (hx : IsLinearSolution A x) t (ht : 0 ≤ t)
    (hs : ∑ i, x t i ≠ 0) => hasDerivAt_proportions_of_rowSum hk hx ht hs
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨⟨fun _ => ⟨0, fun i => isEmptyElim i⟩, fun _ => ⟨0, fun i => isEmptyElim i,
      fun x _ _ t _ hs => absurd (by simp) hs⟩⟩, fun Q k _ _ => ?_, hsuff, hrate⟩
    ext i
    exact isEmptyElim i
  refine ⟨⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨k, hk⟩ => ⟨A - k • 1, ?_, ?_⟩⟩, fun Q k hQ hk => ?_, hsuff,
    hrate⟩
  · obtain ⟨-, hn⟩ := core hQ
    refine ⟨(∑ i, ∑ l, A i l) / Fintype.card ι, fun i => ?_⟩
    have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [eq_div_iff hc.ne', mul_comm]
    exact hn i
  · intro i
    simp [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply, hk i]
  · exact fun x hx _ t ht hs => hsuff k hk x hx t ht hs
  · obtain ⟨hdiag, -⟩ := core hQ
    ext i j
    have h := hdiag i j
    rw [hk i] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
    linarith

end Domains.Biology.CancerGenomics.PhenotypicProportions
