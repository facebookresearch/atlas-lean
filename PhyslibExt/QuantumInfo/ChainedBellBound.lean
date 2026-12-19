/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.MState
public import Physlib.Relativity.PauliMatrices.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Sharp classical and quantum bounds for the chained Bell inequality

With $n$ binary measurement settings per party, the classical maximum of the absolute chained
Bell score is $2n-2$; the quantum maximum is $2n\cos(\pi/(2n))$.

## i. Overview

Index settings from zero. The score has one positive edge from Alice's setting $i$ to Bob's
setting $i$, a second positive edge from Alice's $i+1$ to Bob's $i$ when $i<n-1$, and a
negative closing edge from Alice's setting zero to Bob's $n-1$. For deterministic local
outcomes the sign reversal forces a break in the cycle, and convex mixtures cannot improve
the bound. A single Bell pair, measured along alternating coplanar directions evenly spaced
by $\pi/(2n)$, attains the quantum maximum over all finite dimensions and mixed states.

The quantum upper bound needs only the forward vector representation. Write the density
matrix as $DD^*$, and apply each party's observable to $D$ in the real Hilbert–Schmidt space.
In the resulting chain of unit Alice vectors, append the negative of the first vector.
The adjacent angles sum to at least $\pi$. Their half-angles lie in $[0,\pi/2]$, where
cosine is concave. This gives the upper bound without solving a semidefinite program.

## ii. Key results

* `ChainedBell.classical_maximum` gives the attained local maximum, allowing shared randomness.
* `ChainedBell.quantum_bound` applies in arbitrary finite local dimensions.
* `ChainedBell.bell_pair_correlation` and `ChainedBell.qubit_attainment` compute the qubit trace
  and give the attaining observables. `ChainedBell.quantum_maximum` gives the absolute maximum.

## iii. Table of contents

* A. The cyclic score and vector bound
* B. Mixed states and the real Hilbert–Schmidt vectors
* C. Classical assignments and their mixtures
* D. Attainment with a Bell pair

## iv. References

S. Wehner, *Tsirelson bounds for generalized Clauser-Horne-Shimony-Holt inequalities*,
Phys. Rev. A 73 (2006), 022110, [DOI](https://doi.org/10.1103/PhysRevA.73.022110), read in
[arXiv:quant-ph/0510076v2](https://arxiv.org/pdf/quant-ph/0510076v2), the chained inequality on
p. 2, Theorem 1 on p. 3, and Theorem 2, the primal vectors and the dual proof on pp. 6–8.
Peres [11] and Braunstein–Caves [3] for the chained inequality, and Peres [11] for the attaining
directions, as attributed by Wehner (not read). The one-setting case is included here as the
identically zero score, not a Bell violation.
-/

@[expose] public section

noncomputable section

open Finset Real InnerProductGeometry Matrix
open scoped RealInnerProductSpace Matrix Kronecker ComplexOrder MatrixOrder PauliMatrix

namespace ChainedBell

/-! ## A. The cyclic score and vector bound -/

variable {n : ℕ} [NeZero n]

/-- **Chained Bell score.** Let $C_{ij}$ be the real correlation for Alice's setting $i$ and
Bob's setting $j$, with $n\ge1$ settings apiece. Sum the $n$ diagonal terms and the $n-1$ terms
immediately below the diagonal, and subtract the top-right entry. For one setting that entry
cancels the only positive term.

Source: S. Wehner, *Tsirelson bounds for generalized Clauser-Horne-Shimony-Holt inequalities*,
Phys. Rev. A 73 (2006), 022110, [DOI](https://doi.org/10.1103/PhysRevA.73.022110), read in
[arXiv:quant-ph/0510076v2, p. 2](https://arxiv.org/pdf/quant-ph/0510076v2#page=2); Peres [11]
and Braunstein–Caves [3], as attributed by Wehner (not read). -/
def chainScore (C : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, (C i i + if h : i.val + 1 < n then C ⟨i.val + 1, h⟩ i else -C 0 i)

/-- Spacing of adjacent coplanar measurement directions. -/
private def delta (n : ℕ) : ℝ :=
  π / (2 * n)

/-- Append the negative of the first vector to a list of local vectors. -/
private def path {V : Type*} [Neg V] (a : Fin n → V) (j : ℕ) : V :=
  if h : j < n then a ⟨j, h⟩ else -a 0

private lemma pzero {V : Type*} [Neg V] (a : Fin n → V) : path a 0 = a 0 := by
  simp [path, NeZero.pos n]

private lemma pend {V : Type*} [Neg V] (a : Fin n → V) : path a n = -a 0 := by simp [path]

private lemma pat {V : Type*} [Neg V] (a : Fin n → V) (i : Fin n) : path a i.val = a i :=
  by simp [path, i.isLt]

-- The successive angular distances bound the distance between the endpoints.
private lemma angular {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : ℕ → V) (h : ‖a 0‖ = 1) (k : ℕ) :
    angle (a 0) (a k) ≤ ∑ j ∈ range k, angle (a j) (a (j + 1)) := by
  induction k with
  | zero => simp [angle_self (show a 0 ≠ 0 from fun hz ↦ by simp [hz] at h)]
  | succ k ih =>
    rw [sum_range_succ]
    exact (angle_le_angle_add_angle _ (a k) _).trans (add_le_add ih le_rfl)

private lemma length_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a + b‖ = 2 * cos (angle a b / 2) := by
  have ht := angle_nonneg a b; have hu := angle_le_pi a b
  have hc :=
    Real.cos_nonneg_of_mem_Icc
      (show angle a b / 2 ∈ Set.Icc (-(π / 2)) (π / 2) from
        ⟨by linarith [Real.pi_pos], by linarith⟩)
  have e := Real.cos_two_mul (angle a b / 2)
  rw [show 2 * (angle a b / 2) = angle a b by ring, cos_angle, ha, hb] at e
  have f := norm_add_sq_real a b; rw [ha, hb] at f; simp only [one_mul, div_one] at e
  nlinarith [norm_nonneg (a + b)]

private lemma jensen (t : Fin n → ℝ) (hn : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ π / 2)
    (hs : π / 2 ≤ ∑ i, t i) : ∑ i, cos (t i) ≤ n * cos (delta n) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let w := (n : ℝ)⁻¹
  have h :=
    strictConcaveOn_cos_Icc.concaveOn.le_map_sum (t := univ) (w := fun _ : Fin n ↦ w)
      (p := t) (fun _ _ ↦ inv_nonneg.mpr hN.le) (by simp [nsmul_eq_mul, w, hN.ne'])
      (fun i _ ↦ ⟨by linarith [hn i, Real.pi_pos], hu i⟩)
  simp only [smul_eq_mul, ← mul_sum] at h
  have ha : w * (∑ i, t i) ≤ π / 2 := by
    calc
      _ ≤ w * (∑ _i : Fin n, π / 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hu i) (inv_nonneg.mpr hN.le)
      _ = _ := by simp [w, nsmul_eq_mul, hN.ne']
  have hlo : delta n ≤ w * (∑ i, t i) := by
    unfold delta w
    rw [show π / (2 * (n : ℝ)) = (n : ℝ)⁻¹ * (π / 2) by ring]
    exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hN.le)
  have hd :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by unfold delta; positivity)
      (by linarith [Real.pi_pos] : w * (∑ i, t i) ≤ π) hlo
  have hh := mul_le_mul_of_nonneg_left (h.trans hd) hN.le
  simpa [w, ← mul_assoc, hN.ne'] using hh

private lemma vect {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : Fin n → V) (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) :
    |chainScore (fun i j ↦ inner ℝ (a i) (b j))| ≤ 2 * n * cos (delta n) := by
  let f := path a; let t := fun i : Fin n ↦ angle (f i.val) (f (i.val + 1)) / 2
  have hf (j : ℕ) : ‖f j‖ = 1 := by unfold f path; split <;> simp [ha]
  have e := angular f (hf 0) n
  rw [show f 0 = a 0 from pzero _, show f n = -a 0 from pend _,
    angle_self_neg_of_ne_zero (show a 0 ≠ 0 from fun h ↦ by simpa [h] using ha 0)] at e
  have ht : π / 2 ≤ ∑ i, t i := by
    change π / 2 ≤ ∑ i : Fin n, angle (f i.val) (f (i.val + 1)) / 2
    rw [← sum_div, Fin.sum_univ_eq_sum_range (fun j ↦ angle (f j) (f (j + 1))) n]; linarith
  have hJ :=
    jensen t (fun _ ↦ div_nonneg (angle_nonneg ..) (by norm_num))
      (fun _ ↦ by dsimp [t]; gcongr; exact angle_le_pi ..) ht
  have eq :
    chainScore (fun i j ↦ inner ℝ (a i) (b j)) =
      ∑ i : Fin n, inner ℝ (f i.val + f (i.val + 1)) (b i) :=
    by
    unfold chainScore; apply sum_congr rfl; intro i _; rw [inner_add_left]; unfold f
    rw [pat]; unfold path; split <;> simp
  rw [eq]
  calc
    _ ≤ ∑ i : Fin n, |inner ℝ (f i.val + f (i.val + 1)) (b i)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i : Fin n, 2 * cos (t i) := by
      apply sum_le_sum; intro i _
      simpa [hb, length_sum _ _ (hf _) (hf _), t] using
        abs_real_inner_le_norm (f i.val + f (i.val + 1)) (b i)
    _ ≤ _ := by rw [← mul_sum]; linarith

/-! ## B. Mixed states and the real Hilbert–Schmidt vectors -/

/-- Complex square matrices on a register. -/
private abbrev M (I : Type*) :=
  Matrix I I ℂ

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- View a matrix as a vector in complex Euclidean space with all its entries as coordinates. -/
private def flat {K : Type*} (U : M K) : EuclideanSpace ℂ (K × K) :=
  WithLp.toLp 2 (fun p ↦ U p.1 p.2)

private lemma hs {K : Type*} [Fintype K] (U V : M K) :
    inner ℝ (flat U) (flat V) = (Uᴴ * V).trace.re := by
  rw [PiLp.inner_apply]
  change (∑ p : K × K, (V p.1 p.2 * star (U p.1 p.2)).re) = _; unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Complex.re_sum]
  rw [Finset.sum_comm]; simp [mul_comm]

-- A mixed state can be represented directly by a Hilbert–Schmidt vector.
private lemma sqrtD {K : Type*} [Fintype K] (ρ : M K) (hp : ρ.PosSemidef) :
    ∃ D : M K, D * Dᴴ = ρ := by
  classical
  have h : 0 ≤ ρ := hp.nonneg
  refine ⟨CFC.sqrt ρ, ?_⟩
  rw [show (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ from (CFC.sqrt_nonneg ρ).isSelfAdjoint]
  exact CFC.sqrt_mul_sqrt_self ρ

private lemma hsunit {K : Type*} [Fintype K] [DecidableEq K] (d u : M K)
    (hd : (d * dᴴ).trace = 1) (hu : uᴴ * u = 1) : ‖flat (u * d)‖ = 1 := by
  have he := hs (u * d) (u * d)
  rw [real_inner_self_eq_norm_sq, Matrix.conjTranspose_mul] at he
  rw [show dᴴ * uᴴ * (u * d) = dᴴ * (uᴴ * u) * d by simp [Matrix.mul_assoc], hu,
    Matrix.mul_one, Matrix.trace_mul_comm, hd] at he
  simp only [Complex.one_re] at he; nlinarith [norm_nonneg (flat (u * d))]

private lemma hscorr {K : Type*} [Fintype K] (d u v : M K) (hu : u.IsHermitian) :
    inner ℝ (flat (u * d)) (flat (v * d)) = ((d * dᴴ) * (u * v)).trace.re := by
  rw [hs, Matrix.conjTranspose_mul, hu.eq]; congr 1
  rw [show dᴴ * u * (v * d) = (dᴴ * (u * v)) * d by simp [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp [Matrix.mul_assoc]

/-- Real trace pairing of an arbitrary joint matrix with the tensor-product observable. -/
private def corr (ρ : M (I × J)) (a : Fin n → M I) (b : Fin n → M J) := fun i j ↦
  (ρ * (a i ⊗ₖ b j)).trace.re

/-- **Bipartite quantum sign correlation.** For local observables $A_i,B_j$ and a joint
mixed state $\rho$, take the real part of $\operatorname{Tr}(\rho(A_i\otimes B_j))$.
With Hermitian involutions this is the expected product of two outcomes valued in $\{+1,-1\}$.

Source: S. Wehner, *Tsirelson bounds for generalized Clauser-Horne-Shimony-Holt inequalities*,
Phys. Rev. A 73 (2006), 022110, [DOI](https://doi.org/10.1103/PhysRevA.73.022110), read in
[arXiv:quant-ph/0510076v2, Theorem 1, p. 3 and Theorem 2,
pp. 6–8](https://arxiv.org/pdf/quant-ph/0510076v2#page=6). -/
def quantumCorrelation (ρ : MState (I × J)) (A : Fin n → Matrix I I ℂ)
    (B : Fin n → Matrix J J ℂ) (i j : Fin n) : ℝ :=
  (ρ.m * (A i ⊗ₖ B j)).trace.re

private lemma quantum (ρ : M (I × J)) (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (a : Fin n → M I) (b : Fin n → M J) (ha : ∀ i, (a i).IsHermitian ∧ a i * a i = 1)
    (hb : ∀ j, (b j).IsHermitian ∧ b j * b j = 1) :
    |chainScore (corr ρ a b)| ≤ 2 * n * cos (delta n) := by
  obtain ⟨d, hd⟩ := sqrtD ρ hp; let u := fun i ↦ a i ⊗ₖ (1 : M J)
  let v := fun j ↦ (1 : M I) ⊗ₖ b j
  have eu (i) : (u i)ᴴ = u i := by simp [u, Matrix.conjTranspose_kronecker, (ha i).1.eq]
  have ev (j) : (v j)ᴴ = v j := by simp [v, Matrix.conjTranspose_kronecker, (hb j).1.eq]
  have un (i) : (u i)ᴴ * u i = 1 := by
    rw [eu]
    simp [u, ← Matrix.mul_kronecker_mul, (ha i).2]
  have vn (j) : (v j)ᴴ * v j = 1 := by
    rw [ev]
    simp [v, ← Matrix.mul_kronecker_mul, (hb j).2]
  have e (i j) : inner ℝ (flat (u i * d)) (flat (v j * d)) = corr ρ a b i j := by
    rw [hscorr _ _ _ (eu i), hd]; simp [u, v, corr, ← Matrix.mul_kronecker_mul]
  have h :=
    vect (fun i ↦ flat (u i * d)) (fun j ↦ flat (v j * d))
      (fun i ↦ hsunit _ _ (hd ▸ ht) (un i)) (fun j ↦ hsunit _ _ (hd ▸ ht) (vn j))
  simpa only [e] using h

/-- **Tsirelson bound for a finite-dimensional chained experiment.** Let the parties share any
bipartite density matrix, including a mixed state, and choose $n$ Hermitian observables apiece
whose squares are identities. The absolute chained score of their tensor-product correlations
is at most $2n\cos(\pi/(2n))$. The local dimensions need not agree.

Source: S. Wehner, *Tsirelson bounds for generalized Clauser-Horne-Shimony-Holt inequalities*,
Phys. Rev. A 73 (2006), 022110, [DOI](https://doi.org/10.1103/PhysRevA.73.022110), read in
[arXiv:quant-ph/0510076v2, Theorem 1, p. 3 and Theorem 2,
pp. 6–8](https://arxiv.org/pdf/quant-ph/0510076v2#page=6). The proof is given here. -/
theorem quantum_bound (ρ : MState (I × J)) (A : Fin n → Matrix I I ℂ)
    (B : Fin n → Matrix J J ℂ) (hA : ∀ i, (A i).IsHermitian ∧ A i * A i = 1)
    (hB : ∀ j, (B j).IsHermitian ∧ B j * B j = 1) :
    |chainScore (quantumCorrelation ρ A B)| ≤ 2 * n * cos (π / (2 * n)) :=
  quantum ρ.m ρ.psd ρ.tr' A B hA hB

/-! ## C. Classical assignments and their mixtures -/

/-- Numerical sign encoded by a Boolean outcome. -/
private def sign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Joint deterministic data for all local measurement choices. -/
private abbrev Strat (n : ℕ) :=
  (Fin n → Bool) × (Fin n → Bool)

/-- Correlation for a fixed pair of deterministic assignments. -/
private def detCorr (s : Strat n) (i j : Fin n) : ℝ :=
  sign (s.1 i) * sign (s.2 j)

/-- **Classical correlation with shared randomness.** Sample a pair of deterministic sign
assignments according to an arbitrary joint probability distribution, and average the product
of the selected local signs. The bit `false` represents $+1$ and `true` represents $-1$.

Source: S. Wehner, *Tsirelson bounds for generalized Clauser-Horne-Shimony-Holt inequalities*,
Phys. Rev. A 73 (2006), 022110, [DOI](https://doi.org/10.1103/PhysRevA.73.022110), read in
[arXiv:quant-ph/0510076v2, p. 2](https://arxiv.org/pdf/quant-ph/0510076v2#page=2); Peres [11]
and Braunstein–Caves [3], as attributed by Wehner (not read). This shared-randomness model of
classical correlations is defined here. -/
def classicalCorrelation (p : PMF ((Fin n → Bool) × (Fin n → Bool))) (i j : Fin n) : ℝ :=
  ∑ s, (p s).toReal * ((if s.1 i then (-1 : ℝ) else 1) * (if s.2 j then (-1 : ℝ) else 1))

omit [NeZero n] in
private lemma local_form (p : PMF (Strat n)) (i j : Fin n) :
    classicalCorrelation p i j = ∑ s, (p s).toReal * detCorr s i j := rfl

private lemma sqsg (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

private lemma sign_path (a : Fin n → Bool) (j : ℕ) :
    path (sign ∘ a) j * path (sign ∘ a) j = 1 := by unfold path; split <;> simp [sqsg]

-- The product of adjacent signs telescopes to the reversed endpoint sign.
private lemma flip (a : Fin n → Bool) :
    ∃ k : Fin n, path (sign ∘ a) (k.val + 1) = -sign (a k) := by
  let f := path (sign ∘ a); let g := fun j : ℕ ↦ f j * f (j + 1)
  have telesc (k : ℕ) : (∏ j ∈ range k, g j) = f 0 * f k := by
    induction k with
    | zero => exact (by simpa [f] using (sign_path a 0).symm)
    | succ k ih =>
      rw [prod_range_succ, ih]; unfold g
      calc
        _ = f 0 * (f k * f k) * f (k + 1) := by ring
        _ = _ := by rw [sign_path]; ring
  have hp : (∏ i : Fin n, g i.val) = -1 := by
    rw [Fin.prod_univ_eq_prod_range g n, telesc]
    simp [f, pzero, pend, sqsg]
  by_contra! h
  have hh (i : Fin n) : g i.val = 1 := by
    have e : (f (i.val + 1) - f i.val) * (f (i.val + 1) + f i.val) = 0 := by
      unfold f
      nlinarith [sign_path a (i.val + 1), sign_path a i.val]
    have en : f (i.val + 1) ≠ -f i.val := by simpa [f, pat] using h i
    have ex : f (i.val + 1) = f i.val :=
      sub_eq_zero.mp
        ((mul_eq_zero.mp e).resolve_right (fun ez ↦ en (eq_neg_of_add_eq_zero_left ez)))
    unfold g; rw [ex]; exact sign_path ..
  norm_num [hh] at hp

private lemma det_bd (s : Strat n) : |chainScore (detCorr s)| ≤ 2 * n - 2 := by
  let a := sign ∘ s.1; let f := path a
  let d := fun i : Fin n ↦ (a i + f (i.val + 1)) * sign (s.2 i)
  have eq : chainScore (detCorr s) = ∑ i, d i := by
    unfold chainScore; apply sum_congr rfl
    intro i _; simp only [d, f, path, a, detCorr, Function.comp_apply]; split <;> ring
  obtain ⟨k, hk⟩ := flip s.1
  have hz : d k = 0 := by dsimp [d, f, a]; rw [hk]; ring
  have le (i : Fin n) : |d i| ≤ if i = k then 0 else 2 := by
    by_cases hi : i = k
    · subst i; simp [hz]
    · rw [ite_eq_right hi]; dsimp [d, f, a, path, sign]; split <;> split_ifs <;> norm_num
  rw [eq]
  calc
    _ ≤ ∑ i : Fin n, |d i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i : Fin n, if i = k then (0 : ℝ) else 2 := (sum_le_sum fun i _ ↦ le i)
    _ = _ := by
      have hh (i : Fin n) :
        (if i = k then (0 : ℝ) else 2) = 2 - (if i = k then 2 else 0) := by
        split <;> norm_num
      simp_rw [hh]; rw [sum_sub_distrib]; simp; ring

private lemma lscore (p : PMF (Strat n)) :
    chainScore (classicalCorrelation p) = ∑ s : Strat n, (p s).toReal * chainScore (detCorr s) := by
  unfold chainScore; simp only [local_form]; simp_rw [mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro i _
  split <;> simp [mul_add, Finset.sum_add_distrib, mul_neg]

private lemma lbound (p : PMF (Strat n)) : |chainScore (classicalCorrelation p)| ≤ 2 * n - 2 := by
  rw [lscore]; refine (abs_sum_le_sum_abs ..).trans ?_
  have he : ∑ s : Strat n, (p s).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ ↦ p.apply_ne_top i), ←
      tsum_fintype (L := .unconditional _), p.tsum_coe, ENNReal.toReal_one]
  calc
    _ ≤ ∑ s : Strat n, (p s).toReal * (2 * n - 2) := by
      apply sum_le_sum; intro s _
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (det_bd s) ENNReal.toReal_nonneg
    _ = _ := by rw [← sum_mul, he, one_mul]

/-- The local strategy that always returns a positive sign. -/
private def plus (n : ℕ) : Strat n :=
  (fun _ ↦ false, fun _ ↦ false)

private lemma allplus : chainScore (classicalCorrelation (PMF.pure (plus n))) = 2 * n - 2 := by
  rw [lscore]
  simp only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
    ENNReal.toReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  unfold chainScore detCorr plus; let k : Fin n := ⟨n - 1, by have hn := NeZero.pos n; omega⟩
  have he (i : Fin n) :
    (1 + (if i.val + 1 < n then (1 : ℝ) else -1)) = 2 - (if i = k then 2 else 0) := by
    by_cases hi : i = k
    · subst i; dsimp [k]
      split <;>
        first
        | omega
        | norm_num
    · rw [ite_eq_right hi,
        ite_eq_left (by by_contra! hh; exact hi (Fin.ext (by dsimp [k]; omega)))]
      norm_num
  simp only [sign, Bool.false_eq_true, ite_false, one_mul, dite_eq_ite]
  simp_rw [he]; rw [sum_sub_distrib]; simp; ring

/-- **Sharp classical bound for the chained Bell score.** Allow any shared random choice of a
pair of deterministic local sign assignments on the $n$ settings. The greatest absolute score is
$2n-2$, attained by always returning $+1$ on both sides. For $n=1$ the two terms cancel.

Source: S. Wehner, *Tsirelson bounds for generalized Clauser-Horne-Shimony-Holt inequalities*,
Phys. Rev. A 73 (2006), 022110, [DOI](https://doi.org/10.1103/PhysRevA.73.022110), read in
[arXiv:quant-ph/0510076v2, p. 2](https://arxiv.org/pdf/quant-ph/0510076v2#page=2); Peres [11]
and Braunstein–Caves [3], as attributed by Wehner (not read). Wehner states the bound
$2n-2$; its attainment and the shared-randomness formulation are proved here. -/
theorem classical_maximum :
    IsGreatest {r : ℝ | ∃ p : PMF ((Fin n → Bool) × (Fin n → Bool)),
      r = |chainScore (classicalCorrelation p)|} (2 * n - 2) := by
  constructor
  · refine ⟨PMF.pure (plus n), ?_⟩
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    rw [allplus, abs_of_nonneg (by linarith)]
  · rintro r ⟨p, rfl⟩; exact lbound p

/-! ## D. Attainment with a Bell pair -/

/-- Computational basis of one qubit. -/
private abbrev Q :=
  Fin 2

/-- **Coplanar qubit spin observable.** At angle $t$ in the $ZX$ plane the measurement matrix
is $M(t)=\cos(t)Z+\sin(t)X$, where $Z$ and $X$ are the Pauli matrices. Its two eigenvalues
are $+1$ and $-1$.

Source: S. Wehner, *Tsirelson bounds for generalized Clauser-Horne-Shimony-Holt inequalities*,
Phys. Rev. A 73 (2006), 022110, [DOI](https://doi.org/10.1103/PhysRevA.73.022110), read in
[arXiv:quant-ph/0510076v2, Theorem 2, primal vectors,
p. 6](https://arxiv.org/pdf/quant-ph/0510076v2#page=6), and the EPR observation on p. 8.
Peres [11] for the directions, as attributed by Wehner (not read). This observable is defined
here. -/
def qubitObservable (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  cos t • σ3 + sin t • σ1

/-- Computational-basis amplitudes of the two-qubit Bell pair. -/
private def phi (ij : Q × Q) : ℂ :=
  if ij.1 = ij.2 then ((Real.sqrt 2)⁻¹ : ℝ) else 0

/-- Matrix entries used to evaluate the pure maximally entangled state. -/
private def epr : M (Q × Q) :=
  vecMulVec phi (star phi)

private lemma mes : (MState.pure (Ket.MES Q)).m = epr := by
  ext i j; rw [MState.pure_apply]; change _ = phi i * star (phi j)
  have h (i : Q × Q) : (Ket.MES Q) i = phi i := by
    rcases i with ⟨i, j⟩
    simp [Ket.apply, Ket.MES, phi, Q, one_div]
  rw [h, h]; rfl

private lemma meas_ok (t : ℝ) :
    (qubitObservable t).IsHermitian ∧ qubitObservable t * qubitObservable t = 1 := by
  constructor
  · ext j k
    fin_cases j <;> fin_cases k <;>
      simp [qubitObservable, PauliMatrix.pauliMatrix, Matrix.conjTranspose_apply, Complex.real_smul,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
  · ext j k
    fin_cases j <;> fin_cases k <;>
        norm_num [qubitObservable, PauliMatrix.pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.one_apply, Complex.real_smul] <;>
      first
      | linear_combination Complex.sin_sq_add_cos_sq (t : ℂ)
      | ring

private lemma trace_meas (t u : ℝ) :
    (epr * (qubitObservable t ⊗ₖ qubitObservable u)).trace.re = cos (t - u) := by
  rw [Real.cos_sub]
  norm_num [epr, phi, qubitObservable, PauliMatrix.pauliMatrix, Matrix.vecMulVec, Matrix.trace,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul,
    Complex.star_def, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt, Complex.mul_re,
    -Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

/-- Evenly spaced measurement axes on the first qubit. -/
private def alice (n : ℕ) (i : Fin n) :=
  qubitObservable (2 * i.val * delta n)

/-- Measurement axes on the second qubit, displaced by half the spacing on each side. -/
private def bob (n : ℕ) (j : Fin n) :=
  qubitObservable ((2 * j.val + 1) * delta n)

private lemma attain : chainScore (corr epr (alice n) (bob n)) = 2 * n * cos (delta n) := by
  have hd : (2 * (n : ℝ)) * delta n = π := by unfold delta; field_simp [NeZero.ne n]
  have reg (i : Fin n) : corr epr (alice n) (bob n) i i = cos (delta n) := by
    unfold corr alice bob
    rw [trace_meas,
      show 2 * (i.val : ℝ) * delta n - (2 * (i.val : ℝ) + 1) * delta n = -delta n by ring,
      Real.cos_neg]
  have e (i : Fin n) :
    (if h : i.val + 1 < n then corr epr (alice n) (bob n) ⟨i.val + 1, h⟩ i
      else -corr epr (alice n) (bob n) 0 i) =
      cos (delta n) := by
    split
    next hi => unfold corr alice bob; rw [trace_meas]; congr 1; push_cast; ring
    next hi =>
      have hl : i.val + 1 = n := by omega
      have hl' : (i.val : ℝ) + 1 = n := by exact_mod_cast hl
      unfold corr alice bob; rw [trace_meas]
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_sub, Real.cos_neg]
      have eq : (2 * (i.val : ℝ) + 1) * delta n = π - delta n := by
        nlinarith [show
            (2 * (i.val : ℝ) + 1) * delta n = (2 * ((i.val : ℝ) + 1)) * delta n - delta n
            by ring,
          show 2 * ((i.val : ℝ) + 1) * delta n = π by rw [hl', hd]]
      rw [eq, Real.cos_pi_sub]; ring
  unfold chainScore; simp_rw [e, reg]; simp [nsmul_eq_mul]; ring

/-- **Bell-pair correlations for coplanar spin axes.** Write $M(t)=\cos(t)Z+\sin(t)X$.
On the Bell pair $\Phi^+=(|00\rangle+|11\rangle)/\sqrt2$, the expected product of outcomes
for Alice's $M(t)$ and Bob's $M(u)$ is $\cos(t-u)$. Each $M(t)$ is a Hermitian involution.

Source: S. Wehner, *Tsirelson bounds for generalized Clauser-Horne-Shimony-Holt inequalities*,
Phys. Rev. A 73 (2006), 022110, [DOI](https://doi.org/10.1103/PhysRevA.73.022110), read in
[arXiv:quant-ph/0510076v2, Theorem 1, p. 3](https://arxiv.org/pdf/quant-ph/0510076v2#page=3),
for realization of vector inner products with a maximally entangled state. The explicit
coplanar qubit trace identity is proved here. -/
lemma bell_pair_correlation (t u : ℝ) :
    (qubitObservable t).IsHermitian ∧ qubitObservable t * qubitObservable t = 1 ∧
    (((MState.pure (Ket.MES (Fin 2))).m * (qubitObservable t ⊗ₖ qubitObservable u)).trace.re =
      cos (t - u)) := by
  exact ⟨(meas_ok t).1, (meas_ok t).2, by rw [mes]; exact trace_meas t u⟩

/-- **Qubit attainment of the chained quantum bound.** For $\delta=\pi/(2n)$, let Alice's $i$th
observable be $M(2i\delta)$ and Bob's $M((2i+1)\delta)$, where $M(t)=\cos(t)Z+\sin(t)X$
uses the Pauli matrices and $i$ starts at zero. For their shared
Bell pair $\Phi^+$ the signed score is $2n\cos\delta$: each positive edge gives $\cos\delta$,
and the unsigned closing correlation is $-\cos\delta$.

Source: S. Wehner, *Tsirelson bounds for generalized Clauser-Horne-Shimony-Holt inequalities*,
Phys. Rev. A 73 (2006), 022110, [DOI](https://doi.org/10.1103/PhysRevA.73.022110), read in
[arXiv:quant-ph/0510076v2, Theorem 2, primal vectors,
p. 6](https://arxiv.org/pdf/quant-ph/0510076v2#page=6), and the EPR observation on p. 8.
Peres [11] for the directions, as attributed by Wehner (not read). -/
theorem qubit_attainment :
    let δ := π / (2 * (n : ℝ))
    let A := fun i : Fin n ↦ qubitObservable (2 * i.val * δ)
    let B := fun j : Fin n ↦ qubitObservable ((2 * j.val + 1) * δ)
    chainScore (quantumCorrelation (MState.pure (Ket.MES (Fin 2))) A B) = 2 * n * cos δ := by
  change chainScore (corr (MState.pure (Ket.MES Q)).m (alice n) (bob n)) = _
  rw [mes]; exact attain

/-- **Attained quantum maximum for the chained Bell expression.** For $n$ settings on each side,
the greatest absolute score over all finite-dimensional states and local Hermitian involutions
is $2n\cos(\pi/(2n))$. The dimensions in the optimizing set are free; local dimension two
on both sides suffices. When $n=1$ the score is zero.

Source: S. Wehner, *Tsirelson bounds for generalized Clauser-Horne-Shimony-Holt inequalities*,
Phys. Rev. A 73 (2006), 022110, [DOI](https://doi.org/10.1103/PhysRevA.73.022110), read in
[arXiv:quant-ph/0510076v2, Theorem 1, p. 3 and Theorem 2,
pp. 6–8](https://arxiv.org/pdf/quant-ph/0510076v2#page=6). -/
theorem quantum_maximum : IsGreatest {r : ℝ | ∃ (d e : ℕ) (ρ : MState (Fin d × Fin e))
    (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (B : Fin n → Matrix (Fin e) (Fin e) ℂ),
    (∀ i, (A i).IsHermitian ∧ A i * A i = 1) ∧ (∀ j, (B j).IsHermitian ∧ B j * B j = 1) ∧
      r = |chainScore (quantumCorrelation ρ A B)|} (2 * n * cos (π / (2 * n))) := by
  constructor
  · let ρ := MState.pure (Ket.MES Q)
    have ha (i : Fin n) : (alice n i).IsHermitian ∧ alice n i * alice n i = 1 := meas_ok _
    have hb (j : Fin n) : (bob n j).IsHermitian ∧ bob n j * bob n j = 1 := meas_ok _
    refine ⟨2, 2, ρ, alice n, bob n, ha, hb, ?_⟩
    have hn := (abs_nonneg _).trans (quantum_bound ρ (alice n) (bob n) ha hb)
    have eq : chainScore (quantumCorrelation ρ (alice n) (bob n)) = _ := qubit_attainment
    rw [eq, abs_of_nonneg hn]
  · rintro r ⟨d, e, ρ, A, B, hA, hB, rfl⟩; exact quantum_bound ρ A B hA hB

end ChainedBell
