/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Lattice
import CSLibExt.MachineLearning.LinearBandit.EllipticalPotential
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.LeftRightNhds

/-!
# The Eluder dimension

The Eluder dimension of a class of real functions on a set of actions (Russo and Van Roy,
Definitions 2–3): an action is `ε`-dependent on a list of actions when every two functions of the
class that are close on the list are close at the action; the `ε`-Eluder dimension is the supremum
of the lengths of the lists whose elements are `ε'`-independent of their predecessors, for one
`ε' ≥ ε`.

## Main definitions

* `EluderDimension.Dependent`, `EluderDimension.Independent`, `EluderDimension.Admissible`.
* `EluderDimension.eluderDimension`: the `ε`-Eluder dimension, in `ℕ∞`.

## Main statements

* `EluderDimension.eluderDimension_linear`: for linear classes in `d` dimensions with bounded
  features and parameters, the Eluder dimension is finite at every positive tolerance and is
  `O(d log(1/ε))` as `ε → 0⁺`.

## Proof of the linear bound

Let `x_1, …, x_τ` be admissible at `ε`, each `ε'`-independent of its predecessors for one
`ε' ≥ ε > 0`. For the `k`-th element there are two functions of the class, with parameters at
distance `w_k`, `‖w_k‖ ≤ 2S`, such that `∑_{j < k} ⟨φ(x_j), w_k⟩² ≤ ε'²` and
`|⟨φ(x_k), w_k⟩| > ε'`. With `λ = ε'² / (4S² + 1)` and the Gram matrices
`V_k = λ I + ∑_{j < k} φ(x_j) φ(x_j)ᵀ`, this gives `w_kᵀ V_k w_k ≤ 2ε'²`, and the Cauchy–Schwarz
inequality for the inner product of `V_k` gives `φ(x_k)ᵀ V_k⁻¹ φ(x_k) > 1/2`. The elliptical
potential lemma (`LinearBandit.elliptical_potential_lemma`) then bounds `τ / 2` by
`2d log(1 + τ L² / (d λ))`, hence `τ ≤ d (8 log(1 + L² (4S² + 1) / ε²) + 8 log 8)`, which is finite
and at most `17 d log(1/ε)` for `ε` small enough.

## References

* D. Russo and B. Van Roy, *Learning to Optimize via Posterior Sampling*, Mathematics of
  Operations Research 39 (2014), arXiv:1301.2609, Definitions 2–3 and Example 7.
* C. Jin, Q. Liu and S. Miryoosefi, *Bellman Eluder Dimension: New Rich Classes of RL Problems,
  and Sample-Efficient Algorithms*, NeurIPS (2021), arXiv:2102.00815, Definitions 4–5.
-/

open scoped Topology Matrix

universe u

namespace Cslib.MachineLearning.EluderDimension

/-- An action `a` is `ε`-dependent on a list `xs` of actions with respect to `F` when every two
functions `f, g ∈ F` whose disagreement on `xs` is small, `√(∑_{x ∈ xs} (f x - g x)²) ≤ ε`, also
satisfy `|f a - g a| ≤ ε`. -/
@[expose]
public def Dependent {A : Type u} (F : Set (A → ℝ)) (ε : ℝ) (xs : List A) (a : A) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F,
    Real.sqrt ((xs.map fun x ↦ (f x - g x) ^ 2).sum) ≤ ε → |f a - g a| ≤ ε

/-- Independence is the negation of dependence. -/
@[expose]
public def Independent {A : Type u} (F : Set (A → ℝ)) (ε : ℝ) (xs : List A) (a : A) : Prop :=
  ¬Dependent F ε xs a

/-- A list of actions is admissible at tolerance `ε` when there is one shared tolerance `ε' ≥ ε`
at which each element is `ε'`-independent of its predecessors. -/
@[expose]
public def Admissible {A : Type u} (F : Set (A → ℝ)) (ε : ℝ) (xs : List A) : Prop :=
  ∃ ε' : ℝ, ε ≤ ε' ∧
    ∀ i : Fin xs.length, Independent F ε' (xs.take i.val) (xs.get i)

/-- The `ε`-Eluder dimension of `F`: the supremum, in the extended naturals, of the lengths of the
finite lists of actions admissible for `F` at `ε`. It is `⊤` when these lengths are unbounded.
The definition accepts any real `ε`. -/
@[expose]
public noncomputable def eluderDimension {A : Type u} (F : Set (A → ℝ)) (ε : ℝ) : ℕ∞ :=
  sSup {n | ∃ xs : List A, Admissible F ε xs ∧ n = (xs.length : ℕ∞)}

/-! ### Linear classes -/

section Linear

open Cslib.MachineLearning.LinearBandit

/- The Cauchy–Schwarz inequality for the inner product `(x, y) ↦ xᵀ M y` of a positive
semidefinite matrix `M`: `(xᵀ M y)² ≤ (xᵀ M x) (yᵀ M y)`. -/
private theorem sq_dotProduct_mulVec_le {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (x y : ι → ℝ) :
    (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) := by
  let _ := M.toSeminormedAddCommGroup hM
  let _ := M.toInnerProductSpace hM
  have h := real_inner_mul_inner_self_le x y
  change ((M *ᵥ y) ⬝ᵥ star x) * ((M *ᵥ y) ⬝ᵥ star x) ≤
    ((M *ᵥ x) ⬝ᵥ star x) * ((M *ᵥ y) ⬝ᵥ star y) at h
  simp only [star_trivial, dotProduct_comm (M *ᵥ _) _] at h
  nlinarith

/- For a positive definite matrix `V`, `(u ⬝ b)² ≤ (uᵀ V u) (bᵀ V⁻¹ b)`. -/
private theorem sq_dotProduct_le_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ}
    (hV : V.PosDef) (u b : ι → ℝ) :
    (u ⬝ᵥ b) ^ 2 ≤ (u ⬝ᵥ (V *ᵥ u)) * (b ⬝ᵥ (V⁻¹ *ᵥ b)) := by
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have hVw : V *ᵥ (V⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have h := sq_dotProduct_mulVec_le hV.posSemidef u (V⁻¹ *ᵥ b)
  rwa [hVw, dotProduct_comm (V⁻¹ *ᵥ b) b] at h

/- The quadratic form of an outer product: `wᵀ (u uᵀ) w = (u ⬝ w)²`. -/
private theorem dotProduct_vecMulVec_mulVec {ι : Type*} [Fintype ι] (u w : ι → ℝ) :
    w ⬝ᵥ (Matrix.vecMulVec u u *ᵥ w) = (u ⬝ᵥ w) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/- The quadratic form of the Gram matrix `V_k = λ I + ∑_{j < k} a_j a_jᵀ`:
`wᵀ V_k w = λ (w ⬝ w) + ∑_{j < k} (a_j ⬝ w)²`. -/
private theorem dotProduct_ellipticalGram_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (a : ℕ → ι → ℝ) (k : ℕ) (w : ι → ℝ) :
    w ⬝ᵥ (ellipticalGram (lam • (1 : Matrix ι ι ℝ)) a k *ᵥ w) =
      lam * (w ⬝ᵥ w) + ∑ j ∈ Finset.range k, (a j ⬝ᵥ w) ^ 2 := by
  rw [ellipticalGram, Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ dotProduct_vecMulVec_mulVec (a j) w)

/- The sum over the first `i ≤ xs.length` elements of a list, as a sum over `j < i`. -/
private theorem sum_map_take_eq {β : Type*} (xs : List β) (h : β → ℝ) :
    ∀ i, i ≤ xs.length → ((xs.take i).map h).sum =
      ∑ j ∈ Finset.range i, (if hj : j < xs.length then h xs[j] else 0)
  | 0, _ => by simp
  | i + 1, hi => by
    have hi' : i < xs.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hi', List.map_append, List.sum_append,
      sum_map_take_eq xs h i hi'.le, Finset.sum_range_succ]
    simp [hi']

/- The arithmetic of the bound: for `x, B ≥ 0`, `x ≤ 4 log(1 + x B)` gives
`x ≤ 8 log(1 + B) + 8 log 8`. -/
private theorem le_of_le_four_mul_log {x B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B)
    (h : x ≤ 4 * Real.log (1 + x * B)) : x ≤ 8 * Real.log (1 + B) + 8 * Real.log 8 := by
  have h1 : Real.log (1 + x * B) ≤ Real.log (1 + x) + Real.log (1 + B) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h2 : Real.log (1 + x) ≤ Real.log 8 + ((1 + x) / 8 - 1) := by
    have e : 1 + x = 8 * ((1 + x) / 8) := by ring
    rw [e, Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < (1 + x) / 8 by positivity)
    rw [show 8 * ((1 + x) / 8) / 8 = (1 + x) / 8 by ring]
    linarith
  linarith

variable {A : Type u} {d : ℕ} {φ : A → EuclideanSpace ℝ (Fin d)} {F : Set (A → ℝ)} {L S : ℝ}

/- The feature vectors of a list of actions, numbered from `0`, and `0` past its end. -/
private noncomputable def features (φ : A → EuclideanSpace ℝ (Fin d)) (xs : List A) (k : ℕ) :
    Fin d → ℝ :=
  if hk : k < xs.length then (φ xs[k]).ofLp else 0

/- A linear function is a dot product of the feature vector with the parameter. -/
private theorem apply_eq_dotProduct {f : A → ℝ} {ρ : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ a, f a = inner ℝ (φ a) ρ) (a : A) : f a = (φ a).ofLp ⬝ᵥ ρ.ofLp := by
  rw [hf, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/- The squared norm of a vector of `EuclideanSpace` is its dot product with itself. -/
private theorem ofLp_dotProduct_self (x : EuclideanSpace ℝ (Fin d)) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/- The key step: let the parameters of the functions of `F` have norms at most `S ≥ 0`, let `xs` be
a list each element of which is `ε'`-independent of its predecessors, with `ε' > 0`, and let
`λ = ε'² / (4S² + 1)`. Then every element `k < xs.length` has
`φ(x_k)ᵀ V_k⁻¹ φ(x_k) > 1/2` for the Gram matrix `V_k = λ I + ∑_{j < k} φ(x_j) φ(x_j)ᵀ`. -/
private theorem half_lt_ellipticalQuadratic (hS : 0 ≤ S)
    (hF : ∀ f ∈ F, ∃ ρ : EuclideanSpace ℝ (Fin d), ‖ρ‖ ≤ S ∧ ∀ a, f a = inner ℝ (φ a) ρ)
    {ε' : ℝ} (hε' : 0 < ε') {xs : List A}
    (hxs : ∀ i : Fin xs.length, Independent F ε' (xs.take i.val) (xs.get i))
    (k : ℕ) (hk : k < xs.length) :
    1 / 2 < ellipticalQuadratic ((ε' ^ 2 / (4 * S ^ 2 + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
      (features φ xs) k := by
  set lam := ε' ^ 2 / (4 * S ^ 2 + 1) with hlam_def
  have hlam : 0 < lam := by positivity
  have hV0 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  have hV := ellipticalGram_posDef hV0 (features φ xs) k
  -- the two functions given by the independence of `x_k`
  have hind := hxs ⟨k, hk⟩
  simp only [Independent, Dependent, not_forall, not_le, exists_prop] at hind
  obtain ⟨f, hfF, g, hgF, hsum, hgap⟩ := hind
  obtain ⟨ρf, hρf, hf⟩ := hF f hfF
  obtain ⟨ρg, hρg, hg⟩ := hF g hgF
  set w : Fin d → ℝ := (ρf - ρg).ofLp with hw_def
  have hfg : ∀ a, f a - g a = (φ a).ofLp ⬝ᵥ w := fun a ↦ by
    rw [apply_eq_dotProduct hf, apply_eq_dotProduct hg, hw_def, WithLp.ofLp_sub,
      dotProduct_sub]
  -- `∑_{j < k} (a_j ⬝ w)² ≤ ε'²`
  have hsum' : ∑ j ∈ Finset.range k, (features φ xs j ⬝ᵥ w) ^ 2 ≤ ε' ^ 2 := by
    have e := sum_map_take_eq xs (fun x ↦ (f x - g x) ^ 2) k hk.le
    have e2 : ∑ j ∈ Finset.range k,
        (if hj : j < xs.length then (fun x ↦ (f x - g x) ^ 2) xs[j] else 0) =
        ∑ j ∈ Finset.range k, (features φ xs j ⬝ᵥ w) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjl : j < xs.length := (Finset.mem_range.1 hj).trans hk
      simp only [hjl, features, hfg, ↓reduceDIte]
    rw [e2] at e
    rw [← e]
    exact (Real.sqrt_le_iff.1 hsum).2
  -- `w ⬝ w ≤ 4 S²`
  have hww : w ⬝ᵥ w ≤ 4 * S ^ 2 := by
    rw [hw_def, ofLp_dotProduct_self]
    have h2 : ‖ρf - ρg‖ ≤ 2 * S := (norm_sub_le _ _).trans (by linarith)
    have := mul_le_mul h2 h2 (norm_nonneg _) (by linarith)
    nlinarith
  -- `wᵀ V_k w ≤ 2 ε'²`
  have hquad : w ⬝ᵥ (ellipticalGram (lam • (1 : Matrix (Fin d) (Fin d) ℝ)) (features φ xs) k *ᵥ
      w) ≤ 2 * ε' ^ 2 := by
    rw [dotProduct_ellipticalGram_mulVec]
    have hl : lam * (w ⬝ᵥ w) ≤ ε' ^ 2 := by
      calc lam * (w ⬝ᵥ w) ≤ lam * (4 * S ^ 2) := mul_le_mul_of_nonneg_left hww hlam.le
        _ ≤ lam * (4 * S ^ 2 + 1) := by nlinarith
        _ = ε' ^ 2 := by rw [hlam_def]; field_simp
    linarith
  -- `ε'² < (a_k ⬝ w)²`
  have hak : features φ xs k = (φ (xs.get ⟨k, hk⟩)).ofLp := by
    simp [features, hk]
  have hgap' : ε' ^ 2 < (features φ xs k ⬝ᵥ w) ^ 2 := by
    rw [hak, ← hfg]
    have := mul_self_lt_mul_self hε'.le hgap
    rw [abs_mul_abs_self] at this
    nlinarith
  -- Cauchy–Schwarz in the inner product of `V_k`
  have hcs := sq_dotProduct_le_mul hV w (features φ xs k)
  rw [dotProduct_comm w] at hcs
  have hq0 := ellipticalQuadratic_nonneg hV0 (features φ xs) k
  have hwV0 : 0 ≤ w ⬝ᵥ (ellipticalGram (lam • (1 : Matrix (Fin d) (Fin d) ℝ))
      (features φ xs) k *ᵥ w) := by
    simpa using hV.posSemidef.dotProduct_mulVec_nonneg w
  change 1 / 2 < features φ xs k ⬝ᵥ ((ellipticalGram (lam • (1 : Matrix (Fin d) (Fin d) ℝ))
    (features φ xs) k)⁻¹ *ᵥ features φ xs k)
  by_contra hcon
  push Not at hcon
  have : (features φ xs k ⬝ᵥ w) ^ 2 ≤ 2 * ε' ^ 2 * (1 / 2) :=
    hcs.trans (mul_le_mul hquad hcon (le_trans hq0 (le_of_eq rfl)) (by positivity))
  nlinarith

/- The length bound: let the features have norms at most `L ≥ 0` and the parameters of the
functions of `F` norms at most `S ≥ 0`, and let `ε > 0`. Every list admissible for `F` at `ε` has
length at most `d (8 log(1 + L² (4S² + 1) / ε²) + 8 log 8)`. -/
private theorem length_le_of_admissible (hL : 0 ≤ L) (hS : 0 ≤ S) (hφ : ∀ a, ‖φ a‖ ≤ L)
    (hF : ∀ f ∈ F, ∃ ρ : EuclideanSpace ℝ (Fin d), ‖ρ‖ ≤ S ∧ ∀ a, f a = inner ℝ (φ a) ρ)
    {ε : ℝ} (hε : 0 < ε) {xs : List A} (hxs : Admissible F ε xs) :
    (xs.length : ℝ) ≤
      d * (8 * Real.log (1 + L ^ 2 * (4 * S ^ 2 + 1) / ε ^ 2) + 8 * Real.log 8) := by
  obtain ⟨ε', hεε', hind⟩ := hxs
  have hε' : 0 < ε' := hε.trans_le hεε'
  set lam := ε' ^ 2 / (4 * S ^ 2 + 1) with hlam_def
  have hlam : 0 < lam := by positivity
  have hV0 : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  have hhalf := half_lt_ellipticalQuadratic hS hF hε' hind
  set τ := xs.length with hτ
  have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hB0 : 0 ≤ L ^ 2 * (4 * S ^ 2 + 1) / ε ^ 2 := by positivity
  have hlogB : 0 ≤ Real.log (1 + L ^ 2 * (4 * S ^ 2 + 1) / ε ^ 2) :=
    Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · -- in dimension `0` every quadratic form is `0`, so the list is empty
    subst hd
    rcases Nat.eq_zero_or_pos τ with h0 | hpos
    · simp [h0]
    · have := hhalf 0 hpos
      simp [ellipticalQuadratic, dotProduct] at this
      linarith
  -- the elliptical potential lemma
  have ha : ∀ k < τ, features φ xs k ⬝ᵥ features φ xs k ≤ L ^ 2 := by
    intro k hk
    have hk' : k < xs.length := hk
    simp only [features, hk', ↓reduceDIte, ofLp_dotProduct_self]
    exact pow_le_pow_left₀ (norm_nonneg _) (hφ _) 2
  have hcard : 0 < Fintype.card (Fin d) := by simpa using hd
  obtain ⟨h1, h2⟩ := elliptical_potential_lemma hV0 (features φ xs) hL τ ha hcard
  -- each potential exceeds `1/2`
  have hpot : (τ : ℝ) * (1 / 2) ≤
      ∑ k ∈ Finset.range τ, ellipticalPotential (lam • 1) (features φ xs) k := by
    have : ∀ k ∈ Finset.range τ, (1 / 2 : ℝ) ≤ ellipticalPotential (lam • 1) (features φ xs) k :=
      fun k hk ↦ le_min (by norm_num) (hhalf k (Finset.mem_range.1 hk)).le
    simpa [mul_comm] using Finset.card_nsmul_le_sum _ _ _ this
  -- the right side of the lemma
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have htr : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).trace = lam * d := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hdet : (lam • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ ((Fintype.card (Fin d) : ℝ)⁻¹) =
      lam := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul hlam.le, mul_inv_cancel₀ hdR.ne', Real.rpow_one]
  rw [htr, hdet, Fintype.card_fin] at h2
  set x : ℝ := τ / d with hx_def
  set B : ℝ := L ^ 2 / lam with hB_def
  have hratio : (lam * d + τ * L ^ 2) / (d * lam) = 1 + x * B := by
    rw [hx_def, hB_def]; field_simp
  rw [hratio] at h2
  have hmain : x ≤ 4 * Real.log (1 + x * B) := by
    have : (τ : ℝ) ≤ 4 * d * Real.log (1 + x * B) := by linarith
    rw [hx_def, div_le_iff₀ hdR]
    linarith
  have hx0 : 0 ≤ x := by positivity
  have hB : 0 ≤ B := by positivity
  have hx := le_of_le_four_mul_log hx0 hB hmain
  -- `B ≤ L² (4S² + 1) / ε²`, as `ε ≤ ε'`
  have hBε : B ≤ L ^ 2 * (4 * S ^ 2 + 1) / ε ^ 2 := by
    rw [hB_def, hlam_def, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hε.le hεε' 2)
  have hlogle : Real.log (1 + B) ≤ Real.log (1 + L ^ 2 * (4 * S ^ 2 + 1) / ε ^ 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have : x ≤ 8 * Real.log (1 + L ^ 2 * (4 * S ^ 2 + 1) / ε ^ 2) + 8 * Real.log 8 := by
    linarith
  rw [hx_def, div_le_iff₀ hdR] at this
  linarith

end Linear

-- The names `hφ` and `hF` of the hypotheses in the statement belong to the wanted statement and are
-- kept, but no later part of the statement refers to them, which the unused-variables linter
-- reports. The linter is off for this reason.
set_option linter.unusedVariables false in
/-- **Logarithmic Eluder dimension bound for bounded linear classes.** For functions represented by
inner products in `d` dimensions, with Euclidean feature norms at most `L` and parameter norms at
most `S`, the Eluder dimension is finite at every positive tolerance `ε` and is
$O(d\log(1/\varepsilon))$ as `ε` tends to zero from above. The implied constant may depend on `L`
and `S`, but is uniform in the action type, dimension, feature map and function class. The eventual
neighborhood may depend on these data. Finiteness is stated separately so that `ENat.toNat` cannot
hide infinite dimension.

Source: D. Russo and B. Van Roy, *Learning to Optimize via Posterior Sampling*, Mathematics of
Operations Research 39 (2014), arXiv:1301.2609, for dependence, Eluder dimension and the bounded
linear-model example.

Source: C. Jin, Q. Liu and S. Miryoosefi, *Bellman Eluder Dimension: New Rich Classes of RL
Problems, and Sample-Efficient Algorithms*, NeurIPS (2021), arXiv:2102.00815, §2.2, for
independence and Eluder dimension. -/
public theorem eluderDimension_linear (L S : ℝ) (hL : 0 ≤ L) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Type u) (d : ℕ) (φ : A → EuclideanSpace ℝ (Fin d)) (F : Set (A → ℝ))
        (hφ : ∀ a, ‖φ a‖ ≤ L)
        (hF : ∀ f ∈ F, ∃ ρ : EuclideanSpace ℝ (Fin d),
          ‖ρ‖ ≤ S ∧ ∀ a, f a = inner ℝ (φ a) ρ),
        (∀ ε : ℝ, 0 < ε → eluderDimension F ε < ⊤) ∧
        Asymptotics.IsBigOWith C (𝓝[>] (0 : ℝ))
          (fun ε : ℝ ↦ ((eluderDimension F ε).toNat : ℝ))
          (fun ε : ℝ ↦ (d : ℝ) * Real.log (1 / ε)) := by
  refine ⟨17, by norm_num, fun A d φ F hφ hF ↦ ?_⟩
  set c : ℝ := L ^ 2 * (4 * S ^ 2 + 1) with hc_def
  have hc : 0 ≤ c := by positivity
  -- the bound at a tolerance `ε > 0`, its floor, and the dimension below it
  let R : ℝ → ℝ := fun ε ↦ d * (8 * Real.log (1 + c / ε ^ 2) + 8 * Real.log 8)
  have hR0 : ∀ ε, 0 ≤ R ε := fun ε ↦ by
    have hcε : 0 ≤ c / ε ^ 2 := div_nonneg hc (sq_nonneg ε)
    have : 0 ≤ Real.log (1 + c / ε ^ 2) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    positivity
  have hdim : ∀ ε, 0 < ε → eluderDimension F ε ≤ (⌊R ε⌋₊ : ℕ∞) := fun ε hε ↦ by
    refine sSup_le fun n ⟨xs, hxs, hn⟩ ↦ ?_
    rw [hn, Nat.cast_le]
    exact Nat.le_floor (length_le_of_admissible hL hS hφ hF hε hxs)
  have htoNat : ∀ ε, 0 < ε → ((eluderDimension F ε).toNat : ℝ) ≤ R ε := fun ε hε ↦ by
    have h := ENat.toNat_le_toNat (hdim ε hε) (ENat.natCast_ne_top _)
    rw [ENat.toNat_natCast] at h
    exact (Nat.cast_le.2 h).trans (Nat.floor_le (hR0 ε))
  refine ⟨fun ε hε ↦ (hdim ε hε).trans_lt (ENat.natCast_lt_top _), ?_⟩
  -- below `ε₀ = min 1 (exp (-K))`, `R ε ≤ 17 d log(1/ε)`
  set K : ℝ := 8 * Real.log (1 + c) + 8 * Real.log 8 with hK_def
  have hK : 0 ≤ K := by
    have : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    positivity
  have hε₀ : 0 < min 1 (Real.exp (-K)) := lt_min one_pos (Real.exp_pos _)
  rw [Asymptotics.isBigOWith_iff]
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  have hεle1 : ε ≤ 1 := (hε1.trans_le (min_le_left _ _)).le
  have hεK : ε < Real.exp (-K) := hε1.trans_le (min_le_right _ _)
  have hlogε : K < Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    have := Real.log_lt_log hε0 hεK
    rw [Real.log_exp] at this
    linarith
  have hlog_nonneg : 0 ≤ Real.log (1 / ε) := hK.trans hlogε.le
  -- `log(1 + c/ε²) ≤ log(1 + c) + 2 log(1/ε)`
  have hlogc : Real.log (1 + c / ε ^ 2) ≤ Real.log (1 + c) + 2 * Real.log (1 / ε) := by
    have hε2 : 0 < ε ^ 2 := by positivity
    have e : 1 + c / ε ^ 2 = (ε ^ 2 + c) * (1 / ε) ^ 2 := by field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hεle1
    have := Real.log_le_log (by positivity) (show ε ^ 2 + c ≤ 1 + c by linarith)
    push_cast
    linarith
  have hRle : R ε ≤ 17 * (d * Real.log (1 / ε)) := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : 8 * Real.log (1 + c / ε ^ 2) + 8 * Real.log 8 ≤ 17 * Real.log (1 / ε) := by
      linarith
    calc R ε = d * (8 * Real.log (1 + c / ε ^ 2) + 8 * Real.log 8) := rfl
      _ ≤ d * (17 * Real.log (1 / ε)) := mul_le_mul_of_nonneg_left this hd0
      _ = 17 * (d * Real.log (1 / ε)) := by ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg d) hlog_nonneg)]
  exact (htoNat ε hε0).trans hRle

end Cslib.MachineLearning.EluderDimension
