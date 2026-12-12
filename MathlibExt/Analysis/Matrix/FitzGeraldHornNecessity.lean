/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-two obstructions below the FitzGerald–Horn critical exponent

Interpolate a row vector dual to one Vandermonde column. Its lower moments vanish, so the
first surviving derivative of the powered matrix's quadratic form has negative sign.
-/

public section

namespace Matrix

namespace EntrywisePower

open Finset Filter Set
open scoped Topology

private abbrev nodes {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) + 1

private abbrev family (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j ↦ 1 + t * (nodes i * nodes j)

private lemma family_properties {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    (family n t).PosSemidef ∧ (family n t).rank = 2 ∧ ∀ i j, 0 < family n t i j := by
  let v := @nodes n
  let u : Fin n → ℝ := fun _ ↦ 1
  have outer (z : Fin n → ℝ) : (vecMulVec z z).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star z
  have form : family n t = vecMulVec u u + t • vecMulVec v v := by
    ext i j; simp [u, v, family, vecMulVec_apply]
  refine ⟨form ▸ (outer u).add ((outer v).smul ht.le), le_antisymm ?_ ?_, ?_⟩
  · let F : Matrix (Fin n) (Fin 2) ℝ := of fun i ↦ ![1, v i]
    let G : Matrix (Fin 2) (Fin n) ℝ := of fun i j ↦ ![1, t * v j] i
    have fac : F * G = family n t := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [F, G, family, v]; ring
    rw [← fac]; exact (rank_mul_le_left F G).trans (by simpa using F.rank_le_card_width)
  · let e : Fin 2 → Fin n := Fin.castLE hn
    let S := (family n t).submatrix e e
    have det : S.det = t := by
      rw [det_fin_two]; norm_num [S, e, family, nodes]; ring
    have unit : IsUnit S := S.isUnit_iff_isUnit_det.mpr (det ▸ isUnit_iff_ne_zero.mpr ht.ne')
    have rk : S.rank = 2 := by simpa using S.rank_of_isUnit unit
    rw [← rk]; exact rank_submatrix_le _ _ _
  · intro i j; change 0 < 1 + t * (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1)); positivity

private lemma moments {n : ℕ} (d : Fin n) : ∃ x : Fin n → ℝ,
    ∀ k : Fin n, (∑ i, x i * nodes i ^ k.val) = if k = d then 1 else 0 := by
  have inj : Function.Injective (@nodes n) := by
    intro i j eq; apply Fin.ext; exact_mod_cast add_right_cancel eq
  have unit := (vandermonde (@nodes n)).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr inj))
  obtain ⟨x, hx⟩ := vecMul_surjective_iff_isUnit.mpr unit (fun k ↦ if k = d then 1 else 0)
  exact ⟨x, fun k ↦ congrFun hx k⟩

private abbrev fall (r : ℝ) (k : ℕ) := ∏ j ∈ range k, (r - (j : ℝ))

private noncomputable def jet {n : ℕ} (x : Fin n → ℝ) (r : ℝ) (k : ℕ) (t : ℝ) :=
  ∑ i, ∑ j, x i * x j * fall r k * (nodes i * nodes j) ^ k *
    (1 + t * (nodes i * nodes j)) ^ (r - (k : ℝ))

private lemma jet_zero {n : ℕ} (x : Fin n → ℝ) (r : ℝ) (k : ℕ) :
    jet x r k 0 = fall r k * (∑ i, x i * nodes i ^ k) ^ 2 := by
  simp only [jet, zero_mul, add_zero, Real.one_rpow, mul_one, mul_pow, pow_two, sum_mul,
    mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

private lemma jet_deriv {n : ℕ} (x : Fin n → ℝ) (r : ℝ) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (jet x r k) (jet x r (k + 1) t) t := by
  apply HasDerivAt.fun_sum; intro i _; apply HasDerivAt.fun_sum; intro j _
  let b := nodes i * nodes j
  have bp : 0 < b := by dsimp [b, nodes]; positivity
  have affine : HasDerivAt (fun z : ℝ ↦ 1 + z * b) b t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const b).const_add 1
  have e := (affine.rpow_const (p := r - k) (Or.inl (show 1 + t * b ≠ 0 by positivity))).const_mul
    (x i * x j * fall r k * b ^ k)
  convert e using 1
  change x i * x j * fall r (k + 1) * b ^ (k + 1) * (1 + t * b) ^ (r - (↑(k + 1 : ℕ) : ℝ)) = _
  rw [show fall r (k + 1) = fall r k * (r - k) from prod_range_succ .., pow_succ]
  push_cast; rw [show r - ((k : ℝ) + 1) = r - k - 1 by ring]; ring

-- Starting with a negative derivative and zero lower coefficients at the origin, propagate
-- strict negativity back to the quadratic form itself using the ordinary mean value theorem.
private lemma negative_near {f : ℕ → ℝ → ℝ} {d : ℕ}
    (der : ∀ k t, 0 ≤ t → HasDerivAt (f k) (f (k + 1) t) t)
    (van : ∀ k < d, f k 0 = 0) (neg : f d 0 < 0) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → f 0 t < 0 := by
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), f d t < 0 := (der d 0 le_rfl).continuousAt.eventually_lt
    continuousAt_const neg
  obtain ⟨l, δ, h, sub⟩ := ev.exists_Ioo_subset
  have down (k : ℕ) (hk : k ≤ d) : ∀ t : ℝ, 0 < t → t < δ → f k t < 0 := by
    induction hk using Nat.decreasingInduction with
    | self => exact fun t h₀ h₁ ↦ sub ⟨h.1.trans h₀, h₁⟩
    | of_succ k hk ih =>
      intro t ht hδ
      obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (f k) (f (k + 1)) ht
        (fun y hy ↦ (der k y hy.1).continuousAt.continuousWithinAt)
        (fun y hy ↦ der k y hy.1.le)
      have hc' := ih c hc.1 (hc.2.trans hδ)
      rw [e, van k hk, sub_zero, sub_zero] at hc'
      exact (div_neg_iff.mp hc').elim (fun w ↦ False.elim (ht.not_gt w.2)) (fun w ↦ w.1)
  exact ⟨δ, h.2, down 0 (Nat.zero_le _)⟩

end EntrywisePower

open EntrywisePower Finset in
/-- **FitzGerald–Horn rank-two counterexamples below the critical exponent.** For nonintegral
$0<r<n-2$, all sufficiently small $t>0$ give a strictly entrywise positive, rank-two positive
semidefinite matrix $A_{ij}=1+tij$ ($1\le i,j\le n$) whose entrywise $r$th power is not
positive semidefinite.

Source: stated in T. Jain, *Hadamard powers of rank two, doubly nonnegative matrices*, Adv.
Oper. Theory 5 (2020), 839–849, [DOI](https://doi.org/10.1007/s43036-020-00066-6), read in
[arXiv:2004.03909v1](https://arxiv.org/pdf/2004.03909v1), §1 p. 2, attributing this family
to C. FitzGerald and R. Horn (not read). Its exact rank is verified here. -/
theorem rank_two_counterexamples_entrywise_rpow {n : ℕ} (r : ℝ) (hr : 0 < r)
    (cut : r < (n : ℝ) - 2) (nonint : ∀ k : ℕ, r ≠ k) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      let A : Matrix (Fin n) (Fin n) ℝ := of fun i j ↦
        1 + t * (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))
      A.PosSemidef ∧ A.rank = 2 ∧ (∀ i j, 0 < A i j) ∧ ¬ (A.map (fun a ↦ a ^ r)).PosSemidef := by
  let m := ⌊r⌋₊
  have ml : (m : ℝ) < r := lt_of_le_of_ne (Nat.floor_le hr.le) (nonint m).symm
  have mr : r < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have bound : m + 2 < n := by exact_mod_cast (show (m : ℝ) + 2 < n by linarith)
  let d : Fin n := ⟨m + 2, bound⟩
  obtain ⟨x, mom⟩ := moments d
  have vanish (k : ℕ) (hk : k < m + 2) : jet x r k 0 = 0 := by
    rw [jet_zero, mom ⟨k, by omega⟩]; simp [show (⟨k, by omega⟩ : Fin n) ≠ d by
      intro e; have := congrArg Fin.val e; change k = m + 2 at this; omega]
  have neg : jet x r (m + 2) 0 < 0 := by
    rw [jet_zero, mom d, ite_eq_left rfl]; simp only [one_pow, mul_one]
    rw [show fall r (m + 2) = fall r (m + 1) * (r - (m + 1 : ℕ)) from prod_range_succ ..]
    apply mul_neg_of_pos_of_neg
    · apply prod_pos; intro j hj
      have h : (j : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
      linarith
    · push_cast; linarith
  obtain ⟨δ, hp, bad⟩ := negative_near (jet_deriv x r) vanish neg
  refine ⟨δ, hp, fun t ht hδ ↦ ?_⟩
  obtain ⟨ps, rank, pos⟩ := family_properties (n := n) (by omega) ht
  refine ⟨ps, rank, pos, fun h ↦ ?_⟩
  have q := h.dotProduct_mulVec_nonneg x
  have e : jet x r 0 t = star x ⬝ᵥ ((family n t).map (fun a ↦ a ^ r) *ᵥ x) := by
    simp only [jet, fall, prod_range_zero, pow_zero, mul_one, Nat.cast_zero, sub_zero,
      star_trivial, dotProduct, mulVec, mul_sum, family, map_apply, of_apply]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  exact (bad t ht hδ).not_ge (e ▸ q)

end Matrix
