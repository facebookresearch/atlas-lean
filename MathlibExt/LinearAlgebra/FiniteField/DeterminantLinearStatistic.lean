/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# A prescribed determinant and a deficient-rank trace functional

Use cancellation of additive characters on spaces of maps, then the Gaussian binomial product,
to count each fiber. A determinant shift that fixes the trace functional transfers the calculation
from the general linear group to every nonzero determinant.
-/

namespace Matrix.DetTraceFiber

open Module LinearMap MathlibExt

private def wt (q : ℂ) (k : ℕ) := (-1 : ℂ) ^ k * q ^ k.choose 2

private theorem wt_succ (q : ℂ) (k : ℕ) : wt q (k + 1) = -(q ^ k) * wt q k := by
  rw [wt, wt, pow_succ (-1 : ℂ), Nat.choose_succ_succ' k 1, Nat.choose_one_right, pow_add]; ring

private theorem q_product (q x : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), gaussBinom q n k * wt q k * x ^ k) =
      ∏ i ∈ Finset.range n, (1 - q ^ i * x) := by
  induction n generalizing x with
  | zero => simp [wt]
  | succ n ih =>
    let f (k : ℕ) := gaussBinom q n k * wt q k * (q * x) ^ k
    have step (k : ℕ) : gaussBinom q (n + 1) (k + 1) * wt q (k + 1) * x ^ (k + 1) =
        -x * f k + f (k + 1) := by
      rw [gaussBinom_succ_succ]; simp only [f, wt_succ, pow_succ, mul_pow]; ring
    have he : (∑ k ∈ Finset.range (n + 1), f (k + 1)) + f 0 = ∑ k ∈ Finset.range (n + 1), f k := by
      rw [← Finset.sum_range_succ', Finset.sum_range_succ]
      simp [f, gaussBinom_eq_zero_of_lt q n (n + 1) (Nat.lt_succ_self n)]
    rw [Finset.sum_range_succ', Finset.prod_range_succ']
    simp_rw [step, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h₀ : gaussBinom q (n + 1) 0 * wt q 0 * x ^ 0 = f 0 := by simp [f, wt]
    rw [h₀, add_assoc, he, show (∑ k ∈ Finset.range (n + 1), f k) = _ from ih (q * x)]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]; ring

private theorem cast_gauss (q n k : ℕ) :
    ((gaussBinom q n k : ℕ) : ℂ) = gaussBinom (q : ℂ) n k := by
  induction n generalizing k <;> cases k <;> simp_all [gaussBinom_succ_succ]

open scoped Classical in
private theorem sum_below (K V : Type*) [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype (Submodule K V)] (W : Submodule K V) (w : ℕ → ℂ) :
    (∑ S : Submodule K V, if S ≤ W then w (finrank K S) else 0) =
      ∑ k ∈ Finset.range (finrank K W + 1), gaussBinom (Nat.card K : ℂ) (finrank K W) k * w k := by
  classical
  let _ := Fintype.ofFinite (Set.Iic W)
  let _ := Fintype.ofEquiv _ W.mapIic.toEquiv.symm
  let d (T : Submodule K W) := finrank K T
  have hdim (T : Submodule K W) : d T = finrank K (W.mapIic T).1 :=
    (Submodule.equivMapOfInjective W.subtype W.subtype_injective T).finrank_eq
  have hmem (T : Submodule K W) : d T ∈ Finset.range (finrank K W + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le T.finrank_le)
  calc
    _ = ∑ S : Set.Iic W, w (finrank K S.1) := by
      rw [← Finset.sum_filter]; exact Finset.sum_subtype _ (by simp) _
    _ = ∑ T : Submodule K W, w (d T) := by
      simp_rw [hdim]; exact (W.mapIic.toEquiv.sum_comp _).symm
    _ = ∑ k ∈ Finset.range (finrank K W + 1),
          ∑ _T ∈ Finset.univ.filter (fun T => d T = k), w k :=
      (Finset.sum_fiberwise_of_maps_to' (fun T _ => hmem T) w).symm
    _ = _ := by
      apply Finset.sum_congr rfl; intro k _
      have hc := Submodule.card_submodule_finrank_eq_gaussBinom K W k
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
      rw [Finset.sum_const, nsmul_eq_mul, hc, cast_gauss]

open scoped Classical in
private theorem indicator (K V : Type*) [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype (Submodule K V)] (S : Submodule K V) :
    (∑ W : Submodule K V, if S ≤ W then wt (Nat.card K) (finrank K V - finrank K W) else 0) =
      if S = ⊤ then 1 else 0 := by
  classical
  let _ : Finite (Dual K V) := Module.finite_of_finite K
  let _ := Fintype.ofFinite (Submodule K (Dual K V))
  let e : Submodule K V ≃ Submodule K (Dual K V) :=
    (Subspace.orderIsoFiniteDimensional (K := K) (V := V)).toEquiv.trans OrderDual.toDual.symm
  let f (T : Submodule K (Dual K V)) := if T ≤ S.dualAnnihilator then wt (Nat.card K) (finrank K T)
    else 0
  have he (W : Submodule K V) : f (e W) = if S ≤ W then
      wt (Nat.card K) (finrank K V - finrank K W) else 0 := by
    change (if W.dualAnnihilator ≤ S.dualAnnihilator then _ else _) = _
    rw [Subspace.dualAnnihilator_le_dualAnnihilator_iff]
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    change (if S ≤ W then wt _ (finrank K W.dualAnnihilator) else _) = _
    rw [show finrank K W.dualAnnihilator = finrank K V - finrank K W by omega]
  simp_rw [← he]; rw [e.sum_comp f]
  change (∑ T : Submodule K (Dual K V), if T ≤ S.dualAnnihilator then _ else _) = _
  rw [sum_below K _ _ (wt (Nat.card K))]
  have hp := q_product (Nat.card K) 1 (finrank K S.dualAnnihilator)
  simp only [one_pow, mul_one] at hp; rw [hp]
  by_cases hs : S = ⊤
  · have h0 := Submodule.dualAnnihilator_eq_bot_iff.mpr hs
    rw [h0, finrank_bot]; simp [hs]
  · have hd : finrank K S.dualAnnihilator ≠ 0 := fun h =>
      hs (Submodule.dualAnnihilator_eq_bot_iff.mp (Submodule.finrank_eq_zero.mp h))
    rw [ite_eq_right hs]; apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hd))
    simp

private theorem choose_shift (k m : ℕ) :
    (k + m).choose 2 + (k + 1).choose 2 = m.choose 2 + (k + m) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega, Nat.choose_succ_succ' (k + m) 1,
      Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right, Nat.choose_one_right]
    nlinarith

private theorem signed_factor (q : ℂ) {n k : ℕ} (hk : k ≤ n) :
    wt q (n - k) * q ^ (n*k) = (-1 : ℂ)^n * q ^ n.choose 2 * (wt q k * q ^ k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]; unfold wt
  have hs : (-1 : ℂ) ^ (k + m) * (-1 : ℂ)^k = (-1 : ℂ)^m := by
    rw [pow_add]; calc
      _ = ((-1 : ℂ)^2)^k * (-1 : ℂ)^m := by rw [pow_right_comm, pow_two]; ring
      _ = _ := by simp
  have hp : (k + m).choose 2 + k.choose 2 + k = m.choose 2 + (k + m) * k := by
    have ht := choose_shift k m
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right] at ht
    change (k + m).choose 2 + (k + k.choose 2) = _ at ht
    omega
  calc
    _ = (-1 : ℂ)^m * q ^ (m.choose 2 + (k+m)*k) := by rw [pow_add]; ring
    _ = _ := by rw [← hp, pow_add, pow_add, ← hs]; ring

private theorem closed_product (q : ℂ) {n m : ℕ} (hm : m ≤ n) :
    (-1 : ℂ)^n * q ^ n.choose 2 * (∏ i ∈ Finset.range m, (1 - q ^ i * q)) =
      (-1 : ℂ)^(n-m) * q ^ n.choose 2 * ∏ i ∈ Finset.range m, (q^(i+1)-1) := by
  have h (i : ℕ) : 1 - q ^ i * q = (-1) * (q^(i+1)-1) := by rw [pow_succ]; ring
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, pow_add]
  have hh : (-1 : ℂ)^m * (-1 : ℂ)^m = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : ℂ)^j * q ^ (m + j).choose 2 * (∏ i ∈ Finset.range m, (q^(i+1)-1)) * hh


section Endomorphisms

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

private noncomputable abbrev stat (F A : Module.End K V) := LinearMap.trace K V (F.comp A)

open scoped Classical in
private theorem bounded_sum [Fintype (Module.End K V)] (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (F : Module.End K V) (W : Submodule K V) :
    (∑ A : Module.End K V, if A.range ≤ W then ψ (stat F A) else 0) =
      if W ≤ F.ker then (Nat.card K : ℂ) ^ (finrank K V * finrank K W) else 0 := by
  classical
  let X := V →ₗ[K] W
  let _ : Finite X := Module.finite_of_finite K
  let _ := Fintype.ofFinite X
  let e : {A : Module.End K V // A.range ≤ W} ≃ X := {
    toFun := fun A => A.val.codRestrict W (fun x => A.prop (mem_range_self _ x))
    invFun := fun A => ⟨W.subtype.comp A, fun _ ⟨x,hx⟩ => hx ▸ (A x).prop⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let ℓ : X →ₗ[K] K := (LinearMap.trace K V).comp (LinearMap.compRight K (F.comp W.subtype))
  have hs : (∑ A : Module.End K V, if A.range ≤ W then ψ (stat F A) else 0) =
      ∑ A : X, ψ (ℓ A) := by
    rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun A : Module.End K V => A.range ≤ W)
      (by simp)]
    exact e.symm.sum_comp (fun A => ψ (stat F A.val)) |>.symm
  rw [hs]; split_ifs with hW
  · have hzero : F.comp W.subtype = 0 := LinearMap.le_ker_iff_comp_subtype_eq_zero.mp hW
    have hz (A : X) : ℓ A = 0 := by
      change LinearMap.trace K V ((F.comp W.subtype).comp A) = 0; simp [hzero]
    simp only [hz, ψ.map_zero_eq_one, Finset.sum_const, Finset.card_univ, Nat.smul_one_eq_cast]
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K) (V := X),
      Module.finrank_linearMap, Nat.cast_pow]
  · obtain ⟨w,hw,hn⟩ := Set.not_subset.mp hW
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (show F w ≠ 0 from hn)
    let A : X := f.smulRight ⟨w,hw⟩
    have h₁ : ℓ A = 1 := by
      have he : (F.comp W.subtype).comp A = f.smulRight (F w) := by ext x; simp [A]
      change LinearMap.trace K V ((F.comp W.subtype).comp A) = _
      rw [he, LinearMap.trace_smulRight, hf]
    apply AddChar.sum_eq_zero_of_ne_one (ψ := ψ.compAddMonoidHom ℓ.toAddMonoidHom)
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp hψ
    apply AddChar.ne_one_iff.mpr
    exact ⟨a • A, by simpa [h₁] using ha⟩

open scoped Classical in
private theorem surj_sum [Fintype (Module.End K V)] (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (F : Module.End K V) :
    (∑ A : Module.End K V, if A.range = ⊤ then ψ (stat F A) else 0) =
      (-1 : ℂ) ^ finrank K F.range * (Nat.card K : ℂ) ^ (finrank K V).choose 2 *
        ∏ i ∈ Finset.range (finrank K F.ker), ((Nat.card K : ℂ) ^ (i+1) - 1) := by
  classical
  let _ : Finite V := Module.finite_of_finite K
  let _ := Fintype.ofFinite (Submodule K V)
  let n := finrank K V
  let q : ℂ := Nat.card K
  let m := finrank K F.ker
  let w (W : Submodule K V) := wt q (n - finrank K W)
  have hi (A : Module.End K V) : (if A.range = ⊤ then ψ (stat F A) else 0) =
      ∑ W : Submodule K V, w W * (if A.range ≤ W then ψ (stat F A) else 0) := by
    have hh := congrArg (· * ψ (stat F A)) (indicator K V A.range)
    simpa only [Finset.sum_mul, ite_mul, zero_mul, one_mul, mul_ite, mul_zero, w, q, n]
      using hh.symm
  simp_rw [hi]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, bounded_sum ψ hψ F, mul_ite, mul_zero]
  rw [sum_below K V F.ker (fun k => wt q (n-k) * q^(n*k))]
  have hm : m ≤ n := F.ker.finrank_le
  have hp := q_product q q m
  have hf := F.finrank_range_add_finrank_ker
  change finrank K F.range + m = n at hf
  calc
    _ = (-1 : ℂ)^n * q^n.choose 2 * (∑ k ∈ Finset.range (m+1),
          gaussBinom q m k * wt q k * q^k) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk
      rw [signed_factor q (show k ≤ n by have := Finset.mem_range.mp hk; omega)]; ring
    _ = _ := by rw [hp, closed_product q hm, show n - m = finrank K F.range by omega]

end Endomorphisms

section Matrices

variable {K : Type*} [Field K] [Fintype K] {n : ℕ}
private abbrev M (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
private abbrev Fiber (n : ℕ) (δ : K) := {A : M K n // A.det = δ}
private abbrev valTrace (U A : M K n) := (Uᵀ * A).trace

open scoped Classical in
private theorem gl_sum (U : M K n) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    (∑ A : M K n, if A.det ≠ 0 then ψ (valTrace U A) else 0) =
      (-1 : ℂ) ^ U.rank * (Nat.card K : ℂ) ^ n.choose 2 *
        ∏ i ∈ Finset.range (n - U.rank), ((Nat.card K : ℂ)^(i+1)-1) := by
  classical
  let V := Fin n → K
  let _ : Finite (Module.End K V) := Module.finite_of_finite K
  let _ := Fintype.ofFinite (Module.End K V)
  let E : M K n ≃ Module.End K V := Matrix.toLin'.toEquiv
  have h (A : M K n) : (E A).range = ⊤ ↔ A.det ≠ 0 := by
    rw [range_eq_top]; change Function.Surjective (fun v => A *ᵥ v) ↔ _
    rw [mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have ht (A : M K n) : stat (E Uᵀ) (E A) = valTrace U A := by
    change LinearMap.trace K V (Uᵀ.toLin'.comp A.toLin') = _
    rw [← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
  have hr : finrank K (E Uᵀ).range = U.rank := U.rank_transpose
  have hk := (E Uᵀ).finrank_range_add_finrank_ker
  have hn : finrank K V = n := by simp [V]
  rw [hn, hr] at hk
  have hs := surj_sum ψ hψ (E Uᵀ)
  rw [← E.sum_comp (fun A => if A.range = ⊤ then ψ (stat (E Uᵀ) A) else 0),
    hr, hn, show finrank K (E Uᵀ).ker = n - U.rank by omega] at hs
  simpa only [h, ht] using hs

omit [Fintype K] in
/-- A vector in the transpose kernel permits a rank-one determinant shift. -/
private theorem stabilizing_shift (U : M K n) (hu : U.rank < n) (δ : Kˣ) :
    ∃ D : M K n, D.det = δ ∧ Uᵀ * D = Uᵀ := by
  classical
  let F := Uᵀ.toLin'
  have hk := F.finrank_range_add_finrank_ker
  change Uᵀ.rank + _ = _ at hk
  rw [rank_transpose, finrank_fintype_fun_eq_card, Fintype.card_fin] at hk
  obtain ⟨u,huF,hun⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show F.ker ≠ ⊥ by
    intro h; rw [h, finrank_bot] at hk; omega)
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by by_contra! h; exact hun (funext h)
  let v : Fin n → K := Pi.single j (((δ : K) - 1) / u j)
  let D : M K n := 1 + replicateCol Unit u * replicateRow Unit v
  have hd : D.det = δ := by
    dsimp only [D]
    rw [det_one_add_replicateCol_mul_replicateRow, show v ⬝ᵥ u =
      ((δ : K) - 1) / u j * u j by simp [v], div_mul_cancel₀ _ hj]; ring
  refine ⟨D,hd,?_⟩
  have hzero : Uᵀ *ᵥ u = 0 := huF
  dsimp only [D]
  rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← replicateCol_mulVec, hzero]
  simp

private noncomputable def shiftEquiv (U : M K n) (hu : U.rank < n) (δ : Kˣ) :
    Fiber n (1 : K) ≃ Fiber n (δ : K) := by
  classical
  let D := (stabilizing_shift U hu δ).choose
  have hd : D.det = δ := (stabilizing_shift U hu δ).choose_spec.1
  have hd' : IsUnit D.det := hd ▸ δ.isUnit
  exact {
    toFun := fun A => ⟨D * A.val, by rw [det_mul, hd, A.prop, mul_one]⟩
    invFun := fun A => ⟨D⁻¹ * A.val, by rw [det_mul, A.prop, ← hd, D.det_nonsing_inv_mul_det hd']⟩
    left_inv := fun A => Subtype.ext (D.nonsing_inv_mul_cancel_left A.val hd')
    right_inv := fun A => Subtype.ext (D.mul_nonsing_inv_cancel_left A.val hd') }

omit [Fintype K] in
private theorem trace_shift (U : M K n) (hu : U.rank < n) (δ : Kˣ) (A : Fiber n (1 : K)) :
    valTrace U ((shiftEquiv U hu δ) A).val = valTrace U A.val := by
  change (Uᵀ * ((stabilizing_shift U hu δ).choose * A.val)).trace = _
  rw [← Matrix.mul_assoc, (stabilizing_shift U hu δ).choose_spec.2]


open scoped Classical in
private noncomputable abbrev detSum (U : M K n) (δ : K) (ψ : AddChar K ℂ) :=
  ∑ A : Fiber n δ, ψ (valTrace U A.val)

private noncomputable def unitSplit : {A : M K n // A.det ≠ 0} ≃ Σ δ : Kˣ, Fiber n (δ : K) where
  toFun A := ⟨Units.mk0 _ A.prop, A.val, rfl⟩
  invFun A := ⟨A.2.val, fun hz => A.1.ne_zero (A.2.prop.symm.trans hz)⟩
  left_inv _ := rfl
  right_inv := fun ⟨δ, ⟨A,hA⟩⟩ => by
    apply Sigma.ext (Units.ext hA)
    exact (Subtype.heq_iff_coe_eq (by simp [hA])).mpr rfl

private abbrev correction (q : ℤ) (n u : ℕ) :=
  (-1 : ℤ) ^ u * q ^ n.choose 2 * ∏ i ∈ Finset.range (n - u - 1), (q ^ (i + 2) - 1)

private theorem det_sum (U : M K n) (hu : U.rank < n) (δ : Kˣ) (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) :
    detSum U δ ψ = (correction (Nat.card K) n U.rank : ℂ) := by
  classical
  have shift (a : Kˣ) : detSum U a ψ = detSum U 1 ψ := by
    change (∑ A : Fiber n (a : K), _) = _
    rw [← (shiftEquiv U hu a).sum_comp (fun A => ψ (valTrace U A.val))]
    simp only [trace_shift]
  have hg := gl_sum U ψ hψ
  have hrestrict : (∑ A : M K n, if A.det ≠ 0 then ψ (valTrace U A) else 0) =
      ∑ A : {A : M K n // A.det ≠ 0}, ψ (valTrace U A.val) := by
    rw [← Finset.sum_filter]; exact Finset.sum_subtype _ (by simp) _
  rw [hrestrict] at hg
  have hs : (∑ A : {A : M K n // A.det ≠ 0}, ψ (valTrace U A.val)) =
      ∑ a : Kˣ, detSum U a ψ := by
    calc
      _ = ∑ x : Σ a : Kˣ, Fiber n (a : K), ψ (valTrace U x.2.val) :=
        unitSplit.sum_comp (fun x => ψ (valTrace U x.2.val))
      _ = _ := Fintype.sum_sigma _
  rw [hs] at hg
  simp_rw [shift] at hg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hg
  have hq : (Fintype.card Kˣ : ℂ) = (Nat.card K : ℂ) - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one, Nat.card_eq_fintype_card]
  rw [shift]
  apply mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card Kˣ : ℂ) ≠ 0)
  rw [hg, hq, show n - U.rank = (n - U.rank - 1) + 1 by omega, Finset.prod_range_succ']
  push_cast [correction]; simp only [pow_one]; ring

open scoped Classical in
private theorem orthogonality {K : Type*} [Field K] [Finite K] {X : Type*} [Fintype X]
    (f : X → K) (b : K) (C : ℤ)
    (h : ∀ ψ : AddChar K ℂ, ψ ≠ 1 → ∑ x, ψ (f x) = (C : ℂ)) :
    (Nat.card K : ℤ) * Nat.card {x // f x = b} = (Nat.card X : ℤ) +
      (if b = 0 then (Nat.card K : ℤ) - 1 else -1) * C := by
  classical
  let _ := Fintype.ofFinite K
  obtain ⟨ψ,h₁⟩ := (AddChar.exists_apply_ne_zero (a := (1 : K))).mpr one_ne_zero
  have prim := AddChar.IsPrimitive.of_ne_one (show ψ ≠ 1 from AddChar.ne_one_iff.mpr ⟨1,h₁⟩)
  let g (t : K) := ψ (t * (-b))
  have total := AddChar.sum_mulShift (-b) prim
  change ∑ t, g t = _ at total
  have g0 : g 0 = 1 := by simp [g]
  have nz : ∑ t ∈ Finset.univ.erase 0, g t = if b = 0 then (Nat.card K : ℂ) - 1 else -1 := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ 0), g0] at total
    rw [← Nat.card_eq_fintype_card (α := K)] at total
    by_cases hb : b = 0
    · simp only [hb, neg_zero, ite_true] at total ⊢; linear_combination total
    · simp only [neg_eq_zero, hb, ite_false, Nat.cast_zero] at total ⊢; linear_combination total
  have sumt (t : K) (ht : t ≠ 0) : ∑ x, ψ (t * f x) = C := h (ψ.mulShift t) (prim ht)
  have inner (x : X) : (∑ t : K, g t * ψ (t * f x)) =
      if f x = b then (Nat.card K : ℂ) else 0 := by
    simp_rw [g, ← ψ.map_add_eq_mul, ← mul_add]
    rw [AddChar.sum_mulShift _ prim]; simp [← Nat.card_eq_fintype_card, neg_add_eq_zero, eq_comm]
  have hc : (∑ x, if f x = b then (Nat.card K : ℂ) else 0) =
      (Nat.card K : ℂ) * Nat.card {x // f x = b} := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      Nat.card_eq_fintype_card (α := {x // f x = b}), Fintype.card_subtype]
  have hsum : (Nat.card K : ℂ) * Nat.card {x // f x = b} = (Nat.card X : ℂ) +
      (if b = 0 then (Nat.card K : ℂ) - 1 else -1) * C := by
    rw [← hc]; simp_rw [← inner]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.add_sum_erase Finset.univ (fun t => g t * ∑ x, ψ (t * f x)) (Finset.mem_univ 0)]
    simp only [g0, zero_mul, ψ.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, one_mul, Fintype.card_eq_nat_card]
    congr 1
    rw [← nz, Finset.sum_mul]; apply Finset.sum_congr rfl
    intro t ht; rw [sumt t (Finset.ne_of_mem_erase ht)]
  split_ifs at hsum ⊢ <;> exact_mod_cast hsum

end Matrices
end Matrix.DetTraceFiber

namespace Matrix

open DetTraceFiber

open scoped Classical in
/-- **Linear statistic at a prescribed nonzero determinant.** Let $K$ be a finite field of order
$q$, $U$ a square matrix of size $n$ and rank $u<n$, $b\in K$, and $\delta\in K^\times$.
For $C=(-1)^u q^{\binom n2}\prod_{i=2}^{n-u}(q^i-1)$, the number of matrices $A$ with
$\det A=\delta$ and $\operatorname{tr}(U^T A)=b$, multiplied by $q$, is $|SL_n(q)|+(q-1)C$
if $b=0$ and $|SL_n(q)|-C$ otherwise. An empty product is one.

Source: Y. Li and S. Hu, *Gauss sums over some matrix groups*, Journal of Number Theory 132
(2012), no. 12, 2967–2976, [DOI](https://doi.org/10.1016/j.jnt.2012.06.010), read in
[arXiv:1105.4513v1](https://arxiv.org/pdf/1105.4513v1#page=5), §2.2, (2.17)–(2.19), p. 5,
and Theorem 2.4, p. 6. Their deficient-rank branch evaluates the nontrivial additive character
sum on $SL_n(q)$ as $C$ for nonzero $U$ (see (1.3), p. 1). The individual fibers at an arbitrary
prescribed nonzero determinant are derived here, and the zero-matrix endpoint is proved here. -/
public theorem card_mul_natCard_det_tracePair {K : Type*} [Field K] [Finite K] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) K) (hu : U.rank < n) (δ : Kˣ) (b : K) :
    let q : ℤ := Nat.card K
    let u := U.rank
    q * Nat.card {A : Matrix (Fin n) (Fin n) K // A.det = δ ∧ (Uᵀ * A).trace = b} =
      (Nat.card (SpecialLinearGroup (Fin n) K) : ℤ) + (if b = 0 then q - 1 else -1) *
        ((-1 : ℤ)^u * q^n.choose 2 * ∏ i ∈ Finset.range (n-u-1), (q^(i+2)-1)) := by
  classical
  let _ := Fintype.ofFinite K
  let f (A : Fiber n (δ : K)) := valTrace U A.val
  have h := orthogonality f b (correction (Nat.card K) n U.rank) (fun ψ hψ => det_sum U hu δ ψ hψ)
  let e : {A : Fiber n (δ : K) // f A = b} ≃
      {A : Matrix (Fin n) (Fin n) K // A.det = δ ∧ (Uᵀ * A).trace = b} :=
    Equiv.subtypeSubtypeEquivSubtypeInter (fun A : M K n => A.det = δ) (fun A => valTrace U A = b)
  have hs : Nat.card (Fiber n (δ : K)) = Nat.card (SpecialLinearGroup (Fin n) K) :=
    Nat.card_congr (shiftEquiv U hu δ).symm
  rw [Nat.card_congr e, hs] at h; exact h

end Matrix
