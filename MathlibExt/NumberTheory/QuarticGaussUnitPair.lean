/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace QuarticUnits
open Polynomial IntermediateField IsCyclotomicExtension
variable {K : Type*} [Field K]


private lemma fixes {L : Type*} [Field L] [Algebra ℚ L] (s : Set L) (σ : L ≃ₐ[ℚ] L) :
    σ ∈ (adjoin ℚ s).fixingSubgroup ↔ ∀ x ∈ s, σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]; constructor
  · intro h x hx; exact h _ (subset_adjoin _ _ hx)
  · intro h x hx; induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact h _ hx
    | algebraMap x => exact σ.commutes x
    | add x y _ _ ex ey => rw [map_add, ex, ey]
    | inv x _ ex => rw [map_inv₀, ex]
    | mul x y _ _ ex ey => rw [map_mul, ex, ey]

namespace Key13
private instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
private abbrev F := ZMod 13
private def ix : F → ℕ := ![0, 0, 1, 0, 2, 1, 1, 3, 3, 0, 2, 3, 2]
private def value (w : K) (a : F) := if a = 0 then 0 else w ^ ix a
private def chi {w : K} (hw : IsPrimitiveRoot w 4) : MulChar F K where
  toFun := value w
  map_one' := by change w ^ 0 = 1; exact pow_zero _
  map_mul' := by
    intro a b
    by_cases ha : a = 0
    · simp [ha, value]
    by_cases hb : b = 0
    · simp [hb, value]
    simp only [value, ite_eq_right ha, ite_eq_right hb, ite_eq_right (mul_ne_zero ha hb), ← pow_add]
    have r := (by decide : ∀ u v : F, u ≠ 0 → v ≠ 0 →
      ix (u * v) % 4 = (ix u + ix v) % 4) a b ha hb
    rw [pow_eq_pow_mod _ hw.pow_eq_one, pow_eq_pow_mod (ix a + ix b) hw.pow_eq_one, r]
  map_nonunit' := by
    intro a ha
    rw [(by simpa only [isUnit_iff_ne_zero, not_not] using ha : a = 0)]
    simp [value]
private lemma order {w : K} (hw : IsPrimitiveRoot w 4) : orderOf (chi hw) = 4 := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one; apply MulChar.ext; intro a
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    change (if (a : F) = 0 then 0 else w ^ ix a) ^ 4 = 1
    rw [ite_eq_right a.ne_zero, pow_right_comm, hw.pow_eq_one, one_pow]
  · apply hw.dvd_of_pow_eq_one
    have h := DFunLike.congr_fun (pow_orderOf_eq_one (chi hw)) (2 : F)
    rw [MulChar.pow_apply' _ (chi hw).orderOf_pos.ne', MulChar.one_apply
        (isUnit_iff_ne_zero.mpr (by decide : (2 : F) ≠ 0))] at h
    change (w ^ 1) ^ _ = 1 at h; simpa only [pow_one] using h
private def classify (k : ℕ) (a : F) : Option (Fin 4) :=
  if a = 0 ∨ a = 1 then none else some ⟨(k * ix a + ix (1 - a)) % 4, Nat.mod_lt _ (by decide)⟩
private lemma values {w : K} (hw : IsPrimitiveRoot w 4) {k : ℕ} (hk : k ≠ 0) (a : F) :
    (chi hw ^ k) a * chi hw (1 - a) =
    ∑ i : Fin 4, if classify k a = some i then w ^ i.val else 0 := by
  rw [MulChar.pow_apply' _ hk]; change value w a ^ k * value w (1 - a) = _
  by_cases ha : a = 0
  · simp [ha, classify, value, hk]
  by_cases hb : a = 1
  · simp [hb, classify, value]
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  let j : Fin 4 := ⟨(k * ix a + ix (1 - a))%4, Nat.mod_lt _ (by decide)⟩
  have c : classify k a = some j := by simp [classify, ha, hb, j]
  simp only [value, ite_eq_right ha, ite_eq_right h1, c, Option.some.injEq, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ←pow_mul, ←pow_add]
  rw [pow_eq_pow_mod _ hw.pow_eq_one]; simp only [j, Nat.mul_comm (ix a) k]
private def cnt (k : ℕ) (i : Fin 4) := (Finset.univ.filter (fun a : F => classify k a =
    some i)).card
private lemma jac {w : K} (hw : IsPrimitiveRoot w 4) {k : ℕ} (hk : k ≠ 0) :
    jacobiSum (chi hw ^ k) (chi hw) = ∑ i : Fin 4, (cnt k i : K) * w ^ i.val := by
  simp only [jacobiSum, values hw hk]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_filter]; simp [cnt, nsmul_eq_mul]
private lemma idx (a : F) (ha : a ≠ 0) : (5 : F) ^ ix a = (a ^ ((13 - 1) / 4))⁻¹ :=
  (by decide +kernel : ∀ a : F, a ≠ 0 → (5 : F) ^ ix a = (a ^ ((13 - 1) / 4))⁻¹) a ha
private lemma radical [CharZero K] {w : K} (hw : IsPrimitiveRoot w 4) {ψ : AddChar F K} (hp
    : ψ.IsPrimitive) :
    gaussSum (chi hw) ψ ^ 4 = (3 + 2 * w) * (3 - 2 * w) ^ 3 ∧ (3 + 2 * w) * (3 - 2 * w) ^ 3
        = 65 - 156 * w := by
  let χ := chi hw
  have ne (j : ℕ) (h : ¬ 4 ∣ j) : χ ^ j ≠ 1 := by
    intro eq; exact h ((order hw) ▸ orderOf_dvd_of_pow_eq_one eq)
  have ne1 : χ ≠ 1 := by simpa using ne 1 (by decide)
  have last := gaussSum_mul_gaussSum_pow_orderOf_sub_one ne1 hp
  change gaussSum χ ψ * gaussSum (χ ^ (orderOf (chi hw) - 1)) ψ = _ at last
  rw [order, ZMod.card] at last
  have sign : χ (-1) = -1 := by
    change w ^ 2 = _
    exact ((hw.pow_of_dvd (p := 2) (by decide) (by decide) : IsPrimitiveRoot (w ^ 2)
        2).eq_neg_one_of_two_right)
  rw [sign] at last
  have c1 := (by decide : ∀ i : Fin 4, cnt 1 i = ![4, 2, 1, 4] i)
  have j1 : jacobiSum (χ ^ 1) χ = 4 + 2 * w + 1 * w ^ 2 + 4 * w ^ 3 := by
    rw [jac hw (by decide)]
    simp only [c1, Fin.sum_univ_succ]; norm_num; ring
  have a1 := jacobiSum_mul_nontrivial (χ := χ ^ 1) (φ := χ)
    (by rw [←pow_succ]; exact ne _ (by decide)) ψ
  rw [←pow_succ, j1] at a1
  have c2 := (by decide : ∀ i : Fin 4, cnt 2 i = ![1, 4, 4, 2] i)
  have j2 : jacobiSum (χ ^ 2) χ = 1 + 4 * w + 4 * w ^ 2 + 2 * w ^ 3 := by
    rw [jac hw (by decide)]
    simp only [c2, Fin.sum_univ_succ]; norm_num; ring
  have a2 := jacobiSum_mul_nontrivial (χ := χ ^ 2) (φ := χ)
    (by rw [←pow_succ]; exact ne _ (by decide)) ψ
  rw [←pow_succ, j2] at a2
  have phi := hw.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at phi
  have f : w ^ 2 + 1 = 0 := by
    have h := ((hw.pow_of_dvd (p := 2) (by decide) (by decide) : IsPrimitiveRoot (w ^ 2)
        2).eq_neg_one_of_two_right)
    linear_combination h
  have g2 : (gaussSum χ ψ) ^ 2 = gaussSum (χ ^ 2) ψ * (4 + 2 * w + 1 * w ^ 2 + 4 * w ^ 3) := by
    calc
      (gaussSum χ ψ) ^ 2 = gaussSum χ ψ * gaussSum χ ψ := pow_two _
      _ = _ := by simpa only [pow_one] using a1.symm
  have g3 : (gaussSum χ ψ) ^ 3 = gaussSum (χ ^ 3) ψ * (4 + 2 * w + 1 * w ^ 2 + 4 * w ^ 3) *
      (1 + 4 * w + 4 * w ^ 2 + 2 * w ^ 3) := by
    rw [pow_succ, g2]; linear_combination -(1 * (4 + 2 * w + 1 * w ^ 2 + 4 * w ^ 3)) * a2
  have raw : (gaussSum χ ψ) ^ 4 = -13 * (4 + 2 * w + 1 * w ^ 2 + 4 * w ^ 3) * (1 + 4 * w +
      4 * w ^ 2 + 2 * w ^ 3) := by
    rw [pow_succ, g3]
    norm_num at last
    linear_combination (1 * (4 + 2 * w + 1 * w ^ 2 + 4 * w ^ 3) * (1 + 4 * w + 4 * w ^ 2 +
        2 * w ^ 3)) * last
  constructor
  · rw [raw]
    linear_combination ((-133) + (-126) * w ^ 1 + (-192) * w ^ 2 + (-234) * w ^ 3 + (-104)
        * w ^ 4) * f
  · linear_combination ((16) + (48) * w ^ 1 + (-16) * w ^ 2) * f


private noncomputable abbrev L := CyclotomicField 52 ℚ
private noncomputable instance algQ : Algebra ℚ L := CyclotomicField.algebra 52 ℚ
private instance cyc : IsCyclotomicExtension {52} ℚ L := CyclotomicField.isCyclotomicExtension _ _
private instance gal : IsGalois ℚ L := IsCyclotomicExtension.isGalois {52} ℚ L
private noncomputable abbrev t : L := zeta 52 ℚ L
private noncomputable abbrev w : L := t ^ 13
private noncomputable abbrev z : L := t ^ 4
private lemma wPrim : IsPrimitiveRoot w 4 := (zeta_spec 52 ℚ L).pow_of_dvd (by decide : 13
    ≠ 0) (by decide)
private lemma zPrim : IsPrimitiveRoot z 13 := (zeta_spec 52 ℚ L).pow_of_dvd (by decide : 4
    ≠ 0) (by decide)
private noncomputable abbrev ψ : AddChar F L := AddChar.zmodChar 13 zPrim.pow_eq_one
private noncomputable abbrev E := autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 52))
private noncomputable abbrev χ := chi wPrim
private noncomputable abbrev G := gaussSum χ ψ
private noncomputable abbrev B := adjoin ℚ ({w} : Set L)
private noncomputable abbrev H := adjoin B ({G} : Set L)
private lemma fixedW (σ : L ≃ₐ[ℚ] L) : σ w = w ↔ (E σ : ZMod 52).val % 4 = 1 := by
  let v := (E σ : ZMod 52).val
  have eq : σ w = w ^ v := by
    change σ (t ^ 13) = (t ^ 13) ^ v
    rw [map_pow, autEquivPow_spec L (cyclotomic.irreducible_rat (by decide : 0 < 52)),
        pow_right_comm]
  rw [eq, pow_eq_pow_mod v wPrim.pow_eq_one]; constructor
  · intro e
    exact wPrim.pow_inj (Nat.mod_lt _ (by decide)) (by decide) (e.trans (pow_one w).symm)
  · intro e; change v%4 = 1 at e; simp [e]
private lemma fixedG (σ : L ≃ₐ[ℚ] L) (h : σ w = w) :
    σ G = G ↔ ix ((E σ : ZMod 52).val : F) = 0 := by
  let u := E σ
  let v := (u : ZMod 52).val
  have nz : (v : F) ≠ 0 := (by decide +kernel : ∀ a : (ZMod 52)ˣ, ((((a : ZMod 52).val) : F)) ≠ 0) u
  let a : Fˣ := Units.mk0 (v : F) nz
  have cz : σ z = z ^ v := by
    change σ (t ^ 4) = (t ^ 4) ^ v
    rw [map_pow, autEquivPow_spec L (cyclotomic.irreducible_rat (by decide : 0 < 52)),
        pow_right_comm]
  have hc (x : F) : σ (χ x) = χ x := by
    change σ (if x = 0 then 0 else w ^ ix x) = (if x = 0 then 0 else w ^ ix x)
    split_ifs <;> simp only [map_zero, map_pow, h]
  have he (x : F) : σ (ψ x) = ψ.mulShift a x := by
    rw [AddChar.mulShift_apply, AddChar.zmodChar_apply, AddChar.zmodChar_apply, map_pow,
        cz, ←pow_mul]
    change z ^ (v * x.val) = z ^ (((v : F) * x).val)
    rw [pow_eq_pow_mod (v * x.val) zPrim.pow_eq_one, ZMod.val_mul, ZMod.val_natCast,
        Nat.mod_mul_mod]
  have action : σ G = gaussSum χ (ψ.mulShift a) := by
    change σ (∑ x : F, χ x * ψ x) = _; rw [map_sum]; simp only [map_mul, hc, he, gaussSum]
  have neχ : χ ≠ 1 := by
    intro eq; have e := order wPrim; change orderOf χ = 4 at e; rw [eq, orderOf_one] at e; omega
  have ng : G ≠ 0 := gaussSum_ne_zero_of_nontrivial (by rw [ZMod.card]; norm_num) neχ
    (AddChar.zmodChar_primitive_of_primitive_root _ zPrim)
  have law := gaussSum_mulShift χ ψ a; rw [←action] at law
  have cv : χ a = w ^ (ix (v : F)) := ite_eq_right nz
  rw [cv] at law
  have lb : ix (v : F) < 4 := (by decide : ∀ x, ix x < 4) _
  constructor
  · intro eq; rw [eq] at law
    have one : w ^ ix (v : F) = 1 := (mul_right_cancel₀ ng) (law.trans (one_mul G).symm)
    exact Nat.eq_zero_of_dvd_of_lt (wPrim.dvd_of_pow_eq_one _ one) lb
  · intro eq; change ix (v : F) = 0 at eq; simpa only [eq, pow_zero, one_mul] using law
private lemma fieldData : Module.finrank B H = 4 ∧
    ∀ σ : L ≃ₐ[ℚ] L, σ ∈ (H.restrictScalars ℚ).fixingSubgroup ↔
      (E σ : ZMod 52).val % 4 = 1 ∧ (∃ a : F, a ^ 4 = (((E σ : ZMod 52).val) : F)) := by
  let cond (u : (ZMod 52)ˣ) := (u : ZMod 52).val % 4 = 1
  let ker (u : (ZMod 52)ˣ) := (∃ a : F, a ^ 4 = (((u : ZMod 52).val) : F))
  have fB (σ : L ≃ₐ[ℚ] L) : σ ∈ B.fixingSubgroup ↔ cond (E σ) := by
    rw [fixes]; simpa only [Set.mem_singleton_iff, forall_eq] using (fixedW σ)
  have fH (σ : L ≃ₐ[ℚ] L) : σ ∈ (H.restrictScalars ℚ).fixingSubgroup ↔ cond (E σ) ∧ ker (E σ) := by
    rw [show H.restrictScalars ℚ = adjoin ℚ ({w}∪{G} : Set L) from adjoin_adjoin_left .., fixes]
    simp only [Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    have key : ∀ u : (ZMod 52)ˣ, ix ((u : ZMod 52).val : F) = 0 ↔ ker u := by decide +kernel
    exact ⟨fun ⟨hw, hg⟩ => ⟨(fixedW σ).mp hw, (key _).mp ((fixedG σ hw).mp hg)⟩,
      fun ⟨hw, hg⟩ => ⟨(fixedW σ).mpr hw, (fixedG σ ((fixedW σ).mpr hw)).mpr ((key _).mpr hg)⟩⟩
  have dB := Nat.card_congr (E.toEquiv.subtypeEquiv fB)
  have dH := Nat.card_congr (E.toEquiv.subtypeEquiv (q := fun u => cond u ∧ ker u) fH)
  have aB : Nat.card {u : (ZMod 52)ˣ // cond u} = 12 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have aH : Nat.card {u : (ZMod 52)ˣ // cond u ∧ ker u} = 3 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have bb : Module.finrank B L = 12 := (IsGalois.card_fixingSubgroup_eq_finrank
      B).symm.trans (dB.trans aB)
  have hh : Module.finrank H L = 3 := (IsGalois.card_fixingSubgroup_eq_finrank
      (H.restrictScalars ℚ)).symm.trans (dH.trans aH)
  refine ⟨?_, fH⟩; have d := Module.finrank_mul_finrank B H L; rw [bb, hh] at d; omega
end Key13

namespace Key17
private instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
private abbrev F := ZMod 17
private def ix : F → ℕ := ![0, 0, 2, 3, 0, 3, 1, 1, 2, 2, 1, 1, 3, 0, 3, 2, 0]
private def value (w : K) (a : F) := if a = 0 then 0 else w ^ ix a
private def chi {w : K} (hw : IsPrimitiveRoot w 4) : MulChar F K where
  toFun := value w
  map_one' := by change w ^ 0 = 1; exact pow_zero _
  map_mul' := by
    intro a b
    by_cases ha : a = 0
    · simp [ha, value]
    by_cases hb : b = 0
    · simp [hb, value]
    simp only [value, ite_eq_right ha, ite_eq_right hb, ite_eq_right (mul_ne_zero ha hb), ← pow_add]
    have r := (by decide : ∀ u v : F, u ≠ 0 → v ≠ 0 →
      ix (u * v) % 4 = (ix u + ix v) % 4) a b ha hb
    rw [pow_eq_pow_mod _ hw.pow_eq_one, pow_eq_pow_mod (ix a + ix b) hw.pow_eq_one, r]
  map_nonunit' := by
    intro a ha
    rw [(by simpa only [isUnit_iff_ne_zero, not_not] using ha : a = 0)]
    simp [value]
private lemma order {w : K} (hw : IsPrimitiveRoot w 4) : orderOf (chi hw) = 4 := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one; apply MulChar.ext; intro a
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    change (if (a : F) = 0 then 0 else w ^ ix a) ^ 4 = 1
    rw [ite_eq_right a.ne_zero, pow_right_comm, hw.pow_eq_one, one_pow]
  · apply hw.dvd_of_pow_eq_one
    have h := DFunLike.congr_fun (pow_orderOf_eq_one (chi hw)) (6 : F)
    rw [MulChar.pow_apply' _ (chi hw).orderOf_pos.ne', MulChar.one_apply
        (isUnit_iff_ne_zero.mpr (by decide : (6 : F) ≠ 0))] at h
    change (w ^ 1) ^ _ = 1 at h; simpa only [pow_one] using h
private def classify (k : ℕ) (a : F) : Option (Fin 4) :=
  if a = 0 ∨ a = 1 then none else some ⟨(k * ix a + ix (1 - a)) % 4, Nat.mod_lt _ (by decide)⟩
private lemma values {w : K} (hw : IsPrimitiveRoot w 4) {k : ℕ} (hk : k ≠ 0) (a : F) :
    (chi hw ^ k) a * chi hw (1 - a) =
    ∑ i : Fin 4, if classify k a = some i then w ^ i.val else 0 := by
  rw [MulChar.pow_apply' _ hk]; change value w a ^ k * value w (1 - a) = _
  by_cases ha : a = 0
  · simp [ha, classify, value, hk]
  by_cases hb : a = 1
  · simp [hb, classify, value]
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  let j : Fin 4 := ⟨(k * ix a + ix (1 - a))%4, Nat.mod_lt _ (by decide)⟩
  have c : classify k a = some j := by simp [classify, ha, hb, j]
  simp only [value, ite_eq_right ha, ite_eq_right h1, c, Option.some.injEq, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ←pow_mul, ←pow_add]
  rw [pow_eq_pow_mod _ hw.pow_eq_one]; simp only [j, Nat.mul_comm (ix a) k]
private def cnt (k : ℕ) (i : Fin 4) := (Finset.univ.filter (fun a : F => classify k a =
    some i)).card
private lemma jac {w : K} (hw : IsPrimitiveRoot w 4) {k : ℕ} (hk : k ≠ 0) :
    jacobiSum (chi hw ^ k) (chi hw) = ∑ i : Fin 4, (cnt k i : K) * w ^ i.val := by
  simp only [jacobiSum, values hw hk]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_filter]; simp [cnt, nsmul_eq_mul]
private lemma idx (a : F) (ha : a ≠ 0) : (13 : F) ^ ix a = (a ^ ((17 - 1) / 4))⁻¹ :=
  (by decide +kernel : ∀ a : F, a ≠ 0 → (13 : F) ^ ix a = (a ^ ((17 - 1) / 4))⁻¹) a ha
private lemma radical [CharZero K] {w : K} (hw : IsPrimitiveRoot w 4) {ψ : AddChar F K} (hp
    : ψ.IsPrimitive) :
    gaussSum (chi hw) ψ ^ 4 = -((4 + w) * (4 - w) ^ 3) ∧ -((4 + w) * (4 - w) ^ 3) = -255 +
        136 * w := by
  let χ := chi hw
  have ne (j : ℕ) (h : ¬ 4 ∣ j) : χ ^ j ≠ 1 := by
    intro eq; exact h ((order hw) ▸ orderOf_dvd_of_pow_eq_one eq)
  have ne1 : χ ≠ 1 := by simpa using ne 1 (by decide)
  have last := gaussSum_mul_gaussSum_pow_orderOf_sub_one ne1 hp
  change gaussSum χ ψ * gaussSum (χ ^ (orderOf (chi hw) - 1)) ψ = _ at last
  rw [order, ZMod.card] at last
  have sign : χ (-1) = 1 := by change w ^ 0 = _; simp
  rw [sign] at last
  have c1 := (by decide : ∀ i : Fin 4, cnt 1 i = ![3, 2, 4, 6] i)
  have j1 : jacobiSum (χ ^ 1) χ = 3 + 2 * w + 4 * w ^ 2 + 6 * w ^ 3 := by
    rw [jac hw (by decide)]
    simp only [c1, Fin.sum_univ_succ]; norm_num; ring
  have a1 := jacobiSum_mul_nontrivial (χ := χ ^ 1) (φ := χ)
    (by rw [←pow_succ]; exact ne _ (by decide)) ψ
  rw [←pow_succ, j1] at a1
  have c2 := (by decide : ∀ i : Fin 4, cnt 2 i = ![3, 2, 4, 6] i)
  have j2 : jacobiSum (χ ^ 2) χ = 3 + 2 * w + 4 * w ^ 2 + 6 * w ^ 3 := by
    rw [jac hw (by decide)]
    simp only [c2, Fin.sum_univ_succ]; norm_num; ring
  have a2 := jacobiSum_mul_nontrivial (χ := χ ^ 2) (φ := χ)
    (by rw [←pow_succ]; exact ne _ (by decide)) ψ
  rw [←pow_succ, j2] at a2
  have phi := hw.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at phi
  have f : w ^ 2 + 1 = 0 := by
    have h := ((hw.pow_of_dvd (p := 2) (by decide) (by decide) : IsPrimitiveRoot (w ^ 2)
        2).eq_neg_one_of_two_right)
    linear_combination h
  have g2 : (gaussSum χ ψ) ^ 2 = gaussSum (χ ^ 2) ψ * (3 + 2 * w + 4 * w ^ 2 + 6 * w ^ 3) := by
    calc
      (gaussSum χ ψ) ^ 2 = gaussSum χ ψ * gaussSum χ ψ := pow_two _
      _ = _ := by simpa only [pow_one] using a1.symm
  have g3 : (gaussSum χ ψ) ^ 3 = gaussSum (χ ^ 3) ψ * (3 + 2 * w + 4 * w ^ 2 + 6 * w ^ 3) *
      (3 + 2 * w + 4 * w ^ 2 + 6 * w ^ 3) := by
    rw [pow_succ, g2]; linear_combination -(1 * (3 + 2 * w + 4 * w ^ 2 + 6 * w ^ 3)) * a2
  have raw : (gaussSum χ ψ) ^ 4 = 17 * (3 + 2 * w + 4 * w ^ 2 + 6 * w ^ 3) * (3 + 2 * w + 4
      * w ^ 2 + 6 * w ^ 3) := by
    rw [pow_succ, g3]
    norm_num at last
    linear_combination (1 * (3 + 2 * w + 4 * w ^ 2 + 6 * w ^ 3) * (3 + 2 * w + 4 * w ^ 2 +
        6 * w ^ 3)) * last
  constructor
  · rw [raw]
    linear_combination ((409) + (76) * w ^ 1 + (67) * w ^ 2 + (816) * w ^ 3 + (612) * w ^ 4) * f
  · linear_combination ((-1) + (-8) * w ^ 1 + (1) * w ^ 2) * f


private noncomputable abbrev L := CyclotomicField 68 ℚ
private noncomputable instance algQ : Algebra ℚ L := CyclotomicField.algebra 68 ℚ
private instance cyc : IsCyclotomicExtension {68} ℚ L := CyclotomicField.isCyclotomicExtension _ _
private instance gal : IsGalois ℚ L := IsCyclotomicExtension.isGalois {68} ℚ L
private noncomputable abbrev t : L := zeta 68 ℚ L
private noncomputable abbrev w : L := t ^ 17
private noncomputable abbrev z : L := t ^ 4
private lemma wPrim : IsPrimitiveRoot w 4 := (zeta_spec 68 ℚ L).pow_of_dvd (by decide : 17
    ≠ 0) (by decide)
private lemma zPrim : IsPrimitiveRoot z 17 := (zeta_spec 68 ℚ L).pow_of_dvd (by decide : 4
    ≠ 0) (by decide)
private noncomputable abbrev ψ : AddChar F L := AddChar.zmodChar 17 zPrim.pow_eq_one
private noncomputable abbrev E := autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 68))
private noncomputable abbrev χ := chi wPrim
private noncomputable abbrev G := gaussSum χ ψ
private noncomputable abbrev B := adjoin ℚ ({w} : Set L)
private noncomputable abbrev H := adjoin B ({G} : Set L)
private lemma fixedW (σ : L ≃ₐ[ℚ] L) : σ w = w ↔ (E σ : ZMod 68).val % 4 = 1 := by
  let v := (E σ : ZMod 68).val
  have eq : σ w = w ^ v := by
    change σ (t ^ 17) = (t ^ 17) ^ v
    rw [map_pow, autEquivPow_spec L (cyclotomic.irreducible_rat (by decide : 0 < 68)),
        pow_right_comm]
  rw [eq, pow_eq_pow_mod v wPrim.pow_eq_one]; constructor
  · intro e
    exact wPrim.pow_inj (Nat.mod_lt _ (by decide)) (by decide) (e.trans (pow_one w).symm)
  · intro e; change v%4 = 1 at e; simp [e]
private lemma fixedG (σ : L ≃ₐ[ℚ] L) (h : σ w = w) :
    σ G = G ↔ ix ((E σ : ZMod 68).val : F) = 0 := by
  let u := E σ
  let v := (u : ZMod 68).val
  have nz : (v : F) ≠ 0 := (by decide +kernel : ∀ a : (ZMod 68)ˣ, ((((a : ZMod 68).val) : F)) ≠ 0) u
  let a : Fˣ := Units.mk0 (v : F) nz
  have cz : σ z = z ^ v := by
    change σ (t ^ 4) = (t ^ 4) ^ v
    rw [map_pow, autEquivPow_spec L (cyclotomic.irreducible_rat (by decide : 0 < 68)),
        pow_right_comm]
  have hc (x : F) : σ (χ x) = χ x := by
    change σ (if x = 0 then 0 else w ^ ix x) = (if x = 0 then 0 else w ^ ix x)
    split_ifs <;> simp only [map_zero, map_pow, h]
  have he (x : F) : σ (ψ x) = ψ.mulShift a x := by
    rw [AddChar.mulShift_apply, AddChar.zmodChar_apply, AddChar.zmodChar_apply, map_pow,
        cz, ←pow_mul]
    change z ^ (v * x.val) = z ^ (((v : F) * x).val)
    rw [pow_eq_pow_mod (v * x.val) zPrim.pow_eq_one, ZMod.val_mul, ZMod.val_natCast,
        Nat.mod_mul_mod]
  have action : σ G = gaussSum χ (ψ.mulShift a) := by
    change σ (∑ x : F, χ x * ψ x) = _; rw [map_sum]; simp only [map_mul, hc, he, gaussSum]
  have neχ : χ ≠ 1 := by
    intro eq; have e := order wPrim; change orderOf χ = 4 at e; rw [eq, orderOf_one] at e; omega
  have ng : G ≠ 0 := gaussSum_ne_zero_of_nontrivial (by rw [ZMod.card]; norm_num) neχ
    (AddChar.zmodChar_primitive_of_primitive_root _ zPrim)
  have law := gaussSum_mulShift χ ψ a; rw [←action] at law
  have cv : χ a = w ^ (ix (v : F)) := ite_eq_right nz
  rw [cv] at law
  have lb : ix (v : F) < 4 := (by decide : ∀ x, ix x < 4) _
  constructor
  · intro eq; rw [eq] at law
    have one : w ^ ix (v : F) = 1 := (mul_right_cancel₀ ng) (law.trans (one_mul G).symm)
    exact Nat.eq_zero_of_dvd_of_lt (wPrim.dvd_of_pow_eq_one _ one) lb
  · intro eq; change ix (v : F) = 0 at eq; simpa only [eq, pow_zero, one_mul] using law
private lemma fieldData : Module.finrank B H = 4 ∧
    ∀ σ : L ≃ₐ[ℚ] L, σ ∈ (H.restrictScalars ℚ).fixingSubgroup ↔
      (E σ : ZMod 68).val % 4 = 1 ∧ (∃ a : F, a ^ 4 = (((E σ : ZMod 68).val) : F)) := by
  let cond (u : (ZMod 68)ˣ) := (u : ZMod 68).val % 4 = 1
  let ker (u : (ZMod 68)ˣ) := (∃ a : F, a ^ 4 = (((u : ZMod 68).val) : F))
  have fB (σ : L ≃ₐ[ℚ] L) : σ ∈ B.fixingSubgroup ↔ cond (E σ) := by
    rw [fixes]; simpa only [Set.mem_singleton_iff, forall_eq] using (fixedW σ)
  have fH (σ : L ≃ₐ[ℚ] L) : σ ∈ (H.restrictScalars ℚ).fixingSubgroup ↔ cond (E σ) ∧ ker (E σ) := by
    rw [show H.restrictScalars ℚ = adjoin ℚ ({w}∪{G} : Set L) from adjoin_adjoin_left .., fixes]
    simp only [Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    have key : ∀ u : (ZMod 68)ˣ, ix ((u : ZMod 68).val : F) = 0 ↔ ker u := by decide +kernel
    exact ⟨fun ⟨hw, hg⟩ => ⟨(fixedW σ).mp hw, (key _).mp ((fixedG σ hw).mp hg)⟩,
      fun ⟨hw, hg⟩ => ⟨(fixedW σ).mpr hw, (fixedG σ ((fixedW σ).mpr hw)).mpr ((key _).mpr hg)⟩⟩
  have dB := Nat.card_congr (E.toEquiv.subtypeEquiv fB)
  have dH := Nat.card_congr (E.toEquiv.subtypeEquiv (q := fun u => cond u ∧ ker u) fH)
  have aB : Nat.card {u : (ZMod 68)ˣ // cond u} = 16 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have aH : Nat.card {u : (ZMod 68)ˣ // cond u ∧ ker u} = 4 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have bb : Module.finrank B L = 16 := (IsGalois.card_fixingSubgroup_eq_finrank
      B).symm.trans (dB.trans aB)
  have hh : Module.finrank H L = 4 := (IsGalois.card_fixingSubgroup_eq_finrank
      (H.restrictScalars ℚ)).symm.trans (dH.trans aH)
  refine ⟨?_, fH⟩; have d := Module.finrank_mul_finrank B H L; rw [bb, hh] at d; omega
end Key17
end QuarticUnits
open QuarticUnits Polynomial IntermediateField IsCyclotomicExtension

/-- **Opposite unit factors in two quartic Gauss sums.**
Use the fourth root $i$ that reduces to $5$ modulo $13$, or to $13$ modulo $17$,
and take the quartic character reducing to $a^{-(p-1)/4}$ at nonzero $a$.
The fourth powers of the corresponding Gauss sums are $(3+2i)(3-2i)^3=65-156i$
and $-(4+i)(4-i)^3=-255+136i$, respectively. Each sum generates the quartic
subfield over $\mathbb Q(i)$: its stabilizer there consists of the fourth powers modulo $p$.

Source: Paul Garrett, *Number theory notes 2011–12*, examples 19.8–19.9, p. 110,
<https://www-users.cse.umn.edu/~garrett/m/number_theory/Notes_2011-12.pdf#page=110>.
The expansions and character tables are computed here. -/
public theorem opposite_unit_factors_in_the_quartic_gauss_sums_at_thirteen_and_seventeen :
    (let L := CyclotomicField 52 ℚ
     letI ratAlg : Algebra ℚ L := CyclotomicField.algebra 52 ℚ
     letI cyc : IsCyclotomicExtension {52} ℚ L := CyclotomicField.isCyclotomicExtension _ _
     let t := zeta 52 ℚ L
     let w := t ^ 13
     ∃ χ : MulChar (ZMod 13) L, ∃ ψ : AddChar (ZMod 13) L,
       (∀ x : ZMod 13, x ≠ 0 → ∃ e : Fin 4, χ x = w ^ e.val ∧ (5 : ZMod 13) ^ e.val = (x ^ 3)⁻¹) ∧
       ψ 1 = t ^ 4 ∧ orderOf χ = 4 ∧
       let G := gaussSum χ ψ
       let B := adjoin ℚ ({w} : Set L)
       let H := adjoin B ({G} : Set L)
       G ^ 4 = (3 + 2 * w) * (3 - 2 * w) ^ 3 ∧ (3 + 2 * w) * (3 - 2 * w) ^ 3 = 65 - 156 * w
           ∧ Module.finrank B H = 4 ∧
       ∀ σ : L ≃ₐ[ℚ] L, σ ∈ (H.restrictScalars ℚ).fixingSubgroup ↔
         let v := (autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 52)) σ : ZMod 52).val
         v%4 = 1 ∧ (∃ a : ZMod 13, a ^ 4 = (v : ZMod 13))) ∧
    (let L := CyclotomicField 68 ℚ
     letI ratAlg : Algebra ℚ L := CyclotomicField.algebra 68 ℚ
     letI cyc : IsCyclotomicExtension {68} ℚ L := CyclotomicField.isCyclotomicExtension _ _
     let t := zeta 68 ℚ L
     let w := t ^ 17
     ∃ χ : MulChar (ZMod 17) L, ∃ ψ : AddChar (ZMod 17) L,
       (∀ x : ZMod 17, x ≠ 0 → ∃ e : Fin 4, χ x = w ^ e.val ∧ (13 : ZMod 17) ^ e.val = (x ^ 4)⁻¹) ∧
       ψ 1 = t ^ 4 ∧ orderOf χ = 4 ∧
       let G := gaussSum χ ψ
       let B := adjoin ℚ ({w} : Set L)
       let H := adjoin B ({G} : Set L)
       G ^ 4 = -((4 + w) * (4 - w) ^ 3) ∧ -((4 + w) * (4 - w) ^ 3) = -255 + 136 * w ∧
           Module.finrank B H = 4 ∧
       ∀ σ : L ≃ₐ[ℚ] L, σ ∈ (H.restrictScalars ℚ).fixingSubgroup ↔
         let v := (autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 68)) σ : ZMod 68).val
         v%4 = 1 ∧ (∃ a : ZMod 17, a ^ 4 = (v : ZMod 17))) := by
  constructor
  · let L := Key13.L
    refine ⟨Key13.χ, Key13.ψ, ?_, ?_, Key13.order Key13.wPrim, ?_⟩
    · intro x hx
      exact ⟨⟨Key13.ix x, (by decide : ∀ a, Key13.ix a < 4) x⟩, ite_eq_right hx, Key13.idx x hx⟩
    · rw [AddChar.zmodChar_apply]; change Key13.z ^ 1 = _; exact pow_one _
    · have r := Key13.radical Key13.wPrim (AddChar.zmodChar_primitive_of_primitive_root _
        Key13.zPrim)
      exact ⟨r.1, r.2, Key13.fieldData⟩
  · let L := Key17.L
    refine ⟨Key17.χ, Key17.ψ, ?_, ?_, Key17.order Key17.wPrim, ?_⟩
    · intro x hx
      exact ⟨⟨Key17.ix x, (by decide : ∀ a, Key17.ix a < 4) x⟩, ite_eq_right hx, Key17.idx x hx⟩
    · rw [AddChar.zmodChar_apply]; change Key17.z ^ 1 = _; exact pow_one _
    · have r := Key17.radical Key17.wPrim (AddChar.zmodChar_primitive_of_primitive_root _
        Key17.zPrim)
      exact ⟨r.1, r.2, Key17.fieldData⟩
end MetaMathlibExt
