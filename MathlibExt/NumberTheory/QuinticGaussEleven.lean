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
namespace ElevenGauss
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

namespace Key11
private instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev F := ZMod 11
private def ix : F → ℕ := ![0, 0, 3, 4, 1, 2, 2, 1, 4, 3, 0]
private def value (w : K) (a : F) := if a = 0 then 0 else w ^ ix a
private def chi {w : K} (hw : IsPrimitiveRoot w 5) : MulChar F K where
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
      ix (u * v) % 5 = (ix u + ix v) % 5) a b ha hb
    rw [pow_eq_pow_mod _ hw.pow_eq_one, pow_eq_pow_mod (ix a + ix b) hw.pow_eq_one, r]
  map_nonunit' := by
    intro a ha
    rw [(by simpa only [isUnit_iff_ne_zero, not_not] using ha : a = 0)]
    simp [value]
private lemma order {w : K} (hw : IsPrimitiveRoot w 5) : orderOf (chi hw) = 5 := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one; apply MulChar.ext; intro a
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    change (if (a : F) = 0 then 0 else w ^ ix a) ^ 5 = 1
    rw [ite_eq_right a.ne_zero, pow_right_comm, hw.pow_eq_one, one_pow]
  · apply hw.dvd_of_pow_eq_one
    have h := DFunLike.congr_fun (pow_orderOf_eq_one (chi hw)) (4 : F)
    rw [MulChar.pow_apply' _ (chi hw).orderOf_pos.ne', MulChar.one_apply
        (isUnit_iff_ne_zero.mpr (by decide : (4 : F) ≠ 0))] at h
    change (w ^ 1) ^ _ = 1 at h; simpa only [pow_one] using h
private def classify (k : ℕ) (a : F) : Option (Fin 5) :=
  if a = 0 ∨ a = 1 then none else some ⟨(k * ix a + ix (1 - a)) % 5, Nat.mod_lt _ (by decide)⟩
private lemma values {w : K} (hw : IsPrimitiveRoot w 5) {k : ℕ} (hk : k ≠ 0) (a : F) :
    (chi hw ^ k) a * chi hw (1 - a) =
    ∑ i : Fin 5, if classify k a = some i then w ^ i.val else 0 := by
  rw [MulChar.pow_apply' _ hk]; change value w a ^ k * value w (1 - a) = _
  by_cases ha : a = 0
  · simp [ha, classify, value, hk]
  by_cases hb : a = 1
  · simp [hb, classify, value]
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  let j : Fin 5 := ⟨(k * ix a + ix (1 - a))%5, Nat.mod_lt _ (by decide)⟩
  have c : classify k a = some j := by simp [classify, ha, hb, j]
  simp only [value, ite_eq_right ha, ite_eq_right h1, c, Option.some.injEq, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ←pow_mul, ←pow_add]
  rw [pow_eq_pow_mod _ hw.pow_eq_one]; simp only [j, Nat.mul_comm (ix a) k]
private def cnt (k : ℕ) (i : Fin 5) := (Finset.univ.filter (fun a : F => classify k a =
    some i)).card
private lemma jac {w : K} (hw : IsPrimitiveRoot w 5) {k : ℕ} (hk : k ≠ 0) :
    jacobiSum (chi hw ^ k) (chi hw) = ∑ i : Fin 5, (cnt k i : K) * w ^ i.val := by
  simp only [jacobiSum, values hw hk]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_filter]; simp [cnt, nsmul_eq_mul]
private lemma idx (a : F) (ha : a ≠ 0) : (9 : F) ^ ix a = (a ^ ((11 - 1) / 5))⁻¹ :=
  (by decide +kernel : ∀ a : F, a ≠ 0 → (9 : F) ^ ix a = (a ^ ((11 - 1) / 5))⁻¹) a ha
private lemma radical [CharZero K] {w : K} (hw : IsPrimitiveRoot w 5) {ψ : AddChar F K} (hp
    : ψ.IsPrimitive) :
    gaussSum (chi hw) ψ ^ 5 = w ^ 2 * (2 + w) * (2 + w ^ 2) ^ 3 * (2 + w ^ 3) ^ 2 * (2 + w
        ^ 4) ^ 4 ∧ w ^ 2 * (2 + w) * (2 + w ^ 2) ^ 3 * (2 + w ^ 3) ^ 2 * (2 + w ^ 4) ^ 4 = -176
        + 275 * w + 110 * w ^ 2 - 110 * w ^ 3 := by
  let χ := chi hw
  have ne (j : ℕ) (h : ¬ 5 ∣ j) : χ ^ j ≠ 1 := by
    intro eq; exact h ((order hw) ▸ orderOf_dvd_of_pow_eq_one eq)
  have ne1 : χ ≠ 1 := by simpa using ne 1 (by decide)
  have last := gaussSum_mul_gaussSum_pow_orderOf_sub_one ne1 hp
  change gaussSum χ ψ * gaussSum (χ ^ (orderOf (chi hw) - 1)) ψ = _ at last
  rw [order, ZMod.card] at last
  have sign : χ (-1) = 1 := by change w ^ 0 = _; simp
  rw [sign] at last
  have c1 := (by decide : ∀ i : Fin 5, cnt 1 i = ![2, 0, 2, 4, 1] i)
  have j1 : jacobiSum (χ ^ 1) χ = 2 + 0 * w + 2 * w ^ 2 + 4 * w ^ 3 + 1 * w ^ 4 := by
    rw [jac hw (by decide)]
    simp only [c1, Fin.sum_univ_succ]; norm_num; ring
  have a1 := jacobiSum_mul_nontrivial (χ := χ ^ 1) (φ := χ)
    (by rw [←pow_succ]; exact ne _ (by decide)) ψ
  rw [←pow_succ, j1] at a1
  have c2 := (by decide : ∀ i : Fin 5, cnt 2 i = ![2, 4, 0, 1, 2] i)
  have j2 : jacobiSum (χ ^ 2) χ = 2 + 4 * w + 0 * w ^ 2 + 1 * w ^ 3 + 2 * w ^ 4 := by
    rw [jac hw (by decide)]
    simp only [c2, Fin.sum_univ_succ]; norm_num; ring
  have a2 := jacobiSum_mul_nontrivial (χ := χ ^ 2) (φ := χ)
    (by rw [←pow_succ]; exact ne _ (by decide)) ψ
  rw [←pow_succ, j2] at a2
  have c3 := (by decide : ∀ i : Fin 5, cnt 3 i = ![2, 0, 2, 4, 1] i)
  have j3 : jacobiSum (χ ^ 3) χ = 2 + 0 * w + 2 * w ^ 2 + 4 * w ^ 3 + 1 * w ^ 4 := by
    rw [jac hw (by decide)]
    simp only [c3, Fin.sum_univ_succ]; norm_num; ring
  have a3 := jacobiSum_mul_nontrivial (χ := χ ^ 3) (φ := χ)
    (by rw [←pow_succ]; exact ne _ (by decide)) ψ
  rw [←pow_succ, j3] at a3
  have phi := hw.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at phi
  have f : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0 := by linear_combination phi
  have g2 : (gaussSum χ ψ) ^ 2 = gaussSum (χ ^ 2) ψ * (2 + 0 * w + 2 * w ^ 2 + 4 * w ^ 3 +
      1 * w ^ 4) := by
    calc
      (gaussSum χ ψ) ^ 2 = gaussSum χ ψ * gaussSum χ ψ := pow_two _
      _ = _ := by simpa only [pow_one] using a1.symm
  have g3 : (gaussSum χ ψ) ^ 3 = gaussSum (χ ^ 3) ψ * (2 + 0 * w + 2 * w ^ 2 + 4 * w ^ 3 +
      1 * w ^ 4) * (2 + 4 * w + 0 * w ^ 2 + 1 * w ^ 3 + 2 * w ^ 4) := by
    rw [pow_succ, g2]
    linear_combination -(1 * (2 + 0 * w + 2 * w ^ 2 + 4 * w ^ 3 + 1 * w ^ 4)) * a2
  have g4 : (gaussSum χ ψ) ^ 4 = gaussSum (χ ^ 4) ψ * (2 + 0 * w + 2 * w ^ 2 + 4 * w ^ 3 +
      1 * w ^ 4) * (2 + 4 * w + 0 * w ^ 2 + 1 * w ^ 3 + 2 * w ^ 4) * (2 + 0 * w + 2 * w ^ 2 + 4
      * w ^ 3 + 1 * w ^ 4) := by
    rw [pow_succ, g3]
    linear_combination -(1 * (2 + 0 * w + 2 * w ^ 2 + 4 * w ^ 3 + 1 * w ^ 4) * (2 + 4 * w +
        0 * w ^ 2 + 1 * w ^ 3 + 2 * w ^ 4)) * a3
  have raw : (gaussSum χ ψ) ^ 5 = 11 * (2 + 0 * w + 2 * w ^ 2 + 4 * w ^ 3 + 1 * w ^ 4) * (2
      + 4 * w + 0 * w ^ 2 + 1 * w ^ 3 + 2 * w ^ 4) * (2 + 0 * w + 2 * w ^ 2 + 4 * w ^ 3 + 1 * w
      ^ 4) := by
    rw [pow_succ, g4]
    norm_num at last
    linear_combination (1 * (2 + 0 * w + 2 * w ^ 2 + 4 * w ^ 3 + 1 * w ^ 4) * (2 + 4 * w +
        0 * w ^ 2 + 1 * w ^ 3 + 2 * w ^ 4) * (2 + 0 * w + 2 * w ^ 2 + 4 * w ^ 3 + 1 * w ^ 4)) *
        last
  constructor
  · rw [raw]
    linear_combination ((88) + (88) * w ^ 1 + (-1024) * w ^ 2 + (1084) * w ^ 3 + (-804) * w
        ^ 4 + (-344) * w ^ 5 + (-744) * w ^ 6 + (-640) * w ^ 7 + (-966) * w ^ 8 + (-1234) * w ^
        9 + (-752) * w ^ 10 + (-1149) * w ^ 11 + (-741) * w ^ 12 + (-828) * w ^ 13 + (-530) * w
        ^ 14 + (-544) * w ^ 15 + (-365) * w ^ 16 + (-261) * w ^ 17 + (-220) * w ^ 18 + (-114) *
        w ^ 19 + (-96) * w ^ 20 + (-45) * w ^ 21 + (-37) * w ^ 22 + (-12) * w ^ 23 + (-10) * w
        ^ 24 + (-4) * w ^ 25 + (-1) * w ^ 26 + (-1) * w ^ 27) * f
  · linear_combination ((176) + (-451) * w ^ 1 + (1189) * w ^ 2 + (-292) * w ^ 3 + (914) *
      w ^ 4 + (432) * w ^ 5 + (1085) * w ^ 6 + (805) * w ^ 7 + (988) * w ^ 8 + (1234) * w ^ 9 +
      (752) * w ^ 10 + (1149) * w ^ 11 + (741) * w ^ 12 + (828) * w ^ 13 + (530) * w ^ 14 +
      (544) * w ^ 15 + (365) * w ^ 16 + (261) * w ^ 17 + (220) * w ^ 18 + (114) * w ^ 19 + (96)
      * w ^ 20 + (45) * w ^ 21 + (37) * w ^ 22 + (12) * w ^ 23 + (10) * w ^ 24 + (4) * w ^ 25 +
      (1) * w ^ 26 + (1) * w ^ 27) * f


private noncomputable abbrev L := CyclotomicField 55 ℚ
private noncomputable instance algQ : Algebra ℚ L := CyclotomicField.algebra 55 ℚ
private instance cyc : IsCyclotomicExtension {55} ℚ L := CyclotomicField.isCyclotomicExtension _ _
private instance gal : IsGalois ℚ L := IsCyclotomicExtension.isGalois {55} ℚ L
private noncomputable abbrev t : L := zeta 55 ℚ L
private noncomputable abbrev w : L := t ^ 11
private noncomputable abbrev z : L := t ^ 5
private lemma wPrim : IsPrimitiveRoot w 5 := (zeta_spec 55 ℚ L).pow_of_dvd (by decide : 11
    ≠ 0) (by decide)
private lemma zPrim : IsPrimitiveRoot z 11 := (zeta_spec 55 ℚ L).pow_of_dvd (by decide : 5
    ≠ 0) (by decide)
private noncomputable abbrev ψ : AddChar F L := AddChar.zmodChar 11 zPrim.pow_eq_one
private noncomputable abbrev E := autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 55))
private noncomputable abbrev χ := chi wPrim
private noncomputable abbrev G := gaussSum χ ψ
private noncomputable abbrev B := adjoin ℚ ({w} : Set L)
private noncomputable abbrev H := adjoin B ({G} : Set L)
private lemma fixedW (σ : L ≃ₐ[ℚ] L) : σ w = w ↔ (E σ : ZMod 55).val % 5 = 1 := by
  let v := (E σ : ZMod 55).val
  have eq : σ w = w ^ v := by
    change σ (t ^ 11) = (t ^ 11) ^ v
    rw [map_pow, autEquivPow_spec L (cyclotomic.irreducible_rat (by decide : 0 < 55)),
        pow_right_comm]
  rw [eq, pow_eq_pow_mod v wPrim.pow_eq_one]; constructor
  · intro e
    exact wPrim.pow_inj (Nat.mod_lt _ (by decide)) (by decide) (e.trans (pow_one w).symm)
  · intro e; change v%5 = 1 at e; simp [e]
private lemma fixedG (σ : L ≃ₐ[ℚ] L) (h : σ w = w) :
    σ G = G ↔ ix ((E σ : ZMod 55).val : F) = 0 := by
  let u := E σ
  let v := (u : ZMod 55).val
  have nz : (v : F) ≠ 0 := (by decide +kernel : ∀ a : (ZMod 55)ˣ, ((((a : ZMod 55).val) : F)) ≠ 0) u
  let a : Fˣ := Units.mk0 (v : F) nz
  have cz : σ z = z ^ v := by
    change σ (t ^ 5) = (t ^ 5) ^ v
    rw [map_pow, autEquivPow_spec L (cyclotomic.irreducible_rat (by decide : 0 < 55)),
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
    intro eq; have e := order wPrim; change orderOf χ = 5 at e; rw [eq, orderOf_one] at e; omega
  have ng : G ≠ 0 := gaussSum_ne_zero_of_nontrivial (by rw [ZMod.card]; norm_num) neχ
    (AddChar.zmodChar_primitive_of_primitive_root _ zPrim)
  have law := gaussSum_mulShift χ ψ a; rw [←action] at law
  have cv : χ a = w ^ (ix (v : F)) := ite_eq_right nz
  rw [cv] at law
  have lb : ix (v : F) < 5 := (by decide : ∀ x, ix x < 5) _
  constructor
  · intro eq; rw [eq] at law
    have one : w ^ ix (v : F) = 1 := (mul_right_cancel₀ ng) (law.trans (one_mul G).symm)
    exact Nat.eq_zero_of_dvd_of_lt (wPrim.dvd_of_pow_eq_one _ one) lb
  · intro eq; change ix (v : F) = 0 at eq; simpa only [eq, pow_zero, one_mul] using law
private lemma fieldData : Module.finrank B H = 5 ∧
    ∀ σ : L ≃ₐ[ℚ] L, σ ∈ (H.restrictScalars ℚ).fixingSubgroup ↔
      (E σ : ZMod 55).val % 5 = 1 ∧ ((E σ : ZMod 55).val % 11 = 1 ∨ (E σ : ZMod 55).val %
          11 = 10) := by
  let cond (u : (ZMod 55)ˣ) := (u : ZMod 55).val % 5 = 1
  let ker (u : (ZMod 55)ˣ) := ((u : ZMod 55).val % 11 = 1 ∨ (u : ZMod 55).val % 11 = 10)
  have fB (σ : L ≃ₐ[ℚ] L) : σ ∈ B.fixingSubgroup ↔ cond (E σ) := by
    rw [fixes]; simpa only [Set.mem_singleton_iff, forall_eq] using (fixedW σ)
  have fH (σ : L ≃ₐ[ℚ] L) : σ ∈ (H.restrictScalars ℚ).fixingSubgroup ↔ cond (E σ) ∧ ker (E σ) := by
    rw [show H.restrictScalars ℚ = adjoin ℚ ({w}∪{G} : Set L) from adjoin_adjoin_left .., fixes]
    simp only [Set.mem_union, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    have key : ∀ u : (ZMod 55)ˣ, ix ((u : ZMod 55).val : F) = 0 ↔ ker u := by decide +kernel
    exact ⟨fun ⟨hw, hg⟩ => ⟨(fixedW σ).mp hw, (key _).mp ((fixedG σ hw).mp hg)⟩,
      fun ⟨hw, hg⟩ => ⟨(fixedW σ).mpr hw, (fixedG σ ((fixedW σ).mpr hw)).mpr ((key _).mpr hg)⟩⟩
  have dB := Nat.card_congr (E.toEquiv.subtypeEquiv fB)
  have dH := Nat.card_congr (E.toEquiv.subtypeEquiv (q := fun u => cond u ∧ ker u) fH)
  have aB : Nat.card {u : (ZMod 55)ˣ // cond u} = 10 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have aH : Nat.card {u : (ZMod 55)ˣ // cond u ∧ ker u} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have bb : Module.finrank B L = 10 := (IsGalois.card_fixingSubgroup_eq_finrank
      B).symm.trans (dB.trans aB)
  have hh : Module.finrank H L = 2 := (IsGalois.card_fixingSubgroup_eq_finrank
      (H.restrictScalars ℚ)).symm.trans (dH.trans aH)
  refine ⟨?_, fH⟩; have d := Module.finrank_mul_finrank B H L; rw [bb, hh] at d; omega
private noncomputable abbrev phi : ℤ[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
private noncomputable abbrev R := AdjoinRoot phi
private noncomputable abbrev r : R := AdjoinRoot.root phi
private def ixInv : Fin 4 → ℕ := ![1, 3, 2, 4]
private def res (j : Fin 4) : ℤ := (-2) ^ ixInv j
private noncomputable def piQ (j : Fin 4) : R →+* ZMod 11 :=
  AdjoinRoot.lift (Int.castRingHom _) (res j : ZMod 11) (by
    simp only [phi, eval₂_add, eval₂_pow, eval₂_X, eval₂_one]; exact (by decide : ∀ i : Fin 4,
      (res i : ZMod 11) ^ 4 + (res i : ZMod 11) ^ 3 + (res i : ZMod 11) ^ 2 + (res i : ZMod
          11) + 1 = 0) j)
private noncomputable def qi (j : Fin 4) := Ideal.span ({2 + r ^ (j.val + 1)} : Set R)
private lemma rrel : r ^ 4 + r ^ 3 + r ^ 2 + r + 1 = 0 := by
  simpa only [phi, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using AdjoinRoot.eval₂_root phi
private lemma iprod : (2 + r) * (2 + r ^ 2) * (2 + r ^ 3) * (2 + r ^ 4) = 11 := by
  linear_combination (5 * r ^ 0 + 3 * r ^ 1 + 4 * r ^ 3 + 1 * r ^ 5 + 1 * r ^ 6) * rrel
private lemma qker (j : Fin 4) : qi j = RingHom.ker (piQ j) := by
  let I := qi j; let q := Ideal.Quotient.mk I
  have p0 (i : Fin 4) : piQ j (2 + r ^ (i.val + 1)) = 2 + (res j : ZMod 11) ^ (i.val + 1) := by
    simp only [map_add, map_ofNat, map_pow, piQ, r, AdjoinRoot.lift_root]
  have tab := (by decide : ∀ j i : Fin 4, 2 + (res j : ZMod 11) ^ (i.val + 1) = 0 ↔ i = j) j
  have inq : q (2 + r ^ (j.val + 1)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _)
  have p11 : q 11 = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr; apply Ideal.mem_span_singleton.mpr
    rw [←iprod]; fin_cases j
    · exact ⟨(2 + r ^ 2) * (2 + r ^ 3) * (2 + r ^ 4), by norm_num; ring⟩
    · exact ⟨(2 + r ^ 1) * (2 + r ^ 3) * (2 + r ^ 4), by norm_num; ring⟩
    · exact ⟨(2 + r ^ 1) * (2 + r ^ 2) * (2 + r ^ 4), by norm_num; ring⟩
    · exact ⟨(2 + r ^ 1) * (2 + r ^ 2) * (2 + r ^ 3), by norm_num; ring⟩
  have rho : q r = (res j : R ⧸ I) := by
    have ord : r ^ 5 = 1 := by linear_combination (r - 1) * rrel
    have e : q r ^ (j.val + 1) = -2 := by
      rw [map_add, map_ofNat, map_pow] at inq; linear_combination inq
    have rr := congrArg (· ^ ixInv j) e
    have fl := (by decide : ∀ j : Fin 4, ((j.val + 1) * ixInv j)%5 = 1) j
    have ff : ∃ k, (j.val + 1) * ixInv j = 5 * k + 1 := ⟨((j.val + 1) * ixInv j) / 5, by omega⟩
    obtain ⟨k, hk⟩ := ff
    rw [←pow_mul, hk, pow_succ, pow_mul, ←map_pow, ord, map_one, one_pow, one_mul] at rr
    simpa only [res, Int.cast_pow, Int.cast_neg, Int.cast_ofNat] using rr
  apply le_antisymm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    change piQ j _ = 0
    rw [p0]
    exact (tab j).mpr rfl
  · rintro x hx; obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    change piQ j (AdjoinRoot.mk _ g) = 0 at hx
    rw [piQ, AdjoinRoot.lift_mk] at hx
    have ev : ((g.eval (res j) : ℤ) : ZMod 11) = 0 := by
      exact (eval₂_at_apply (p := g) (Int.castRingHom (ZMod 11)) (res j)).symm.trans hx
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ev
    apply Ideal.Quotient.eq_zero_iff_mem.mp; change q (AdjoinRoot.mk _ g) = 0
    have em : AdjoinRoot.mk phi g = g.eval₂ (AdjoinRoot.of phi) r := by
      rw [← AdjoinRoot.aeval_eq]; rfl
    rw [em, hom_eval₂, rho]
    have fc : q.comp (AdjoinRoot.of phi) = Int.castRingHom _ := Subsingleton.elim _ _
    rw [fc]; change g.eval₂ (Int.castRingHom (R ⧸ I)) ((Int.castRingHom (R ⧸ I)) (res j)) = 0
    rw [eval₂_at_apply, hk]; simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    have zero11 : (11 : R ⧸ I) = 0 := (map_ofNat q 11).symm.trans p11
    change (11 : R ⧸ I) * (k : R ⧸ I) = 0; rw [zero11, zero_mul]
private lemma primeTable : (∀ j, (qi j).IsPrime) ∧ Function.Injective qi := by
  constructor
  · intro j; rw [qker]; exact RingHom.ker_isPrime _
  · intro i j eq; have mem : 2 + r ^ (i.val + 1) ∈ qi j := eq ▸ Ideal.mem_span_singleton_self _
    rw [qker] at mem; change piQ j _ = 0 at mem
    simp only [map_add, map_ofNat, map_pow, piQ, r, AdjoinRoot.lift_root] at mem
    exact ((by decide : ∀ i j : Fin 4, 2 + (res j : ZMod 11) ^ (i.val + 1) = 0 → i = j) i j) mem
end Key11
end ElevenGauss
open ElevenGauss Polynomial IntermediateField IsCyclotomicExtension

/-- **The quintic Gauss resolvent at eleven.**
Let $w$ be the fifth root of unity reducing to $-2$ at the chosen prime above eleven.
For the character reducing to $a^{-2}$, the fifth power of its Gauss sum is
$w^2(2+w)(2+w^2)^3(2+w^3)^2(2+w^4)^4=-176+275w+110w^2-110w^3$.
The four factors $2+w^j$ generate distinct prime ideals in the fifth cyclotomic order
and multiply to eleven. The sum generates the degree-five subfield
fixed by inversion of the eleventh root of unity over $\mathbb Q(w)$.

Source: Paul Garrett, *Number theory notes 2011–12*, example 19.12, pp. 111–112,
<https://www-users.cse.umn.edu/~garrett/m/number_theory/Notes_2011-12.pdf#page=111>.
The basis coefficients and the stabilizer calculation are derived here. -/
public theorem the_quintic_gauss_resolvent_at_eleven :
    (let f : ℤ[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
     let w := AdjoinRoot.root f
     let I (j : Fin 4) := Ideal.span ({2 + w ^ (j.val + 1)} : Set (AdjoinRoot f))
     (∀ j, (I j).IsPrime) ∧ Function.Injective I) ∧
    (let L := CyclotomicField 55 ℚ
     letI ratAlg : Algebra ℚ L := CyclotomicField.algebra 55 ℚ
     letI cyc : IsCyclotomicExtension {55} ℚ L := CyclotomicField.isCyclotomicExtension _ _
     let t := zeta 55 ℚ L
     let w := t ^ 11
     ∃ χ : MulChar (ZMod 11) L, ∃ ψ : AddChar (ZMod 11) L,
       (∀ x : ZMod 11, x ≠ 0 → ∃ e : Fin 5, χ x = w ^ e.val ∧ (9 : ZMod 11) ^ e.val = (x ^ 2)⁻¹) ∧
       ψ 1 = t ^ 5 ∧ orderOf χ = 5 ∧
       let G := gaussSum χ ψ
       let B := adjoin ℚ ({w} : Set L)
       let H := adjoin B ({G} : Set L)
       G ^ 5 = w ^ 2 * (2 + w) * (2 + w ^ 2) ^ 3 * (2 + w ^ 3) ^ 2 * (2 + w ^ 4) ^ 4 ∧ w ^
           2 * (2 + w) * (2 + w ^ 2) ^ 3 * (2 + w ^ 3) ^ 2 * (2 + w ^ 4) ^ 4 = -176 + 275 * w +
           110 * w ^ 2 - 110 * w ^ 3 ∧ (2 + w) * (2 + w ^ 2) * (2 + w ^ 3) * (2 + w ^ 4) = 11 ∧
           Module.finrank B H = 5 ∧
       ∀ σ : L ≃ₐ[ℚ] L, σ ∈ (H.restrictScalars ℚ).fixingSubgroup ↔
         let v := (autEquivPow L (cyclotomic.irreducible_rat (by decide : 0 < 55)) σ : ZMod 55).val
         v%5 = 1 ∧ (v%11 = 1 ∨ v%11 = 10)) := by
  refine ⟨Key11.primeTable, ?_⟩
  let L := Key11.L
  refine ⟨Key11.χ, Key11.ψ, ?_, ?_, Key11.order Key11.wPrim, ?_⟩
  · intro x hx
    exact ⟨⟨Key11.ix x, (by decide : ∀ a, Key11.ix a < 5) x⟩, ite_eq_right hx, Key11.idx x hx⟩
  · rw [AddChar.zmodChar_apply]; change Key11.z ^ 1 = _; exact pow_one _
  · have r := Key11.radical Key11.wPrim (AddChar.zmodChar_primitive_of_primitive_root _ Key11.zPrim)
    have f := Key11.wPrim.geom_sum_eq_zero (by decide)
    let w := Key11.w; change (∑ i ∈ Finset.range 5, w ^ i) = 0 at f
    norm_num [Finset.sum_range_succ] at f
    refine ⟨r.1, r.2, ?_, Key11.fieldData⟩
    change (2 + w) * (2 + w ^ 2) * (2 + w ^ 3) * (2 + w ^ 4) = 11
    linear_combination (5 * w ^ 0 + 3 * w ^ 1 + 4 * w ^ 3 + 1 * w ^ 5 + 1 * w ^ 6) * f
end MetaMathlibExt
