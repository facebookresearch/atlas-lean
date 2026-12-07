/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerTupleOrderStrata
public import Mathlib.Data.Nat.Find

/-!
# Least order of a tuple in a prime-power residue ring

A fixed tuple has a common threshold given by the greatest exponent, bounded by the
modulus exponent, for which the corresponding prime power divides every coordinate.
A word of length `k+1` vanishes at order `k` exactly as prescribed by that threshold.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

variable {p n r : ℕ}

/-- The greatest exponent at most `n` dividing every coordinate by the corresponding
power of `p`, measured on the canonical natural representatives. -/
def commonPrimePowerThreshold (a : Fin r → ZMod (p ^ n)) : ℕ :=
  Nat.findGreatest (fun e ↦ ∀ i, p ^ e ∣ (a i).val) n

/-- Up to the modulus exponent, common divisibility is exactly the initial segment ending
at the common threshold. -/
theorem commonPrimePowerThreshold_dvd_iff (a : Fin r → ZMod (p ^ n)) {e : ℕ} (he : e ≤ n) :
    (∀ i, p ^ e ∣ (a i).val) ↔ e ≤ commonPrimePowerThreshold a := by
  unfold commonPrimePowerThreshold
  constructor
  · exact Nat.le_findGreatest (P := fun j ↦ ∀ i, p ^ j ∣ (a i).val) he
  · intro h i
    have ht := Nat.findGreatest_spec (P := fun j ↦ ∀ i, p ^ j ∣ (a i).val)
      (Nat.zero_le n) (fun _ ↦ by simp)
    exact (pow_dvd_pow p h).trans (ht i)

/-- The top threshold occurs exactly for the zero tuple, including the empty tuple. -/
theorem commonPrimePowerThreshold_eq_top_iff (hp : p.Prime) (a : Fin r → ZMod (p ^ n)) :
    commonPrimePowerThreshold a = n ↔ ∀ i, a i = 0 := by
  have hb : commonPrimePowerThreshold a ≤ n := Nat.findGreatest_le n
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos _).ne'⟩
  constructor
  · intro h i
    have hd := (commonPrimePowerThreshold_dvd_iff a le_rfl).mpr h.ge i
    apply (ZMod.val_eq_zero _).mp
    by_contra hnz
    exact (ZMod.val_lt (a i)).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hd)
  · intro h
    exact le_antisymm hb ((commonPrimePowerThreshold_dvd_iff a le_rfl).mp
      (fun i ↦ by rw [h i, ZMod.val_zero]; exact dvd_zero _))

/-- For a nontrivial prime-power modulus, threshold zero means that some coordinate is a unit. -/
theorem commonPrimePowerThreshold_eq_zero_iff (hp : p.Prime) (hn : 0 < n)
    (a : Fin r → ZMod (p ^ n)) :
    commonPrimePowerThreshold a = 0 ↔ ∃ i, IsUnit (a i) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos _).ne'⟩
  have hdiv : (∀ i, p ∣ (a i).val) ↔ 1 ≤ commonPrimePowerThreshold a := by
    simpa only [pow_one] using commonPrimePowerThreshold_dvd_iff a (show 1 ≤ n from hn)
  have hunit (i : Fin r) : IsUnit (a i) ↔ ¬ p ∣ (a i).val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (a i)]
    exact ZMod.isUnit_natCast_iff_not_dvd_pow hp hn
  constructor
  · intro h
    have hnall : ¬ ∀ i, p ∣ (a i).val := fun hall ↦ by have := hdiv.mp hall; omega
    obtain ⟨i, hi⟩ := not_forall.mp hnall
    exact ⟨i, (hunit i).mpr hi⟩
  · rintro ⟨i, hi⟩
    by_contra hh
    exact (hunit i).mp hi (hdiv.mpr (Nat.pos_of_ne_zero hh) i)

variable [CommRingObj (C := Type) (ZMod (p ^ n))]
variable (hm : ∀ x y : ZMod (p ^ n), μ[ZMod (p ^ n)] (x, y) = x * y)
variable (hz : ∀ x : ZMod (p ^ n), (0 : ZMod (p ^ n) ⟶ ZMod (p ^ n)) x = 0)

include hm hz in
/-- A prescribed tuple is realized by the actual order-`k` locus precisely when its
common threshold multiplied by the defining word length `k+1` reaches `n`. -/
theorem exists_coord_primePower_iff (hp : p.Prime) (a : Fin r → ZMod (p ^ n)) (k : ℕ) :
    (∃ x : higherInfinitesimalsTuple (ZMod (p ^ n)) k r,
      ∀ i, coord (ZMod (p ^ n)) k r i x = a i) ↔
      n ≤ (k + 1) * commonPrimePowerThreshold a := by
  by_cases hn : n = 0
  · subst n
    have : Subsingleton (ZMod (p ^ 0)) := by simpa only [pow_zero] using
      (inferInstance : Subsingleton (ZMod 1))
    let x : PUnit ⟶ higherInfinitesimalsTuple (ZMod (p ^ 0)) k r :=
      lift (ZMod (p ^ 0)) k r (fun i ↦ ↾fun _ ↦ a i) (fun _ ↦
        ConcreteCategory.ext_apply fun _ ↦ Subsingleton.elim _ _)
    exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ ⟨x PUnit.unit, fun _ ↦ Subsingleton.elim _ _⟩⟩
  have hn' := Nat.pos_of_ne_zero hn
  let e := n ⌈/⌉ (k + 1)
  have he : e ≤ n := (ceilDiv_le_iff_le_mul (Nat.succ_pos k)).mpr (by
    have hk : 1 ≤ k + 1 := Nat.succ_pos k
    simpa only [one_mul] using Nat.mul_le_mul_right n hk)
  have hval (x : ZMod (p ^ n)) :
      x ∈ Ideal.span {(p : ZMod (p ^ n)) ^ e} ↔ p ^ e ∣ x.val :=
    Ideal.mem_span_singleton.trans
      ((higherInfinitesimals.zmod_primePow_pow_eq_zero_iff_dvd hp hn' (Nat.succ_pos k) x).symm.trans
        (higherInfinitesimals.zmod_primePow_pow_eq_zero_iff hp hn' (Nat.succ_pos k) x))
  have hrealized : (∃ x : higherInfinitesimalsTuple (ZMod (p ^ n)) k r,
      ∀ i, coord (ZMod (p ^ n)) k r i x = a i) ↔ ∀ i, p ^ e ∣ (a i).val := by
    let E := primePowerTupleIdealIso hm hz hp hn' k r
    constructor
    · rintro ⟨x, hx⟩ i
      have hc := (primePowerTupleIdealIso_hom_coord hm hz hp hn' k r x i).trans (hx i)
      let F := fun _ : Fin r ↦ (Ideal.span {(p : ZMod (p ^ n)) ^ e} : Type)
      have hi : (Pi.π F i (E.hom x)).val = a i := hc
      exact (hval _).mp (hi ▸ (Pi.π F i (E.hom x)).property)
    · intro ha
      let z := Pi.lift (fun i : Fin r ↦ ↾fun _ : PUnit ↦
        (⟨a i, (hval _).mpr (ha i)⟩ : Ideal.span {(p : ZMod (p ^ n)) ^ e}))
      refine ⟨E.inv (z PUnit.unit), fun i ↦ ?_⟩
      rw [primePowerTupleIdealIso_inv_coord, Types.pi_lift_π_apply]
      rfl
  rw [hrealized, commonPrimePowerThreshold_dvd_iff a he]
  exact ceilDiv_le_iff_le_mul (Nat.succ_pos k)

include hm hz in
/-- The trivial modulus has least order zero. For a nontrivial modulus and threshold zero
there is no finite order; otherwise the least order is `⌈n / threshold⌉ - 1`. -/
theorem least_coord_primePower_order (hp : p.Prime) (a : Fin r → ZMod (p ^ n)) :
    let orders := {k : ℕ | ∃ x : higherInfinitesimalsTuple (ZMod (p ^ n)) k r,
      ∀ i, coord (ZMod (p ^ n)) k r i x = a i}
    let t := commonPrimePowerThreshold a
    if n = 0 then IsLeast orders 0 else
      if t = 0 then orders = ∅ else IsLeast orders (n ⌈/⌉ t - 1) := by
  dsimp only
  let t := commonPrimePowerThreshold a
  by_cases hn : n = 0
  · rw [ite_eq_left hn]
    exact ⟨(exists_coord_primePower_iff hm hz hp a 0).mpr (by omega), fun _ _ ↦ Nat.zero_le _⟩
  rw [ite_eq_right hn]
  by_cases ht : t = 0
  · rw [ite_eq_left ht]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro k hk
    have h := (exists_coord_primePower_iff hm hz hp a k).mp hk
    change n ≤ (k + 1) * t at h
    rw [ht, Nat.mul_zero] at h
    exact hn (Nat.eq_zero_of_le_zero h)
  rw [ite_eq_right ht]
  have ht' := Nat.pos_of_ne_zero ht
  let c := n ⌈/⌉ t
  have hc : 0 < c := by
    have h := (ceilDiv_le_iff_le_mul ht' (b := n) (c := c)).mp le_rfl
    by_contra hpos
    have hzero : c = 0 := by omega
    rw [hzero, Nat.mul_zero] at h
    exact hn (Nat.eq_zero_of_le_zero h)
  have calcOrder (k : ℕ) : (∃ x : higherInfinitesimalsTuple (ZMod (p ^ n)) k r,
      ∀ i, coord (ZMod (p ^ n)) k r i x = a i) ↔ c ≤ k + 1 := by
    rw [exists_coord_primePower_iff hm hz hp a k, Nat.mul_comm]
    exact (ceilDiv_le_iff_le_mul ht').symm
  exact ⟨(calcOrder (c - 1)).mpr (by omega), fun k hk ↦ by
    change c - 1 ≤ k
    have := (calcOrder k).mp hk
    omega⟩

end CategoryTheory.higherInfinitesimalsTuple
