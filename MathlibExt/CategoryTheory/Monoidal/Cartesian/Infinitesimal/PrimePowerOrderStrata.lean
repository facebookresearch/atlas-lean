/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.OrderInclusion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Scalar infinitesimal orders in a prime-power residue ring

In `ZMod (p^n)`, the order-`k` disk consists of the multiples of `p^⌈n/(k+1)⌉`.
The image of an order inclusion is cut out by the threshold for its source. An inclusion
is invertible exactly when the two thresholds agree. When the threshold drops, the
power of `p` at the new threshold is a point missed by the inclusion.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonObj AddMonObj RingObj

namespace CategoryTheory.higherInfinitesimals

private theorem primePow_dvd_pow_iff {p n d a : ℕ} (hp : p.Prime) (hd : 0 < d) :
    p ^ n ∣ a ^ d ↔ p ^ (n ⌈/⌉ d) ∣ a := by
  by_cases ha : a = 0
  · simp [ha, zero_pow hd.ne']
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ ha), hp.pow_dvd_iff_le_factorization ha,
    Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ceilDiv_le_iff_le_mul hd]

/-- A residue modulo `p^n` has vanishing `d`th power exactly when its canonical natural
representative is divisible by `p^⌈n/d⌉`. -/
theorem zmod_primePow_pow_eq_zero_iff {p n d : ℕ} (hp : p.Prime) (_hn : 0 < n) (hd : 0 < d)
    (a : ZMod (p ^ n)) : a ^ d = 0 ↔ p ^ (n ⌈/⌉ d) ∣ a.val := by
  let : NeZero (p ^ n) := ⟨(pow_pos hp.pos _).ne'⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact primePow_dvd_pow_iff hp hd

/-- The same vanishing criterion is literal divisibility in the residue ring. -/
theorem zmod_primePow_pow_eq_zero_iff_dvd {p n d : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : 0 < d)
    (a : ZMod (p ^ n)) : a ^ d = 0 ↔ (p : ZMod (p ^ n)) ^ (n ⌈/⌉ d) ∣ a := by
  let : NeZero (p ^ n) := ⟨(pow_pos hp.pos _).ne'⟩
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (zmod_primePow_pow_eq_zero_iff hp hn hd a).1 h
    refine ⟨(b : ZMod (p ^ n)), ?_⟩
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← hb, ZMod.natCast_zmod_val]
  · rintro ⟨b, rfl⟩
    have ht : n ≤ (n ⌈/⌉ d) * d := by
      rw [mul_comm]
      exact (ceilDiv_le_iff_le_mul hd).1 le_rfl
    have hz : (p : ZMod (p ^ n)) ^ ((n ⌈/⌉ d) * d) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow p ht
    rw [mul_pow, ← pow_mul, hz, zero_mul]

section TypeLoci

variable {p n : ℕ}
variable [RingObj (C := Type) (ZMod (p ^ n))]

-- The ring object has the ordinary multiplication and zero.
variable (hmul : ∀ a b : (ZMod (p ^ n)), μ[(ZMod (p ^ n))] (a, b) = a * b)
  (hzero : ∀ a : (ZMod (p ^ n)), (0 : (ZMod (p ^ n)) ⟶ (ZMod (p ^ n))) a = 0)

include hmul hzero

omit hzero in
private theorem pow_apply {T : Type} (x : T ⟶ (ZMod (p ^ n))) (k : ℕ) (t : T) :
    (x ^ (k + 1)) t = (x t) ^ (k + 1) := by
  induction k with
  | zero => simp only [Nat.zero_add, pow_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, Hom.mul_def]
    change μ[(ZMod (p ^ n))] ((x ^ (k + 1)) t, x t) = _
    rw [hmul, ih]
    exact (pow_succ (x t) (k + 1)).symm

private theorem coord_pow (k : ℕ) (z : higherInfinitesimals (ZMod (p ^ n)) k) :
    (higherInfinitesimals.ι (ZMod (p ^ n)) k z) ^ (k + 1) = 0 := by
  have h := comp_ι_pow (ZMod (p ^ n)) k (𝟙 (higherInfinitesimals (ZMod (p ^ n)) k))
  rw [Category.id_comp] at h
  have hzero' : (0 : higherInfinitesimals (ZMod (p ^ n)) k ⟶ (ZMod (p ^ n))) z = 0 := by
    let q : higherInfinitesimals (ZMod (p ^ n)) k ⟶ (ZMod (p ^ n)) := ↾fun _ ↦ 0
    exact (ConcreteCategory.congr_hom (AddMonObj.comp_zero q) z).symm.trans (hzero (q z))
  exact (pow_apply hmul (higherInfinitesimals.ι (ZMod (p ^ n)) k) k z).symm.trans
    ((ConcreteCategory.congr_hom h z).trans hzero')

private theorem exists_coord (k : ℕ) (a : (ZMod (p ^ n))) (h : a ^ (k + 1) = 0) :
    ∃ z : higherInfinitesimals (ZMod (p ^ n)) k, higherInfinitesimals.ι (ZMod (p ^ n)) k z = a := by
  let q : (ZMod (p ^ n)) ⟶ (ZMod (p ^ n)) := ↾fun _ ↦ a
  have hq : q ^ (k + 1) = 0 := ConcreteCategory.ext_apply fun x ↦
    (pow_apply hmul q k x).trans (h.trans (hzero x).symm)
  exact ⟨lift (ZMod (p ^ n)) k q hq a, ConcreteCategory.congr_hom (lift_ι (ZMod (p ^ n)) k q hq) a⟩

/-- The actual coordinate of the scalar order disk has range the multiples of the prime power
at its threshold, for the ordinary multiplication and zero on the residue ring object. -/
theorem mem_range_ι_zmod_primePow_iff (hp : p.Prime) (hn : 0 < n) (k : ℕ) (a : (ZMod (p ^ n))) :
    a ∈ Set.range (higherInfinitesimals.ι (ZMod (p ^ n)) k) ↔
      (p : ZMod (p ^ n)) ^ (n ⌈/⌉ (k + 1)) ∣ a := by
  rw [← zmod_primePow_pow_eq_zero_iff_dvd hp hn (Nat.succ_pos k)]
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ coord_pow hmul hzero k z, exists_coord hmul hzero k a⟩

/-- A point of the target disk lies in the image of the actual order inclusion exactly when
its unchanged coordinate is divisible by the prime power at the source threshold. -/
theorem mem_range_orderInclusion_zmod_primePow_iff (hp : p.Prime) (hn : 0 < n)
    {k l : ℕ} (h : k ≤ l) (z : higherInfinitesimals (ZMod (p ^ n)) l) :
    z ∈ Set.range (orderInclusion (ZMod (p ^ n)) h) ↔
      (p : ZMod (p ^ n)) ^ (n ⌈/⌉ (k + 1)) ∣
        higherInfinitesimals.ι (ZMod (p ^ n)) l z := by
  rw [← mem_range_ι_zmod_primePow_iff hmul hzero hp hn]
  have hi := (mono_iff_injective (higherInfinitesimals.ι (ZMod (p ^ n)) l)).1 inferInstance
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (ConcreteCategory.congr_hom (orderInclusion_ι (ZMod (p ^ n)) h) y).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, hi ((ConcreteCategory.congr_hom (orderInclusion_ι (ZMod (p ^ n)) h) y).trans hy)⟩

omit hmul hzero in
private theorem threshold_le {k l : ℕ} (h : k ≤ l) :
    n ⌈/⌉ (l + 1) ≤ n ⌈/⌉ (k + 1) :=
  (ceilDiv_le_iff_le_mul (Nat.succ_pos l)).2
    (((ceilDiv_le_iff_le_mul (Nat.succ_pos k)).1 le_rfl).trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)))

/-- An order inclusion in a single prime-power residue ring is invertible exactly when
its source and target thresholds agree; otherwise the nonincreasing threshold drops. -/
theorem isIso_orderInclusion_zmod_primePow_iff (hp : p.Prime) (hn : 0 < n)
    {k l : ℕ} (h : k ≤ l) :
    IsIso (orderInclusion (ZMod (p ^ n)) h) ↔ n ⌈/⌉ (k + 1) = n ⌈/⌉ (l + 1) := by
  rw [isIso_iff_bijective]
  constructor
  · intro hs
    let t := n ⌈/⌉ (l + 1)
    let a : (ZMod (p ^ n)) := (p : ZMod (p ^ n)) ^ t
    have hz : a ^ (l + 1) = 0 :=
      (zmod_primePow_pow_eq_zero_iff_dvd hp hn (Nat.succ_pos l) a).2 dvd_rfl
    obtain ⟨z, hz⟩ := exists_coord hmul hzero l a hz
    obtain ⟨y, rfl⟩ := hs.2 z
    have hy : higherInfinitesimals.ι (ZMod (p ^ n)) k y = a :=
      (ConcreteCategory.congr_hom (orderInclusion_ι (ZMod (p ^ n)) h) y).symm.trans hz
    have hv := coord_pow hmul hzero k y
    rw [hy] at hv
    change ((p : ZMod (p ^ n)) ^ t) ^ (k + 1) = 0 at hv
    rw [← pow_mul, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hv
    exact le_antisymm ((ceilDiv_le_iff_le_mul (Nat.succ_pos k)).2 (by simpa [mul_comm] using hv))
      (threshold_le h)
  · intro he
    refine ⟨(mono_iff_injective _).1 inferInstance, fun z ↦ ?_⟩
    apply (mem_range_orderInclusion_zmod_primePow_iff hmul hzero hp hn h z).2
    rw [he]
    exact (zmod_primePow_pow_eq_zero_iff_dvd hp hn (Nat.succ_pos l) _).1
      (coord_pow hmul hzero l z)

/-- The native inclusion misses a point of the target exactly when the threshold drops. -/
theorem not_epi_orderInclusion_zmod_primePow_iff (hp : p.Prime) (hn : 0 < n)
    {k l : ℕ} (h : k ≤ l) :
    ¬ Epi (orderInclusion (ZMod (p ^ n)) h) ↔ n ⌈/⌉ (l + 1) < n ⌈/⌉ (k + 1) := by
  have he : Epi (orderInclusion (ZMod (p ^ n)) h) ↔ IsIso (orderInclusion (ZMod (p ^ n)) h) := by
    rw [epi_iff_surjective, isIso_iff_bijective]
    exact ⟨fun hs ↦ ⟨(mono_iff_injective _).1 inferInstance, hs⟩, fun hb ↦ hb.2⟩
  rw [he, isIso_orderInclusion_zmod_primePow_iff hmul hzero hp hn h]
  exact ⟨fun hne ↦ lt_of_le_of_ne (threshold_le h) (fun hEq ↦ hne hEq.symm),
    fun hlt hEq ↦ hlt.ne hEq.symm⟩

end TypeLoci

end CategoryTheory.higherInfinitesimals
