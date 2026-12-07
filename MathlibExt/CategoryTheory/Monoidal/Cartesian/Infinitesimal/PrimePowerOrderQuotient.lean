/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderIdeal
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cyclic quotients of prime-power order ideals

In a fixed ring `ZMod (p^n)`, quotienting the principal ideal at a larger order by the ideal
at a smaller order gives a cyclic additive group. Its distinguished generator is the class of
the literal generator of the larger ideal.
-/

@[expose] public noncomputable section

namespace CategoryTheory.higherInfinitesimals

/-- The smaller order ideal, viewed as an additive subgroup of the larger order ideal. -/
abbrev primePowerOrderSubgroup (p n k l : ℕ) : AddSubgroup (primePowerOrderIdeal p n l) :=
  (primePowerOrderIdeal p n k).toAddSubgroup.addSubgroupOf
    (primePowerOrderIdeal p n l).toAddSubgroup

/-- The native additive quotient for an order inclusion, in a fixed prime-power ring. -/
abbrev PrimePowerOrderQuotient (p n k l : ℕ) :=
  (primePowerOrderIdeal p n l) ⧸ primePowerOrderSubgroup p n k l

/-- The distinguished generator of the larger order ideal. -/
def primePowerOrderGenerator (p n l : ℕ) : primePowerOrderIdeal p n l :=
  ⟨(p : ZMod (p ^ n)) ^ (n ⌈/⌉ (l + 1)), Ideal.mem_span_singleton_self _⟩

private theorem threshold_le (n : ℕ) {k l : ℕ} (h : k ≤ l) :
    n ⌈/⌉ (l + 1) ≤ n ⌈/⌉ (k + 1) :=
  (ceilDiv_le_iff_le_mul (Nat.succ_pos l)).2
    (((ceilDiv_le_iff_le_mul (Nat.succ_pos k)).1 le_rfl).trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)))

private theorem threshold_le_n (n k : ℕ) : n ⌈/⌉ (k + 1) ≤ n :=
  (ceilDiv_le_iff_le_mul (Nat.succ_pos k)).2
    (by simpa using Nat.mul_le_mul_right n (Nat.succ_le_succ (Nat.zero_le k)))

/-- For `k ≤ l`, the subgroup being quotiented out is exactly the range of the actual
additive inclusion of the order-`k` ideal into the order-`l` ideal. -/
theorem primePowerOrderSubgroup_eq_range (p n : ℕ) {k l : ℕ} (h : k ≤ l) :
    primePowerOrderSubgroup p n k l =
      (Submodule.inclusion (primePowerOrderIdeal_mono p n h)).toAddMonoidHom.range := by
  ext x
  change x.val ∈ primePowerOrderIdeal p n k ↔
    ∃ y : primePowerOrderIdeal p n k, Submodule.inclusion (primePowerOrderIdeal_mono p n h) y = x
  exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩, fun ⟨y, hy⟩ ↦ by
    rw [← hy]
    exact y.property⟩

/-- The relative quotient has cardinality given by the difference of the ideal thresholds. -/
theorem card_primePowerOrderQuotient {p n k l : ℕ} (hp : p.Prime) (h : k ≤ l) :
    Nat.card (PrimePowerOrderQuotient p n k l) = p ^ (n ⌈/⌉ (k + 1) - n ⌈/⌉ (l + 1)) := by
  let a := n ⌈/⌉ (k + 1)
  let b := n ⌈/⌉ (l + 1)
  have hba : b ≤ a := threshold_le n h
  have han : a ≤ n := threshold_le_n n k
  have he : (primePowerOrderIdeal p n k).toAddSubgroup ≤
      (primePowerOrderIdeal p n l).toAddSubgroup := primePowerOrderIdeal_mono p n h
  have hs : Nat.card (primePowerOrderSubgroup p n k l) =
      Nat.card (primePowerOrderIdeal p n k) :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe he).toEquiv
  have hc := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (primePowerOrderSubgroup p n k l)
  rw [hs, card_primePowerOrderIdeal hp, card_primePowerOrderIdeal hp] at hc
  change p ^ (n - b) = Nat.card (PrimePowerOrderQuotient p n k l) * p ^ (n - a) at hc
  have hsub : n - b = (a - b) + (n - a) := by omega
  rw [hsub, pow_add] at hc
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hc.symm

/-- Every class is an integer multiple of the class of the larger ideal generator. -/
theorem primePowerOrderQuotient_mem_zmultiples_generator {p n k l : ℕ} (hp : p.Prime)
    (x : PrimePowerOrderQuotient p n k l) :
    x ∈ AddSubgroup.zmultiples
      (QuotientAddGroup.mk' (primePowerOrderSubgroup p n k l)
        (primePowerOrderGenerator p n l) : PrimePowerOrderQuotient p n k l) := by
  let _ : NeZero (p ^ n) := ⟨(pow_pos hp.pos _).ne'⟩
  let q := QuotientAddGroup.mk' (primePowerOrderSubgroup p n k l)
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (primePowerOrderSubgroup p n k l) x
  have hy := y.property
  change y.val ∈ Ideal.span {(p : ZMod (p ^ n)) ^ (n ⌈/⌉ (l + 1))} at hy
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hy
  have hv : (c.val : ℤ) • primePowerOrderGenerator p n l = y := by
    apply Subtype.ext
    change (c.val : ℤ) • ((p : ZMod (p ^ n)) ^ (n ⌈/⌉ (l + 1))) = y.val
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact hc.symm
  exact AddSubgroup.mem_zmultiples_iff.mpr
    ⟨(c.val : ℤ), (map_zsmul q _ _).symm.trans (congrArg q hv)⟩

/-- The native relative quotient is cyclic of order `p` to the difference of the two ceiling
thresholds. The equivalence uses the class of the larger ideal's generator. -/
def primePowerOrderQuotientEquiv {p n k l : ℕ} (hp : p.Prime) (h : k ≤ l) :
    ZMod (p ^ (n ⌈/⌉ (k + 1) - n ⌈/⌉ (l + 1))) ≃+ PrimePowerOrderQuotient p n k l :=
  zmodAddEquivOfGenerator (primePowerOrderQuotient_mem_zmultiples_generator hp)
    (card_primePowerOrderQuotient hp h)

/-- An integer maps to the class of its integer multiple of the larger ideal's generator. -/
theorem primePowerOrderQuotientEquiv_intCast {p n k l : ℕ} (hp : p.Prime) (h : k ≤ l) (m : ℤ) :
    primePowerOrderQuotientEquiv (n := n) hp h m =
      QuotientAddGroup.mk' (primePowerOrderSubgroup p n k l)
        (m • primePowerOrderGenerator p n l) :=
  (zmodAddEquivOfGenerator_apply_intCast (primePowerOrderQuotient_mem_zmultiples_generator hp)
    (card_primePowerOrderQuotient hp h) m).trans
    (map_zsmul (QuotientAddGroup.mk' (primePowerOrderSubgroup p n k l)) _ _).symm

end CategoryTheory.higherInfinitesimals
