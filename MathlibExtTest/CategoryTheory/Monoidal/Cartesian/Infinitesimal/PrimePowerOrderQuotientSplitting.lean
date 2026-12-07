/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderQuotientSplitting

/-! In modulus 64, the order chain `0 ≤ 1 ≤ 5` reduces the marked modulus from 32 to 4.
A preimage of the target generator cannot be killed by four. -/

noncomputable section

open CategoryTheory.higherInfinitesimals

namespace PrimePowerOrderQuotientSplittingTest

private abbrev A := ZMod 64
private abbrev J (k : ℕ) := primePowerOrderIdeal 2 6 k
private abbrev Q (k m : ℕ) := PrimePowerOrderQuotient 2 6 k m
private abbrev cls (k m : ℕ) : J m →+ Q k m :=
  QuotientAddGroup.mk' (primePowerOrderSubgroup 2 6 k m)
private abbrev tr : Q 0 5 →+ Q 1 5 := primePowerOrderQuotientTransition (by decide : 0 ≤ 1)

private def two : J 5 := ⟨2, Ideal.mem_span_singleton.mpr ⟨1, by decide⟩⟩
private def six : J 5 := ⟨6, Ideal.mem_span_singleton.mpr ⟨3, by decide⟩⟩
private def four : J 3 := ⟨4, Ideal.mem_span_singleton.mpr ⟨1, by decide⟩⟩

example : tr (cls 0 5 two) = cls 1 5 two := rfl

private theorem targetTorsion : 4 • cls 1 5 two = 0 := by
  rw [← map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change (4 : ℕ) • (2 : A) ∈ J 1
  exact Ideal.mem_span_singleton.mpr ⟨1, by decide⟩

private theorem noTorsionLift (x : Q 0 5) (hx : tr x = cls 1 5 two) : 4 • x ≠ 0 := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (primePowerOrderSubgroup 2 6 0 5) x
  intro hz
  change 4 • cls 0 5 a = 0 at hz
  rw [← map_nsmul] at hz
  have hzero := (QuotientAddGroup.eq_zero_iff (4 • a)).mp hz
  change (4 : ℕ) • a.val ∈ J 0 at hzero
  have hbot : J 0 = ⊥ := by
    change Ideal.span ({(0 : A)} : Set A) = ⊥
    simp
  rw [hbot, Ideal.mem_bot] at hzero
  let r := ZMod.castHom (show 8 ∣ 64 by decide) (ZMod 8)
  let e := ZMod.finEquiv 64
  have killed : ∀ i : Fin 64, 4 • e i = 0 → r (e i) = 0 := by decide
  have ha := killed (e.symm a.val)
  rw [e.apply_symm_apply] at ha
  have ra := ha hzero
  change ((a : J 5) : Q 1 5) = ((two : J 5) : Q 1 5) at hx
  have hdiff := QuotientAddGroup.eq_iff_sub_mem.mp hx
  change a.val - (2 : A) ∈ J 1 at hdiff
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hdiff
  change a.val - (2 : A) = 8 * b at hb
  have hred := congrArg r hb
  rw [map_sub, map_mul, ra] at hred
  have r₂ : r (2 : A) = 2 := rfl
  have r₈ : r (8 : A) = 0 := rfl
  rw [r₂, r₈, zero_mul] at hred
  exact (by decide : (0 : ZMod 8) - 2 ≠ 0) hred

-- A hypothetical additive section would send the actual generator to four-torsion.
example : ¬ ∃ s : Q 1 5 →+ Q 0 5, Function.RightInverse s tr := by
  rintro ⟨s, hs⟩
  apply noTorsionLift (s (cls 1 5 two)) (hs _)
  rw [← map_nsmul, targetTorsion, map_zero]

private abbrev reverse : Q 3 5 →+ Q 2 5 :=
  primePowerOrderQuotientSectionOfDenominatorEq (by decide : 6 ⌈/⌉ (2 + 1) = 6 ⌈/⌉ (3 + 1))
private abbrev repeated : Q 2 5 →+ Q 3 5 := primePowerOrderQuotientTransition (by decide : 2 ≤ 3)

-- The reverse quotient map preserves the independently chosen nonzero residue class of six.
example : reverse (cls 3 5 six) = cls 2 5 six ∧
    repeated (reverse (cls 3 5 six)) = cls 3 5 six ∧ reverse (cls 3 5 six) ≠ 0 := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  change cls 2 5 six = 0 at h
  have he := (QuotientAddGroup.eq_zero_iff six).mp h
  change (6 : A) ∈ J 2 at he
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp he
  change (6 : A) = 4 * b at hb
  let r := ZMod.castHom (show 4 ∣ 64 by decide) (ZMod 4)
  have hr := congrArg r hb
  change r (6 : A) = r (4 * b) at hr
  rw [map_mul, show r (4 : A) = 0 from rfl, zero_mul] at hr
  exact (by decide : r (6 : A) ≠ 0) hr

private abbrev toTrivial : Q 0 3 →+ Q 2 3 :=
  primePowerOrderQuotientTransition (by decide : 0 ≤ 2)
private abbrev zeroSection : Q 2 3 →+ Q 0 3 := 0

-- At a repeated numerator threshold the actual target classes are all zero.
example : Function.RightInverse zeroSection toTrivial := by
  intro q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (primePowerOrderSubgroup 2 6 2 3) q
  rw [AddMonoidHom.zero_apply, map_zero]
  exact ((QuotientAddGroup.eq_zero_iff a).mpr a.property).symm

example : zeroSection (cls 2 3 four) = 0 ∧ toTrivial (cls 0 3 four) = cls 2 3 four ∧
    cls 0 3 four ≠ 0 := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have he := (QuotientAddGroup.eq_zero_iff four).mp h
  change (4 : A) ∈ J 0 at he
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp he
  change (4 : A) = 0 * b at hb
  rw [zero_mul] at hb
  exact (by decide : (4 : A) ≠ 0) hb

example : Function.RightInverse reverse repeated :=
  primePowerOrderQuotientSectionOfDenominatorEq_rightInverse (by decide : 2 ≤ 3) (by decide)

example : ∃ s : Q 2 3 →+ Q 0 3, Function.RightInverse s toTrivial :=
  (primePowerOrderQuotientTransition_splits_iff Nat.prime_two (by decide : 0 ≤ 2)
    (by decide : 2 ≤ 3)).mpr (Or.inr (by decide))

end PrimePowerOrderQuotientSplittingTest
