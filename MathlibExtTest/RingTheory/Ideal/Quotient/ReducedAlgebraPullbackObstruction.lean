/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Prod
import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraPullbackObstruction

/-!
# Consumer tests for two-sided pullback correction

In a product of two dual-number algebras, one leg supplies only the first nilpotent
coordinate and the other supplies only the second. Their contributions together lift
all discrepancies, although neither leg alone lifts all target nilpotents.
-/

open CategoryTheory CommAlgCat

private abbrev D := DualNumber ℤ
private abbrev Left := CommAlgCat.of ℤ (D × ℤ)
private abbrev Right := CommAlgCat.of ℤ (ℤ × D)
private abbrev Target := CommAlgCat.of ℤ (D × D)

private def f : Left ⟶ Target := ofHom ((AlgHom.id ℤ D).prodMap (Algebra.ofId ℤ D))
private def g : Right ⟶ Target := ofHom ((Algebra.ofId ℤ D).prodMap (AlgHom.id ℤ D))

private abbrev P := CommAlgCat.of ℤ (AlgHom.pullback f.hom g.hom)
private abbrev Q := CommAlgCat.of ℤ (AlgHom.pullback (reductionMap f).hom (reductionMap g).hom)

private def eps : D := DualNumber.eps
private def leftRep : Left := (1 + eps, 2)
private def rightRep : Right := (1, 2 + eps)
private def leftChange : Left := (eps, 0)
private def rightChange : Right := (0, -eps)
private def leftPlain : Left := (1, 2)
private def rightPlain : Right := (1, 2)

private theorem eps_nil : IsNilpotent eps := ⟨2, DualNumber.eps_pow_two⟩

private theorem eps_nonzero : eps ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

private theorem nil_left (x : D) (hx : IsNilpotent x) : IsNilpotent ((x, 0) : Left) := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨n + 1, Prod.ext ?_ ?_⟩
  · change x ^ (n + 1) = 0
    rw [pow_succ, hn, zero_mul]
  · change (0 : ℤ) ^ (n + 1) = 0
    rw [pow_succ, mul_zero]

private theorem nil_right (x : D) (hx : IsNilpotent x) : IsNilpotent ((0, x) : Right) := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨n + 1, Prod.ext ?_ ?_⟩
  · change (0 : ℤ) ^ (n + 1) = 0
    rw [pow_succ, mul_zero]
  · change x ^ (n + 1) = 0
    rw [pow_succ, hn, zero_mul]

private theorem discrepancy : f leftRep - g rightRep = ((eps, -eps) : Target) := by
  apply Prod.ext
  · change (1 + eps) - 1 = eps
    rw [add_sub_cancel_left]
  · change 2 - (2 + eps) = -eps
    rw [sub_add_cancel_left]

private theorem twoCorrections : f leftChange + g rightChange = f leftRep - g rightRep := by
  rw [discrepancy]
  apply Prod.ext
  · change eps + 0 = eps
    exact add_zero _
  · change 0 + -eps = -eps
    exact zero_add _

example : leftChange ≠ 0 ∧ rightChange ≠ 0 := by
  constructor
  · intro h
    exact eps_nonzero (congrArg Prod.fst h)
  · intro h
    exact eps_nonzero (neg_eq_zero.mp (congrArg Prod.snd h))

private theorem discrepancy_nil : IsNilpotent (f leftRep - g rightRep) := by
  rw [discrepancy]
  refine ⟨2, Prod.ext ?_ ?_⟩
  · exact DualNumber.eps_pow_two
  · change (-eps) ^ 2 = 0
    rw [neg_sq]
    exact DualNumber.eps_pow_two

example : f leftRep - g rightRep ∉ Set.range f ∧ f leftRep - g rightRep ∉ Set.range g := by
  rw [discrepancy]
  constructor
  · rintro ⟨d, hd⟩
    have hs := congrArg (fun x : Target ↦ x.2.snd) hd
    change (0 : ℤ) = -1 at hs
    exact (by decide : (0 : ℤ) ≠ -1) hs
  · rintro ⟨e, he⟩
    have hs := congrArg (fun x : Target ↦ x.1.snd) he
    change (0 : ℤ) = 1 at hs
    exact zero_ne_one hs

private def sample : Q := ⟨(Ideal.Quotient.mk (nilradical Left) leftRep,
    Ideal.Quotient.mk (nilradical Right) rightRep), by
  change Ideal.Quotient.mk (nilradical Target) (f leftRep) =
    Ideal.Quotient.mk (nilradical Target) (g rightRep)
  exact Ideal.Quotient.eq.mpr (mem_nilradical.mpr discrepancy_nil)⟩

private def corrected : P := ⟨(leftPlain, rightPlain), rfl⟩

private theorem corrected_maps_to_sample :
    reductionPullbackComparison f g (Ideal.Quotient.mk (nilradical P) corrected) = sample := by
  have hpair : pullbackCorrectedPair f g leftRep leftChange rightRep rightChange twoCorrections =
      corrected := by
    apply Subtype.ext
    change ((1 + eps - eps, (2 : ℤ) - 0), ((1 : ℤ) + 0, 2 + eps + -eps)) =
      (((1 : D), (2 : ℤ)), ((1 : ℤ), (2 : D)))
    rw [add_sub_cancel_right, sub_zero, add_zero, add_neg_cancel_right]
  have h := reductionPullbackComparison_mk_correctedPair f g leftRep leftChange
    rightRep rightChange (nil_left eps eps_nil) (nil_right (-eps) eps_nil.neg) twoCorrections
  rw [hpair] at h
  exact Subtype.ext h

example : f leftRep - g rightRep ∈ pullbackNilpotentImageSum f g := by
  have h := congrArg Subtype.val corrected_maps_to_sample
  rw [reductionPullbackComparison_mk] at h
  have hl : Ideal.Quotient.mk (nilradical Left) leftRep =
      Ideal.Quotient.mk (nilradical Left) leftPlain := (congrArg Prod.fst h).symm
  have hr : Ideal.Quotient.mk (nilradical Right) rightRep =
      Ideal.Quotient.mk (nilradical Right) rightPlain := (congrArg Prod.snd h).symm
  apply (pullbackDiscrepancy_mem_iff_of_mk_eq f g leftRep leftPlain rightRep rightPlain hl hr).2
  have hplain : f leftPlain = g rightPlain := corrected.property
  rw [hplain, sub_self]
  exact (pullbackNilpotentImageSum f g).zero_mem

example : sample ∈ Set.range (reductionPullbackComparison f g) :=
  (mem_range_reductionPullbackComparison_iff f g sample leftRep rightRep rfl).2
    ((mem_pullbackNilpotentImageSum_iff f g _).2
      ⟨leftChange, nil_left eps eps_nil, rightChange, nil_right (-eps) eps_nil.neg, twoCorrections⟩)

example : Function.Surjective (reductionPullbackComparison f g) := by
  apply (reductionPullbackComparison_surjective_iff_discrepancy f g).2
  intro a b h
  let c : Target := f a - g b
  change IsNilpotent c at h
  obtain ⟨n, hn⟩ := h
  have h₁ : IsNilpotent c.1 := ⟨n, congrArg Prod.fst hn⟩
  have h₂ : IsNilpotent c.2 := ⟨n, congrArg Prod.snd hn⟩
  refine (mem_pullbackNilpotentImageSum_iff f g _).2
    ⟨(c.1, 0), nil_left _ h₁, (0, c.2), nil_right _ h₂, ?_⟩
  change f ((c.1, 0) : Left) + g ((0, c.2) : Right) = c
  apply Prod.ext
  · change c.1 + 0 = c.1
    exact add_zero _
  · change 0 + c.2 = c.2
    exact zero_add _
