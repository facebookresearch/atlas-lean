/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicOddResolutionIso
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicEvenResolutionQuadraticCup
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Nonzero cyclic odd classes and a quadratic cup over ZMod 6

For the trivial ZMod 6 representation of C₂, the norm kills coefficient three and the
cyclic generator difference is zero. The actual odd quotient therefore has a nonzero class
of three. The canonical full-resolution quotient equivalence transports that class back to
a nonzero H³ class. A genuine one-cocycle has generator value three, and its quadratic cup
invariant evaluates to three through coefficient multiplication.
-/

open CategoryTheory groupCohomology MonoidalCategory
open scoped BigOperators TensorProduct

noncomputable section
set_option autoImplicit false

namespace CyclicOddZModSixTests

private abbrev R := ZMod 6
private abbrev G := Multiplicative (ZMod 2)
private abbrev A : Rep R G := Rep.trivial R G R
private def s : G := Multiplicative.ofAdd (1 : ZMod 2)
private lemma s_ne_one : s ≠ 1 := by decide
private def enumerate : Fin 2 ≃ G where
  toFun i := Multiplicative.ofAdd i
  invFun g := g.toAdd
  left_inv _ := rfl
  right_inv _ := rfl

private lemma generator : ∀ x : G, x ∈ Subgroup.zpowers s := by
  have h : ∀ x : G, x = 1 ∨ x = s := by decide
  intro x
  rcases h x with rfl | rfl
  · exact (Subgroup.zpowers s).one_mem
  · exact Subgroup.mem_zpowers s

private lemma generator_order : orderOf s = 2 := by
  apply (orderOf_eq_iff (by decide : 0 < 2)).2
  constructor
  · decide
  · intro m hm hm0
    have h : m = 1 := by omega
    subst m
    simpa only [pow_one] using s_ne_one

private lemma norm_value (a : R) : A.norm.asHom.hom a = 2 * a := by
  rw [Rep.norm_apply]
  change (∑ g : G, A.ρ g a) = 2 * a
  have h := enumerate.sum_comp (fun g : G => A.ρ g a)
  rw [Fin.sum_univ_two] at h
  change a + a = ∑ g : G, A.ρ g a at h
  rw [← h]
  exact (two_mul a).symm

private def killedThree : LinearMap.ker A.norm.asHom.hom.toLinearMap :=
  ⟨(3 : R), by
    rw [LinearMap.mem_ker]
    change A.norm.asHom.hom (3 : R) = 0
    rw [norm_value]
    decide⟩

private def quotientThree : cyclicOddQuotient A s := cyclicOddHomologyπ A s killedThree

private lemma quotient_nonzero : quotientThree ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := (cyclicOddHomologyπ_eq_zero_iff A s killedThree).1 h
  change a - a = (3 : R) at ha
  rw [sub_self] at ha
  exact (by decide : (0 : R) ≠ 3) ha

private abbrev comparison := cyclicExplicitH3QuotientLinearEquiv A s generator
private def oddClass : H3 A := comparison.symm quotientThree

example : comparison oddClass = quotientThree := comparison.apply_symm_apply quotientThree

example : oddClass ≠ 0 := by
  intro h
  have he := congrArg comparison h
  have hc : comparison oddClass = quotientThree := comparison.apply_symm_apply quotientThree
  have hz : comparison (0 : H3 A) = 0 := map_zero _
  exact quotient_nonzero (hc.symm.trans (he.trans hz))

private def character : cocycles₁ A :=
  ⟨fun g => if g = 1 then (0 : R) else 3, by
    rw [mem_cocycles₁_iff]
    decide⟩

example : character s = (3 : R) := by
  change (if s = 1 then (0 : R) else 3) = 3
  rw [if_neg s_ne_one]

example : (TensorProduct.lid R R)
    (cyclicTwoCocycleInvariant (A ⊗ A : Rep R G) s
      (cupCocycleOneOne A A character character)) = (3 : R) := by
  have h := cyclicTwoCocycleInvariant_cup_of_order_two A A s generator generator_order
    character character
  have he := congrArg (TensorProduct.lid R R) h
  exact he.trans (by
    change (3 : R) * 3 = 3
    decide)

end CyclicOddZModSixTests
