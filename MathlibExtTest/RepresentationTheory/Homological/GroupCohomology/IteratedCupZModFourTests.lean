/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCorestrictionIteratedCup
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProductLowDegree
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.LowDegreeMapRepresentative
meta import Mathlib.Tactic.Abel
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Ordered iterated cups over a ring with zero divisors

The order-two group has a trivial ZMod 4 coefficient action. Its character with value two
represents a proved nonzero H¹ class. The weight-one iterated cup uses the canonical
coefficient transport, and an internal zero entry annihilates the weight-two/three iterates.
The adjacent-cup cancellation and coefficient naturality laws are used on these actual
classes. No nonzero H³ outcome is assumed.

A separate `(C3)^3` fixture over ZMod 3 uses three independent coordinate characters.
Alternating bar-cycle evaluations vanish on every coboundary and descend to degree-two
and degree-three cohomology. Through the public tensor-power comparisons, the ordered
iterates evaluate to one, the reversed pair to minus one, and doubling all three
coefficients changes the detected value to two. The nonzero products, ordered comparison,
head-tail reassociation, and coefficient naturality all use these preformed classes.
-/

open CategoryTheory CategoryTheory.MonoidalCategory groupCohomology
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

namespace IteratedCupZModFourTests

private abbrev R := ZMod 4
private abbrev G := Multiplicative (ZMod 2)
private abbrev A : Rep R G := Rep.trivial R G R
private def s : G := Multiplicative.ofAdd (1 : ZMod 2)
private lemma s_ne_one : s ≠ 1 := by decide
private def raw (g : G) : R := if g = 1 then 0 else 2
private lemma raw_cocycle : ∀ g h : G, raw (g * h) = raw h + raw g := by decide

private def z : cocycles₁ A :=
  ⟨raw, (mem_cocycles₁_iff (A := A) raw).mpr (by
    intro g h
    change raw (g * h) = raw h + raw g
    exact raw_cocycle g h)⟩
private abbrev x : groupCohomology A 1 := H1π A z
private abbrev double : A ⟶ A := Rep.ofHom ⟨(2 : R) • LinearMap.id, fun _ => rfl⟩

private lemma z_value : z s = (2 : R) := by
  change raw s = 2
  simp only [raw, if_neg s_ne_one]

private lemma x_value : (H1IsoOfIsTrivial A).hom x (Additive.ofMul s) = (2 : R) :=
  (H1IsoOfIsTrivial_H1π_apply_apply (A := A) z (Additive.ofMul s)).trans z_value

example : (2 : R) ≠ 0 ∧ (2 : R) * 2 = 0 := by decide
example : z s = (2 : R) := z_value
example : (H1IsoOfIsTrivial A).hom x (Additive.ofMul s) = (2 : R) := x_value

example : x ≠ 0 := by
  intro h
  have he := congrArg (fun y : groupCohomology A 1 =>
    (H1IsoOfIsTrivial A).hom y (Additive.ofMul s)) h
  rw [x_value, map_zero] at he
  exact (by decide : (2 : R) ≠ 0) he

example : iteratedCupClassSucc A 0 (fun _ : Fin 1 => x) =
    (map (MonoidHom.id G) (TensorPower.tensorPowObjOneIso A).inv 1).hom x :=
  iteratedCupClassSucc_zero A (fun _ => x)

example : iteratedCupClassSucc A 1 ![x, 0] = 0 := by
  exact (iteratedCupMultilinearSucc A 1).map_coord_zero (1 : Fin 2) rfl

example : iteratedCupClassSucc A 2 ![x, 0, x] = 0 := by
  apply iteratedCupClassSucc_eq_zero_of_adjacent_cup A 2 ![x, 0, x] 0 (by decide)
  simp

example : (map (MonoidHom.id G) (TensorPower.tensorPowMap double 1) 1).hom
      (iteratedCupClassSucc A 0 (fun _ : Fin 1 => x)) =
    iteratedCupClassSucc A 0 (fun _ : Fin 1 => (map (MonoidHom.id G) double 1).hom x) :=
  iteratedCupClassSucc_naturality double 0 (fun _ => x)

end IteratedCupZModFourTests


namespace IteratedCupIndependentCharactersTests

open scoped BigOperators

private abbrev R := ZMod 3
private abbrev G := Multiplicative (Fin 3 → R)
private abbrev A : Rep R G := Rep.trivial R G R
private abbrev T₂ : Rep R G := A ⊗ A
private abbrev T₃ : Rep R G := A ⊗ (A ⊗ A)

private def character (i : Fin 3) : cocycles₁ A :=
  ⟨fun g => g.toAdd i, (mem_cocycles₁_iff _).2 (fun g h => by
    change g.toAdd i + h.toAdd i = h.toAdd i + g.toAdd i
    exact add_comm _ _)⟩

private def generator (i : Fin 3) : G := Multiplicative.ofAdd (Pi.single i 1)
private abbrev e₀ : G := generator 0
private abbrev e₁ : G := generator 1
private abbrev e₂ : G := generator 2
private abbrev x (i : Fin 3) : groupCohomology A 1 := H1π A (character i)

private def coordinateTwo : T₂ →ₗ[R] R := (TensorProduct.lid R R).toLinearMap
private def coordinateThree : T₃ →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map LinearMap.id (TensorProduct.lid R R).toLinearMap)

private lemma actionTwo (g : G) (z : T₂) : T₂.ρ g z = z := by
  change TensorProduct.map (LinearMap.id : R →ₗ[R] R) LinearMap.id z = z
  rw [TensorProduct.map_id]
  rfl

private lemma actionThree (g : G) (z : T₃) : T₃.ρ g z = z := by
  change TensorProduct.map (LinearMap.id : R →ₗ[R] R)
    (TensorProduct.map (LinearMap.id : R →ₗ[R] R) LinearMap.id) z = z
  rw [TensorProduct.map_id, TensorProduct.map_id]
  rfl

private def rawTwoEvaluation : (G × G → T₂) →ₗ[R] R :=
  coordinateTwo.comp (LinearMap.proj (e₀, e₁) - LinearMap.proj (e₁, e₀))

private def rawThreeEvaluation : (G × G × G → T₃) →ₗ[R] R :=
  coordinateThree.comp
    (LinearMap.proj (e₀, e₁, e₂) - LinearMap.proj (e₀, e₂, e₁) -
      LinearMap.proj (e₁, e₀, e₂) + LinearMap.proj (e₁, e₂, e₀) +
      LinearMap.proj (e₂, e₀, e₁) - LinearMap.proj (e₂, e₁, e₀))

private lemma twoEvaluation_boundary (f : G → T₂) :
    rawTwoEvaluation (d₁₂ T₂ f) = 0 := by
  have hs : d₁₂ T₂ f (e₀, e₁) = d₁₂ T₂ f (e₁, e₀) := by
    change T₂.ρ e₀ (f e₁) - f (e₀ * e₁) + f e₀ =
      T₂.ρ e₁ (f e₀) - f (e₁ * e₀) + f e₁
    rw [actionTwo, actionTwo, mul_comm e₀ e₁]
    abel
  change coordinateTwo (d₁₂ T₂ f (e₀, e₁) - d₁₂ T₂ f (e₁, e₀)) = 0
  rw [hs, sub_self, coordinateTwo.map_zero]

private lemma threeEvaluation_boundary (f : G × G → T₃) :
    rawThreeEvaluation (d₂₃ T₃ f) = 0 := by
  have hv :
      d₂₃ T₃ f (e₀, e₁, e₂) - d₂₃ T₃ f (e₀, e₂, e₁) -
        d₂₃ T₃ f (e₁, e₀, e₂) + d₂₃ T₃ f (e₁, e₂, e₀) +
        d₂₃ T₃ f (e₂, e₀, e₁) - d₂₃ T₃ f (e₂, e₁, e₀) = 0 := by
    change
      (T₃.ρ e₀ (f (e₁, e₂)) - f (e₀ * e₁, e₂) +
        f (e₀, e₁ * e₂) - f (e₀, e₁)) -
      (T₃.ρ e₀ (f (e₂, e₁)) - f (e₀ * e₂, e₁) +
        f (e₀, e₂ * e₁) - f (e₀, e₂)) -
      (T₃.ρ e₁ (f (e₀, e₂)) - f (e₁ * e₀, e₂) +
        f (e₁, e₀ * e₂) - f (e₁, e₀)) +
      (T₃.ρ e₁ (f (e₂, e₀)) - f (e₁ * e₂, e₀) +
        f (e₁, e₂ * e₀) - f (e₁, e₂)) +
      (T₃.ρ e₂ (f (e₀, e₁)) - f (e₂ * e₀, e₁) +
        f (e₂, e₀ * e₁) - f (e₂, e₀)) -
      (T₃.ρ e₂ (f (e₁, e₀)) - f (e₂ * e₁, e₀) +
        f (e₂, e₁ * e₀) - f (e₂, e₁)) = 0
    simp only [actionThree]
    simp only [mul_comm]
    abel
  change coordinateThree
    (d₂₃ T₃ f (e₀, e₁, e₂) - d₂₃ T₃ f (e₀, e₂, e₁) -
      d₂₃ T₃ f (e₁, e₀, e₂) + d₂₃ T₃ f (e₁, e₂, e₀) +
      d₂₃ T₃ f (e₂, e₀, e₁) - d₂₃ T₃ f (e₂, e₁, e₀)) = 0
  rw [hv, coordinateThree.map_zero]

private def twoCycleEvaluation : cocycles₂ T₂ →ₗ[R] R :=
  rawTwoEvaluation.comp (Submodule.subtype _)
private def threeCycleEvaluation : cocycles₃ T₃ →ₗ[R] R :=
  rawThreeEvaluation.comp (Submodule.subtype _)

-- These maps descend evaluation on alternating bar cycles to actual cohomology.
private def detectTwo : groupCohomology T₂ 2 →ₗ[R] R :=
  (H2π T₂).hom.liftOfSurjective ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    ⟨twoCycleEvaluation, fun z hz => by
      rw [LinearMap.mem_ker] at hz ⊢
      obtain ⟨f, hf⟩ := (H2π_eq_zero_iff z).1 hz
      change rawTwoEvaluation (z : G × G → T₂) = 0
      rw [← hf]
      exact twoEvaluation_boundary f⟩

private def detectThree : groupCohomology T₃ 3 →ₗ[R] R :=
  (H3π T₃).hom.liftOfSurjective ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    ⟨threeCycleEvaluation, fun z hz => by
      rw [LinearMap.mem_ker] at hz ⊢
      obtain ⟨f, hf⟩ := (H3π_eq_zero_iff z).1 hz
      change rawThreeEvaluation (z : G × G × G → T₃) = 0
      rw [← hf]
      exact threeEvaluation_boundary f⟩

private lemma detectTwo_π (z : cocycles₂ T₂) :
    detectTwo (H2π T₂ z) = twoCycleEvaluation z :=
  LinearMap.equivOfSurjective_apply _ _
private lemma detectThree_π (z : cocycles₃ T₃) :
    detectThree (H3π T₃ z) = threeCycleEvaluation z :=
  LinearMap.equivOfSurjective_apply _ _

private def pairCocycle (i j : Fin 3) : cocycles₂ T₂ :=
  cupCocycleOneOne A A (character i) (character j)
private def tripleCocycle (i j k : Fin 3) : cocycles₃ T₃ :=
  cupCocycleOneTwo A T₂ (character i) (pairCocycle j k)

private lemma pair_value : detectTwo (H2π T₂ (pairCocycle 0 1)) = 1 := by
  rw [detectTwo_π]
  change coordinateTwo (pairCocycle 0 1 (e₀, e₁) - pairCocycle 0 1 (e₁, e₀)) = 1
  change (TensorProduct.lid R R) ((1 : R) ⊗ₜ[R] (1 : R) - 0 ⊗ₜ[R] 0) = 1
  simp [smul_eq_mul]

private lemma pair_reverse_value : detectTwo (H2π T₂ (pairCocycle 1 0)) = -1 := by
  rw [detectTwo_π]
  change (TensorProduct.lid R R) ((0 : R) ⊗ₜ[R] (0 : R) - 1 ⊗ₜ[R] 1) = -1
  simp [smul_eq_mul]

private lemma triple_value : detectThree (H3π T₃ (tripleCocycle 0 1 2)) = 1 := by
  rw [detectThree_π]
  change coordinateThree
    (tripleCocycle 0 1 2 (e₀, e₁, e₂) - tripleCocycle 0 1 2 (e₀, e₂, e₁) -
      tripleCocycle 0 1 2 (e₁, e₀, e₂) + tripleCocycle 0 1 2 (e₁, e₂, e₀) +
      tripleCocycle 0 1 2 (e₂, e₀, e₁) - tripleCocycle 0 1 2 (e₂, e₁, e₀)) = 1
  simp only [tripleCocycle, cupCocycleOneTwo_apply, actionTwo, pairCocycle,
    cupCocycleOneOne_apply]
  change coordinateThree
    ((1 : R) ⊗ₜ[R] (1 ⊗ₜ[R] 1) - 1 ⊗ₜ[R] (0 ⊗ₜ[R] 0) -
      0 ⊗ₜ[R] (0 ⊗ₜ[R] 1) + 0 ⊗ₜ[R] (0 ⊗ₜ[R] 0) +
      0 ⊗ₜ[R] (0 ⊗ₜ[R] 0) - 0 ⊗ₜ[R] (1 ⊗ₜ[R] 0)) = 1
  simp [coordinateThree, smul_eq_mul]

private def iterateTwo (i j : Fin 3) := iteratedCupClassSucc A 1 ![x i, x j]
private def iterateThree (i j k : Fin 3) := iteratedCupClassSucc A 2 ![x i, x j, x k]

private def compareTwo : groupCohomology (TensorPower.tensorPowObj A 2) 2 →ₗ[R]
    groupCohomology T₂ 2 :=
  (map (MonoidHom.id G) (TensorPower.tensorPowObjTwoIso A).hom 2).hom
private def compareThree : groupCohomology (TensorPower.tensorPowObj A 3) 3 →ₗ[R]
    groupCohomology T₃ 3 :=
  (map (MonoidHom.id G) (TensorPower.tensorPowObjThreeRightIso A).inv 3).hom

private lemma compare_two (i j : Fin 3) :
    compareTwo (iterateTwo i j) = H2π T₂ (pairCocycle i j) := by
  unfold compareTwo iterateTwo
  rw [iteratedCupClassSucc_weightTwo, ← ConcreteCategory.comp_apply, ← map_id_comp,
    Iso.inv_hom_id, map_id, ModuleCat.id_apply]
  exact (cup_one_one_apply G R A A (x i) (x j)).trans
    (cupOneOne_H1π_H1π A A (character i) (character j))

private lemma compare_three (i j k : Fin 3) :
    compareThree (iterateThree i j k) = H3π T₃ (tripleCocycle i j k) := by
  unfold compareThree iterateThree
  rw [iteratedCupClassSucc_weightThree, ← ConcreteCategory.comp_apply, ← map_id_comp,
    Iso.hom_inv_id, map_id, ModuleCat.id_apply]
  rw [cup_one_one_apply, cupOneOne_H1π_H1π, cup_one_two_apply, cupOneTwo_H1π_H2π]
  rfl

private lemma iterate_two_value : detectTwo (compareTwo (iterateTwo 0 1)) = 1 := by
  rw [compare_two]
  exact pair_value

private lemma iterate_three_value : detectThree (compareThree (iterateThree 0 1 2)) = 1 := by
  rw [compare_three]
  exact triple_value

private lemma iterate_two_nonzero : iterateTwo 0 1 ≠ 0 := by
  intro hz
  have hc := iterate_two_value
  rw [hz, compareTwo.map_zero, detectTwo.map_zero] at hc
  exact one_ne_zero hc.symm

private lemma iterate_three_nonzero : iterateThree 0 1 2 ≠ 0 := by
  intro hz
  have hc := iterate_three_value
  rw [hz, compareThree.map_zero, detectThree.map_zero] at hc
  exact one_ne_zero hc.symm

example : detectTwo (compareTwo (iterateTwo 0 1)) = 1 := iterate_two_value

example : detectTwo (compareTwo (iterateTwo 1 0)) = -1 := by
  rw [compare_two]
  exact pair_reverse_value

example : iterateTwo 0 1 ≠ 0 := iterate_two_nonzero

example : iterateTwo 0 1 ≠ iterateTwo 1 0 := by
  intro he
  have h := congrArg (fun z => detectTwo (compareTwo z)) he
  rw [iterate_two_value, compare_two, pair_reverse_value] at h
  exact (by decide : (1 : R) ≠ -1) h

example : detectThree (compareThree (iterateThree 0 1 2)) = 1 := iterate_three_value

example : iterateThree 0 1 2 ≠ 0 := iterate_three_nonzero

example : (map (MonoidHom.id G) (TensorPower.tensorPowObjHeadTailIso A 1).hom 3).hom
    (iterateThree 0 1 2) =
      cupOneAny A (TensorPower.tensorPowObj A 2) 2
        (x 0 ⊗ₜ[R] iteratedCupClassSucc A 1 ![x 1, x 2]) := by
  exact iteratedCupClassSucc_headTail A 1 ![x 0, x 1, x 2]

private def double : A ⟶ A := Rep.ofHom ⟨(2 : R) • LinearMap.id, fun _ => rfl⟩

private lemma doubled_character (i : Fin 3) :
    mapCocycles₁ (MonoidHom.id G) double (character i) = (2 : R) • character i := by
  apply cocycles₁_ext
  intro g
  have h := congrFun (coe_mapCocycles₁ (MonoidHom.id G) double (character i)) g
  change mapCocycles₁ (MonoidHom.id G) double (character i) g =
    double.hom (character i g) at h
  exact h.trans (by rfl)

private lemma doubled_class (i : Fin 3) :
    (map (MonoidHom.id G) double 1).hom (x i) = (2 : R) • x i := by
  change map (MonoidHom.id G) double 1 (H1π A (character i)) = _
  rw [map_H1π, doubled_character]
  exact (H1π A).hom.map_smul (2 : R) (character i)

private lemma doubled_iterate :
    (map (MonoidHom.id G) (TensorPower.tensorPowMap double 3) 3).hom
      (iterateThree 0 1 2) = (2 : R) • iterateThree 0 1 2 := by
  have hn := iteratedCupClassSucc_naturality double 2 ![x 0, x 1, x 2]
  have hi :
      (fun i : Fin 3 => (map (MonoidHom.id G) double 1).hom (![x 0, x 1, x 2] i)) =
        (fun i : Fin 3 => (2 : R) • (![x 0, x 1, x 2] i)) := by
    funext i
    fin_cases i
    · exact doubled_class 0
    · exact doubled_class 1
    · exact doubled_class 2
  rw [hi] at hn
  have hs := (iteratedCupMultilinearSucc A 2).map_smul_univ
    (fun _ : Fin 3 => (2 : R)) ![x 0, x 1, x 2]
  change iteratedCupClassSucc A 2 (fun i : Fin 3 => (2 : R) • (![x 0, x 1, x 2] i)) =
    (∏ _ : Fin 3, (2 : R)) • iterateThree 0 1 2 at hs
  have hp : (∏ _ : Fin 3, (2 : R)) = 2 := by norm_num [Fin.prod_univ_succ]
  rw [hp] at hs
  exact hn.trans hs

example : (map (MonoidHom.id G) (TensorPower.tensorPowMap double 3) 3).hom
    (iterateThree 0 1 2) =
      iteratedCupClassSucc A 2
        (fun i : Fin 3 => (map (MonoidHom.id G) double 1).hom (![x 0, x 1, x 2] i)) :=
  iteratedCupClassSucc_naturality double 2 ![x 0, x 1, x 2]


example : detectThree (compareThree
    ((map (MonoidHom.id G) (TensorPower.tensorPowMap double 3) 3).hom
      (iterateThree 0 1 2))) = 2 := by
  rw [doubled_iterate, compareThree.map_smul, detectThree.map_smul, iterate_three_value]
  simp [smul_eq_mul]

example : (map (MonoidHom.id G) (TensorPower.tensorPowMap double 3) 3).hom
    (iterateThree 0 1 2) ≠ iterateThree 0 1 2 := by
  intro he
  have h := congrArg (fun z => detectThree (compareThree z)) he
  rw [doubled_iterate, compareThree.map_smul, detectThree.map_smul, iterate_three_value] at h
  have hv : (2 : R) = 1 := by simpa [smul_eq_mul] using h
  exact (by decide : (2 : R) ≠ 1) hv

end IteratedCupIndependentCharactersTests
