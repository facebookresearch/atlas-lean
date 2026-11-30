/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProduct
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProductLowDegree
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProductNaturality
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupOneOneFunctoriality
import Mathlib.Algebra.Group.TypeTags.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Nonzero cup products of coordinate characters

The two coordinate characters of the additive square of a commutative ring are one-cocycles
for its trivial representation. Their cup has value one tensor one on the ordered basis
pair and zero on the reversed pair. Every two-coboundary has equal values on these commuting
elements, so the cup class is nonzero whenever the ring is nontrivial. The integer instance
is a positive-degree cohomology product over a ring. The general graded cup agrees on the
represented classes and is nonzero. A nonidentity integer group map doubles the public cup
class and its ordered value; the reversed value remains zero.
-/

open CategoryTheory MonoidalCategory groupCohomology
open scoped TensorProduct

noncomputable section
set_option autoImplicit false

namespace CupOneOneNonzeroTests

universe u

section General

variable (R : Type u) [CommRing R]

private abbrev G := Multiplicative (R × R)
private abbrev A : Rep R (G R) := Rep.trivial R (G R) R
private abbrev T : Rep R (G R) := A R ⊗ A R

private def first : cocycles₁ (A R) :=
  ⟨fun g => g.toAdd.1, (mem_cocycles₁_iff _).2 (fun g h => by
    change (g.toAdd + h.toAdd).1 = h.toAdd.1 + g.toAdd.1
    exact add_comm _ _)⟩

private def second : cocycles₁ (A R) :=
  ⟨fun g => g.toAdd.2, (mem_cocycles₁_iff _).2 (fun g h => by
    change (g.toAdd + h.toAdd).2 = h.toAdd.2 + g.toAdd.2
    exact add_comm _ _)⟩

private def e₁ : G R := Multiplicative.ofAdd (1, 0)
private def e₂ : G R := Multiplicative.ofAdd (0, 1)

private def tensorCoordinate : T R →ₗ[R] R := (TensorProduct.lid R R).toLinearMap

private lemma tensor_action (g : G R) (z : T R) : (T R).ρ g z = z := by
  change TensorProduct.map (LinearMap.id : R →ₗ[R] R) LinearMap.id z = z
  rw [TensorProduct.map_id]
  rfl

private def cross : cocycles₂ (T R) := cupCocycleOneOne (A R) (A R) (first R) (second R)

private lemma cross_forward : tensorCoordinate R (cross R (e₁ R, e₂ R)) = 1 := by
  change (TensorProduct.lid R R) ((1 : R) ⊗ₜ[R] (1 : R)) = 1
  simp [smul_eq_mul]

private lemma cross_reverse : tensorCoordinate R (cross R (e₂ R, e₁ R)) = 0 := by
  change (TensorProduct.lid R R) ((0 : R) ⊗ₜ[R] (0 : R)) = 0
  simp

private lemma boundary_symmetric (f : G R → T R) (g h : G R) :
    d₁₂ (T R) f (g, h) = d₁₂ (T R) f (h, g) := by
  change (T R).ρ g (f h) - f (g * h) + f g =
    (T R).ρ h (f g) - f (h * g) + f h
  rw [tensor_action, tensor_action, mul_comm g h]
  abel

private theorem cross_class_nonzero [Nontrivial R] : H2π (T R) (cross R) ≠ 0 := by
  intro hz
  obtain ⟨f, hf⟩ := (H2π_eq_zero_iff (cross R)).1 hz
  have hfwd := congrFun hf (e₁ R, e₂ R)
  have hrev := congrFun hf (e₂ R, e₁ R)
  have heq : cross R (e₁ R, e₂ R) = cross R (e₂ R, e₁ R) :=
    hfwd.symm.trans ((boundary_symmetric R f (e₁ R) (e₂ R)).trans hrev)
  have hc := congrArg (tensorCoordinate R) heq
  rw [cross_forward, cross_reverse] at hc
  exact one_ne_zero hc

/-- The bilinear cohomology product is nonzero on the two coordinate classes. -/
example [Nontrivial R] :
    cupOneOne (A R) (A R) (H1π (A R) (first R)) (H1π (A R) (second R)) ≠ 0 := by
  rw [cupOneOne_H1π_H1π]
  exact cross_class_nonzero R

example [Nontrivial R] : H1π (A R) (first R) ≠ 0 := by
  intro hz
  have hcup := cross_class_nonzero R
  have hc := cupOneOne_H1π_H1π (A R) (A R) (first R) (second R)
  simp only [hz, map_zero, LinearMap.zero_apply] at hc
  exact hcup hc.symm

example [Nontrivial R] : H1π (A R) (second R) ≠ 0 := by
  intro hz
  have hcup := cross_class_nonzero R
  have hc := cupOneOne_H1π_H1π (A R) (A R) (first R) (second R)
  simp only [hz, map_zero, LinearMap.zero_apply] at hc
  exact hcup hc.symm

private def firstCochain : (inhomogeneousCochains (A R)).X 1 := fun g => (g 0).toAdd.1
private def secondCochain : (inhomogeneousCochains (A R)).X 1 := fun g => (g 0).toAdd.2
private def orderedPair : Fin 2 → G R := Fin.cases (e₁ R) (fun _ => e₂ R)

private lemma first_ordered :
    firstCochain R (fun i => orderedPair R (Fin.castAdd 1 i)) = 1 := by
  change (orderedPair R 0).toAdd.1 = 1
  rfl

private lemma second_ordered :
    secondCochain R (fun i => orderedPair R (Fin.natAdd 1 i)) = 1 := by
  change (orderedPair R ((0 : Fin 1).succ)).toAdd.2 = 1
  rw [orderedPair, Fin.cases_succ]
  rfl

/-- The arbitrary-degree cup pairing retains the ordered positive-degree coordinate. -/
example : tensorCoordinate R
    ((((inhomogeneousCupPairing (G R) R (A R) (A R)).pair 1 1).hom
      (firstCochain R ⊗ₜ[R] secondCochain R)) (orderedPair R)) = 1 := by
  have h := inhomogeneousCupPairing_apply (G R) R (A R) (A R) 1 1
    (firstCochain R) (secondCochain R) (orderedPair R)
  have hc := congrArg (tensorCoordinate R) h
  rw [first_ordered, second_ordered] at hc
  simpa [tensorCoordinate, smul_eq_mul] using hc

private abbrev publicCup : H2 (T R) :=
  (cup (G R) R (A R) (A R) 1 1).hom
    (H1π (A R) (first R) ⊗ₜ[R] H1π (A R) (second R))

private lemma publicCup_eq_cross : publicCup R = H2π (T R) (cross R) :=
  cup_one_one_H1π (A R) (A R) (first R) (second R)

/-- The public graded cup is nonzero on actual positive-degree cohomology classes. -/
example [Nontrivial R] : publicCup R ≠ 0 := by
  rw [publicCup_eq_cross]
  exact cross_class_nonzero R

end General

private abbrev doubleFirst : G ℤ →* G ℤ where
  toFun g := Multiplicative.ofAdd (2 * g.toAdd.1, g.toAdd.2)
  map_one' := by rfl
  map_mul' g h := by
    change Multiplicative.ofAdd (2 * (g.toAdd.1 + h.toAdd.1), g.toAdd.2 + h.toAdd.2) =
      Multiplicative.ofAdd (2 * g.toAdd.1 + 2 * h.toAdd.1, g.toAdd.2 + h.toAdd.2)
    rw [mul_add]

private abbrev resIdentity : Rep.res doubleFirst (A ℤ) ⟶ A ℤ :=
  Rep.ofHom ⟨LinearMap.id, fun g => by rfl⟩

private abbrev tensorResIdentity : Rep.res doubleFirst (T ℤ) ⟶ T ℤ :=
  resIdentity ⊗ₘ resIdentity

private lemma tensorResIdentity_eq :
    (Rep.resTensorIso doubleFirst (A ℤ) (A ℤ)).inv ≫ (resIdentity ⊗ₘ resIdentity) =
      tensorResIdentity := rfl

private lemma pulledCross :
    mapCocycles₂ (A := T ℤ) (B := T ℤ) doubleFirst (resIdentity ⊗ₘ resIdentity) (cross ℤ) =
      cupCocycleOneOne (A ℤ) (A ℤ)
        (mapCocycles₁ doubleFirst resIdentity (first ℤ))
        (mapCocycles₁ doubleFirst resIdentity (second ℤ)) :=
  mapCocycles₂_cupCocycleOneOne_of_hom
    (k := ℤ) (G := G ℤ) (H := G ℤ) (A := A ℤ) (B := A ℤ) (A' := A ℤ) (B' := A ℤ)
    doubleFirst resIdentity resIdentity (first ℤ) (second ℤ)

private lemma pulledFirst (g : G ℤ) :
    mapCocycles₁ doubleFirst resIdentity (first ℤ) g = 2 * g.toAdd.1 := by
  have h := congrFun (coe_mapCocycles₁ doubleFirst resIdentity (first ℤ)) g
  change mapCocycles₁ doubleFirst resIdentity (first ℤ) g =
    resIdentity.hom ((first ℤ) (doubleFirst g)) at h
  exact h.trans (by rfl)

private lemma pulledSecond (g : G ℤ) :
    mapCocycles₁ doubleFirst resIdentity (second ℤ) g = g.toAdd.2 := by
  have h := congrFun (coe_mapCocycles₁ doubleFirst resIdentity (second ℤ)) g
  change mapCocycles₁ doubleFirst resIdentity (second ℤ) g =
    resIdentity.hom ((second ℤ) (doubleFirst g)) at h
  exact h.trans (by rfl)

private lemma pulledFirst_cocycle :
    mapCocycles₁ doubleFirst resIdentity (first ℤ) = (2 : ℕ) • first ℤ := by
  apply cocycles₁_ext
  intro g
  rw [pulledFirst]
  change 2 * g.toAdd.1 = (2 : ℕ) • g.toAdd.1
  simp only [nsmul_eq_mul, Nat.cast_ofNat]

private lemma pulledSecond_cocycle :
    mapCocycles₁ doubleFirst resIdentity (second ℤ) = second ℤ := by
  apply cocycles₁_ext
  intro g
  exact pulledSecond g

private lemma pulledFirst_class :
    (map doubleFirst resIdentity 1).hom (H1π (A ℤ) (first ℤ)) =
      (2 : ℕ) • H1π (A ℤ) (first ℤ) := by
  have h := H1π_comp_map_apply (A := A ℤ) (B := A ℤ)
    (f := doubleFirst) (φ := resIdentity) (first ℤ)
  rw [pulledFirst_cocycle, map_nsmul] at h
  exact h

private lemma pulledSecond_class :
    (map doubleFirst resIdentity 1).hom (H1π (A ℤ) (second ℤ)) =
      H1π (A ℤ) (second ℤ) := by
  have h := H1π_comp_map_apply (A := A ℤ) (B := A ℤ)
    (f := doubleFirst) (φ := resIdentity) (second ℤ)
  rw [pulledSecond_cocycle] at h
  exact h

private lemma publicCup_pullback_pair :
    (map doubleFirst tensorResIdentity 2).hom (publicCup ℤ) =
      (cup (G ℤ) ℤ (A ℤ) (A ℤ) 1 1).hom
        ((map doubleFirst resIdentity 1).hom (H1π (A ℤ) (first ℤ)) ⊗ₜ[ℤ]
          (map doubleFirst resIdentity 1).hom (H1π (A ℤ) (second ℤ))) := by
  have hn := cup_naturality_of_hom (k := ℤ) doubleFirst resIdentity resIdentity 1 1
  rw [tensorResIdentity_eq] at hn
  have h := congrArg
    (fun m : H1 (A ℤ) ⊗ H1 (A ℤ) ⟶ H2 (T ℤ) =>
      m.hom (H1π (A ℤ) (first ℤ) ⊗ₜ[ℤ] H1π (A ℤ) (second ℤ))) hn
  exact h

private lemma publicCup_pullback_class :
    (map doubleFirst tensorResIdentity 2).hom (publicCup ℤ) =
      H2π (T ℤ) (mapCocycles₂ doubleFirst tensorResIdentity (cross ℤ)) := by
  rw [publicCup_pullback_pair]
  have hx := H1π_comp_map_apply (A := A ℤ) (B := A ℤ)
    (f := doubleFirst) (φ := resIdentity) (first ℤ)
  have hy := H1π_comp_map_apply (A := A ℤ) (B := A ℤ)
    (f := doubleFirst) (φ := resIdentity) (second ℤ)
  rw [hx, hy, cup_one_one_H1π]
  exact congrArg (H2π (T ℤ)).hom pulledCross.symm

/-- The actual nonidentity group pullback doubles the public cup class. -/
example : (map doubleFirst tensorResIdentity 2).hom (publicCup ℤ) =
    (2 : ℕ) • publicCup ℤ := by
  rw [publicCup_pullback_pair, pulledFirst_class, pulledSecond_class]
  change (cup (G ℤ) ℤ (A ℤ) (A ℤ) 1 1).hom
      (((2 : ℕ) • H1π (A ℤ) (first ℤ)) ⊗ₜ[ℤ] H1π (A ℤ) (second ℤ)) =
    (2 : ℕ) • (cup (G ℤ) ℤ (A ℤ) (A ℤ) 1 1).hom
      (H1π (A ℤ) (first ℤ) ⊗ₜ[ℤ] H1π (A ℤ) (second ℤ))
  simp only [two_nsmul, TensorProduct.add_tmul, map_add]

private lemma pulledCup_coordinate :
    tensorCoordinate ℤ
      (cupCocycleOneOne (A ℤ) (A ℤ)
        (mapCocycles₁ doubleFirst resIdentity (first ℤ))
        (mapCocycles₁ doubleFirst resIdentity (second ℤ)) (e₁ ℤ, e₂ ℤ)) = 2 := by
  have h := congrArg (tensorCoordinate ℤ)
    (cupCocycleOneOne_apply (A ℤ) (A ℤ)
      (mapCocycles₁ doubleFirst resIdentity (first ℤ))
      (mapCocycles₁ doubleFirst resIdentity (second ℤ)) (e₁ ℤ) (e₂ ℤ))
  rw [pulledFirst, pulledSecond] at h
  exact h.trans (by
    change (TensorProduct.lid ℤ ℤ) ((2 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = 2
    simp [smul_eq_mul])

/-- An actual nonidentity group pullback doubles the detected ordered cup value. -/
example : tensorCoordinate ℤ
    ((mapCocycles₂ (A := T ℤ) (B := T ℤ)
      doubleFirst (resIdentity ⊗ₘ resIdentity) (cross ℤ)) (e₁ ℤ, e₂ ℤ)) = 2 :=
  (congrArg (fun z : cocycles₂ (T ℤ) => tensorCoordinate ℤ (z (e₁ ℤ, e₂ ℤ)))
    pulledCross).trans pulledCup_coordinate

private lemma pulledCup_reverse :
    tensorCoordinate ℤ
      ((mapCocycles₂ doubleFirst tensorResIdentity (cross ℤ)) (e₂ ℤ, e₁ ℤ)) = 0 := by
  rw [pulledCross]
  have h := congrArg (tensorCoordinate ℤ)
    (cupCocycleOneOne_apply (A ℤ) (A ℤ)
      (mapCocycles₁ doubleFirst resIdentity (first ℤ))
      (mapCocycles₁ doubleFirst resIdentity (second ℤ)) (e₂ ℤ) (e₁ ℤ))
  rw [pulledFirst, pulledSecond] at h
  exact h.trans (by
    change (TensorProduct.lid ℤ ℤ) ((0 : ℤ) ⊗ₜ[ℤ] (0 : ℤ)) = 0
    simp)

/-- The doubled public cup class is nonzero: its ordered value is two and reversed value zero. -/
example : (map doubleFirst tensorResIdentity 2).hom (publicCup ℤ) ≠ 0 := by
  rw [publicCup_pullback_class]
  intro hz
  obtain ⟨f, hf⟩ := (H2π_eq_zero_iff
    (mapCocycles₂ doubleFirst tensorResIdentity (cross ℤ))).1 hz
  have hfwd := congrFun hf (e₁ ℤ, e₂ ℤ)
  have hrev := congrFun hf (e₂ ℤ, e₁ ℤ)
  have heq : (mapCocycles₂ doubleFirst tensorResIdentity (cross ℤ)) (e₁ ℤ, e₂ ℤ) =
      (mapCocycles₂ doubleFirst tensorResIdentity (cross ℤ)) (e₂ ℤ, e₁ ℤ) :=
    hfwd.symm.trans ((boundary_symmetric ℤ f (e₁ ℤ) (e₂ ℤ)).trans hrev)
  have hc := congrArg (tensorCoordinate ℤ) heq
  have hforward : tensorCoordinate ℤ
      ((mapCocycles₂ doubleFirst tensorResIdentity (cross ℤ)) (e₁ ℤ, e₂ ℤ)) = 2 :=
    (congrArg (fun z : cocycles₂ (T ℤ) => tensorCoordinate ℤ (z (e₁ ℤ, e₂ ℤ)))
      pulledCross).trans pulledCup_coordinate
  rw [hforward, pulledCup_reverse] at hc
  norm_num at hc

end CupOneOneNonzeroTests
