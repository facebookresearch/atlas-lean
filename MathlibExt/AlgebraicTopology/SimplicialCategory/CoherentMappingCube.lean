/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentIntervalHom
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentNerveProducts
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Subset nerves as simplicial cubes

For any set of coordinates I, characteristic functions identify its subset poset with the
product of two-element ordinals. Taking nerves gives an isomorphism with the product of copies
of Δ[1], including the empty coordinate family. For endpoints i ≤ j in a linear order, the
coordinates are the strict interior vertices of the interval.

## References

Emily Riehl, *Homotopy coherent structures*, arXiv:1801.07404v1 (2018), Example II.1.4,
https://arxiv.org/pdf/1801.07404v1. The finite-ordinal mapping cube is described there; these
constructions allow arbitrary coordinate sets and linear orders.
-/

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.MappingCube
variable {I : Type u}

/-- The product, indexed by I, of lifted two-element ordinals. -/
abbrev Coordinates (I : Type u) := I → ULift.{u} (Fin 2)

private instance (x y : Coordinates I) : Subsingleton (x ⟶ y) where
  allEq f g := funext (fun i => Subsingleton.elim (f i) (g i))

/-- The binary characteristic function of a subset S, with values in the lifted ordinal Fin 2. -/
def characteristic (S : Set I) (i : I) : ULift.{u} (Fin 2) := by
  classical
  exact if i ∈ S then ULift.up 1 else ULift.up 0

/-- The subset of coordinates where the binary function p has value 1. -/
def coordinateSet (p : Coordinates I) : Set I := {i | p i = ULift.up 1}

/-- The characteristic function has value 1 at i exactly when i belongs to S. -/
theorem characteristic_one (S : Set I) (i : I) : characteristic S i = ULift.up 1 ↔ i ∈ S := by
  classical
  by_cases h : i ∈ S <;> simp [characteristic, h]

/-- An inclusion S ⊆ T gives a pointwise inequality of characteristic functions. -/
theorem characteristic_le {S T : Set I} (h : S ⊆ T) (i : I) :
    characteristic S i ≤ characteristic T i := by
  classical
  by_cases hs : i ∈ S
  · have ht := h hs
    simp only [characteristic, ite_eq_left hs, ite_eq_left ht]
    exact le_rfl
  · by_cases ht : i ∈ T
    · simp only [characteristic, ite_eq_right hs, ite_eq_left ht]
      decide
    · simp only [characteristic, ite_eq_right hs, ite_eq_right ht]
      exact le_rfl

/-- Taking the one-coordinate subset of a characteristic function recovers S. -/
theorem coordinateSet_characteristic (S : Set I) : coordinateSet (characteristic S) = S := by
  ext i
  exact characteristic_one S i

/-- Taking the characteristic function of the one-coordinate subset recovers p. -/
theorem characteristic_coordinateSet (p : Coordinates I) : characteristic (coordinateSet p)
  = p := by
  classical
  funext i
  have h : (p i).down = (0 : Fin 2) ∨ (p i).down = (1 : Fin 2) := by omega
  rcases h with h | h
  · have hp : p i = ULift.up (0 : Fin 2) := ULift.ext h
    simp [characteristic, coordinateSet, hp]
  · have hp : p i = ULift.up (1 : Fin 2) := ULift.ext h
    simp [characteristic, coordinateSet, hp]

/-- The characteristic-function functor from subsets to binary coordinates. -/
def characteristicFunctor : Set I ⥤ Coordinates I where
  obj := characteristic
  map f i := homOfLE (characteristic_le f.down.down i)
  map_id S := by funext i; exact Subsingleton.elim _ _
  map_comp f g := by funext i; exact Subsingleton.elim _ _

/-- The one-coordinate-subset functor from binary coordinates to subsets. -/
def coordinateFunctor : Coordinates I ⥤ Set I where
  obj := coordinateSet
  map {S T} f := homOfLE (by
    intro i hi
    have h : S i ≤ T i := leOfHom (f i)
    change S i = ULift.up (1 : Fin 2) at hi
    rw [hi] at h
    change (1 : Fin 2) ≤ (T i).down at h
    change T i = ULift.up (1 : Fin 2)
    exact ULift.ext (le_antisymm (Fin.le_last _) h))

/-- The characteristic functor followed by the subset functor is the identity on subsets. -/
theorem characteristic_coordinate_functor :
    characteristicFunctor (I := I) ⋙ coordinateFunctor = 𝟭 (Set I) := by
  refine CategoryTheory.Functor.ext (fun S => coordinateSet_characteristic S) ?_
  intro S T f
  exact Subsingleton.elim _ _

/-- The subset functor followed by the characteristic functor is the identity on coordinates. -/
theorem coordinate_characteristic_functor :
    coordinateFunctor (I := I) ⋙ characteristicFunctor = 𝟭 (Coordinates I) := by
  refine CategoryTheory.Functor.ext (fun p => characteristic_coordinateSet p) ?_
  intro p q f
  exact Subsingleton.elim _ _

/-- The subset nerve is isomorphic to the nerve of binary coordinates. -/
def coordinateNerveIso : nerve (Set I) ≅ nerve (Coordinates I) where
  hom := nerveMap characteristicFunctor
  inv := nerveMap coordinateFunctor
  hom_inv_id := by
    apply SSet.hom_ext
    intro q
    apply ConcreteCategory.hom_ext
    intro p
    change (p ⋙ characteristicFunctor) ⋙ coordinateFunctor = p
    refine CategoryTheory.Functor.ext (fun k => coordinateSet_characteristic (p.obj k)) ?_
    intro x y f
    exact Subsingleton.elim _ _
  inv_hom_id := by
    apply SSet.hom_ext
    intro q
    apply ConcreteCategory.hom_ext
    intro p
    change (p ⋙ coordinateFunctor) ⋙ characteristicFunctor = p
    refine CategoryTheory.Functor.ext (fun k => characteristic_coordinateSet (p.obj k)) ?_
    intro x y f
    exact Subsingleton.elim _ _

/-- The simplicial product of Δ[1] indexed by I. -/
abbrev cube (I : Type u) : SSet.{u} := ∏ᶜ fun _ : I => (Δ[1] : SSet.{u})

/-- The subset nerve is isomorphic to the simplicial I-cube. -/
def subsetCubeIso (I : Type u) : nerve (Set I) ≅ cube I :=
  coordinateNerveIso ≪≫ NerveProducts.nervePiIso (fun _ : I => ULift.{u} (Fin 2)) ≪≫
    Limits.Pi.mapIso (fun _ : I => (SSet.stdSimplex.isoNerve.{u} 1).symm)

/-- For i ≤ j, the interval path nerve is isomorphic to the cube indexed by its strict interior
vertices.
-/
def intervalCubeIso {J : Type u} [LinearOrder J] {i j : J} (hij : i ≤ j) :
    nerve (SimplicialThickening.Path i j) ≅ cube (IntervalHom.Interior i j) :=
  IntervalHom.intervalNerveIso hij ≪≫ subsetCubeIso _

end CategoryTheory.CoherentRealization.MappingCube
