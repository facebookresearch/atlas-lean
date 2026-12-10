/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Orientation
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-! # Tests for homological orientations -/

open CategoryTheory AlgebraicTopology HomologicalOrientation TopologicalSpace

-- The definitions also apply to the empty manifold; neither connectedness nor a base point
-- is needed to specify an orientation or to check a given class against it.
example (n : ℕ) (R : Type) [CommRing R] :
    ∃! o : Orientation R (TopCat.of PEmpty) n, IsFundamentalClass o 0 := by
  apply (existsUnique_orientation_iff (M := TopCat.of PEmpty) (R := R) (n := n)
    (fun x => isEmptyElim x) _).mpr
  exact fun x => isEmptyElim x

-- A point is a nonempty closed zero-manifold. The class with augmentation one is fundamental
-- for a unique orientation, for every coefficient ring (not just a field).
example (R : Type) [CommRing R] :
    let M := TopCat.of (EuclideanSpace ℝ (Fin 0))
    let e := asIso (M.singularHomology₀ε (ModuleCat.of R R))
    ∃! o : Orientation R M 0, IsFundamentalClass o (e.inv.hom 1) := by
  intro M e
  have charts (x : M) : ∃ U : Opens M, x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 0)) :=
    ⟨⊤, Set.mem_univ _, ⟨Homeomorph.Set.univ _⟩⟩
  apply (existsUnique_orientation_iff charts _).mpr
  intro x
  let P := TopPair.ofSubset (X := M) ({x}ᶜ : Set M)
  have : IsEmpty P.snd := ⟨fun y => y.2 (Set.mem_singleton_iff.mpr (Subsingleton.elim _ _))⟩
  let h := (singularPairShortComplexFunctor (ModuleCat R) (ModuleCat.of R R)).obj P
  have : IsIso h.g := isIso_singularPairShortComplex_g_of_isEmpty _ _ _
  have : IsIso (localize R M 0 {x}) := inferInstanceAs
    (IsIso ((HomologicalComplex.homologyFunctor (ModuleCat R) (.down ℕ) 0).map h.g))
  let f := e.inv ≫ localize R M 0 {x}
  have hf : Function.Bijective f.hom := (ConcreteCategory.bijective_of_isIso (localize R M 0 {x})).comp
    (ConcreteCategory.bijective_of_isIso e.inv)
  have hsmul (s : R) : s • (localize R M 0 {x}).hom (e.inv.hom 1) = f.hom s := by
    change s • f.hom 1 = f.hom s
    rw [← map_smul, smul_eq_mul, mul_one]
  simp only [hsmul]
  exact hf
