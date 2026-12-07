/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.SBI

/-!
# Actual coefficient maps of weighted periodic Laurent complexes

An actual mixed map acts on every Laurent coefficient by its original
weight-and-degree chain map. It preserves the genuine lower-support
condition, commutes with d+uε and retains the actual u-periodicity maps.
These are maps of the constructed cochain complexes, without a supplied
homology or periodic-outcome comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Functoriality

variable {R : Type u} [CommRing R] {G H : GradedMixed R}
    (f : MixedMap G H) (p n : ℤ)

/-- The original mixed coefficient maps commute with the actual Laurent incoming entry. -/
@[reassoc]
theorem mixedEntry_naturality (j : ℤ) :
    mixedEntry G p n j ≫ (f.map (p + j)).f (n + 1 - 2 * j) =
      (f.map (p + (j - 1))).f (n - 2 * (j - 1)) ≫ mixedEntry H p n j := by
  have natural := eqToHom_naturality
    (fun z : ℤ × ℤ => (f.map z.1).f z.2)
    (show ((p + (j - 1)) + 1, n + 1 - 2 * j) = (p + j, n + 1 - 2 * j) by congr 1; omega)
  dsimp only [mixedEntry]
  rw [Category.assoc, natural, ← Category.assoc,
    f.epsilon (p + (j - 1)) (n - 2 * (j - 1)) (n + 1 - 2 * j) (by omega), Category.assoc]

/-- The actual Laurent coefficient map retains each original mixed-map coordinate. -/
def termMap : LaurentProduct.laurent (factors G p n) ⟶ LaurentProduct.laurent (factors H p n) :=
  ModuleCat.ofHom
    { toFun x := ⟨fun j => (f.map (p + j)).f (n - 2 * j) (x.val j), by
        obtain ⟨k, hk⟩ := x.property
        exact ⟨k, fun j hj => by rw [hk j hj, map_zero]⟩⟩
      map_add' := by intro x y; apply Subtype.ext; funext j; exact map_add _ _ _
      map_smul' := by intro r x; apply Subtype.ext; funext j; exact map_smul _ _ _ }

variable {p n} (M : ∀ q : ℤ, NegativeCyclicModel G q) (N : ∀ q : ℤ, NegativeCyclicModel H q)

/-- Original mixed coefficient maps give actual maps of the bounded-Laurent periodic cochain complexes. -/
def map (p : ℤ) : LaurentDifferential.complex M p ⟶ LaurentDifferential.complex N p :=
  CochainComplex.ofHom (fun n => termMap f p n) (fun n => by
    simp only [LaurentDifferential.complex, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    intro x
    apply Subtype.ext
    funext j
    change (H.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j)
        ((f.map (p + j)).f (n - 2 * j) (x.val j)) +
        mixedEntry H p n j ((f.map (p + (j - 1))).f (n - 2 * (j - 1)) (x.val (j - 1))) =
      (f.map (p + j)).f (n + 1 - 2 * j)
        ((G.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j) (x.val j) +
          mixedEntry G p n j (x.val (j - 1)))
    rw [map_add]
    have hd := ConcreteCategory.congr_hom
      ((f.map (p + j)).comm (n - 2 * j) (n + 1 - 2 * j)) (x.val j)
    have he := ConcreteCategory.congr_hom (mixedEntry_naturality f p n j) (x.val (j - 1))
    exact congrArg₂ (· + ·) hd he.symm)

/-- The periodic cochain map has precisely the original Laurent coefficient maps. -/
@[simp]
theorem map_f (p n : ℤ) : (map f M N p).f n = termMap f p n := rfl

/-- The original coefficient maps commute with the actual finite-negative Laurent u shift. -/
@[reassoc]
theorem termMap_uCoeff (p n : ℤ) :
    termMap f p n ≫ Periodicity.uCoeff H p n =
      Periodicity.uCoeff G p n ≫ termMap f (p - 1) (n + 2) := by
  apply ModuleCat.hom_ext
  intro x
  apply Subtype.ext
  funext j
  have natural := eqToHom_naturality (fun z : ℤ × ℤ => (f.map z.1).f z.2)
    (show (p + (j - 1), n - 2 * (j - 1)) = (p - 1 + j, n + 2 - 2 * j) by congr 1 <;> omega)
  exact (ConcreteCategory.congr_hom natural (x.val (j - 1))).symm

/-- The constructed native u-periodicity isomorphism is natural in the original mixed coefficient maps. -/
@[reassoc]
theorem periodicity_naturality (p : ℤ) :
    map f M N p ≫ (Periodicity.iso N p).hom =
      (Periodicity.iso M p).hom ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map (map f M N (p - 1)) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact termMap_uCoeff f p n

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Functoriality
