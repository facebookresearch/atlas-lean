/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Periodicity
public import Mathlib.LinearAlgebra.Pi

/-!
# The actual finite nonpositive cyclic quotient

Cyclic coefficients are bounded-below Laurent coefficients with zero
positive part. Their support is therefore finite, in a genuine interval
[-k,0]. The differential is the original mixed differential followed by
projection to nonpositive exponents. The positive Laurent tail is stable
under the differential, so this projection is an actual cochain map.

The coordinate-zero inclusion is the original weight-p complex. It is
a chain map after the cyclic quotient, even though its Laurent image
can have an outgoing mixed term at exponent one.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.CyclicQuotient

variable {R : Type u} [CommRing R]

/-- Actual cyclic coefficients have no positive Laurent part. -/
def nonpositive (A : ℤ → ModuleCat.{u} R) : Submodule R (LaurentProduct.laurent A) where
  carrier := {x | ∀ j : ℤ, 0 < j → x.val j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by intro x y hx hy j hj; simp only [Submodule.coe_add, Pi.add_apply, hx j hj, hy j hj, add_zero]
  smul_mem' := by intro r x hx j hj; simp only [Submodule.coe_smul, Pi.smul_apply, hx j hj, smul_zero]

variable (G : GradedMixed R) (p n : ℤ)

/-- The actual cyclic term contains only finitely many nonpositive Laurent coefficients. -/
def term : ModuleCat.{u} R := ModuleCat.of R (nonpositive (factors G p n))

/-- Include the actual finite cyclic coefficient vector into the Laurent indexing module, degreewise. -/
def «include» : term G p n ⟶ LaurentProduct.laurent (factors G p n) :=
  ModuleCat.ofHom (nonpositive (factors G p n)).subtype

/-- The actual Laurent-to-cyclic quotient discards the positive part. -/
def project : LaurentProduct.laurent (factors G p n) ⟶ term G p n := ModuleCat.ofHom
  { toFun x := ⟨⟨fun j => if hj : j ≤ 0 then x.val j else 0, by
      obtain ⟨k, hk⟩ := x.property
      refine ⟨k, ?_⟩
      intro j hj
      by_cases hj' : j ≤ 0 <;> simp [hj', hk j hj]⟩,
      fun j hj => by simp [show ¬ j ≤ 0 by omega]⟩
    map_add' := by intro x y; apply Subtype.ext; apply Subtype.ext; funext j; by_cases hj : j ≤ 0 <;> simp [hj]
    map_smul' := by intro r x; apply Subtype.ext; apply Subtype.ext; funext j; by_cases hj : j ≤ 0 <;> simp [hj] }

/-- The actual cyclic quotient has its original degreewise inclusion section. -/
@[reassoc (attr := simp)]
theorem include_project : «include» G p n ≫ project G p n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases hj : j ≤ 0
  · simp [«include», project, hj]
  · simp [«include», project, hj, x.property j (by omega)]

/-- The actual Laurent-to-cyclic term quotient is a split epimorphism on underlying modules. -/
instance project_isSplitEpi : IsSplitEpi (project G p n) :=
  ⟨⟨{ section_ := «include» G p n, id := include_project G p n }⟩⟩

/-- The actual cyclic differential is the original mixed row followed by the cyclic quotient. -/
def differential : term G p n ⟶ term G p (n + 1) :=
  «include» G p n ≫ LaurentDifferential.differential G p n ≫ project G p (n + 1)

/-- Lower triangularity makes the original Laurent quotient commute with the mixed differential. -/
@[reassoc]
theorem differential_project :
    LaurentDifferential.differential G p n ≫ project G p (n + 1) =
      project G p n ≫ differential G p n := by
  apply ModuleCat.hom_ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases hj : j ≤ 0
  · have hj' : j - 1 ≤ 0 := by omega
    simp [differential, «include», project, LaurentDifferential.differential, ambient, hj, hj']
  · simp [differential, «include», project, hj]

/-- The original coordinate-zero coefficient is the actual weight-p cell. -/
def first : (G.weight p).X n ⟶ term G p n := ModuleCat.ofHom
  { toFun x := ⟨⟨Pi.single (0 : ℤ)
      ((eqToHom (by simp) : (G.weight p).X n ⟶ factors G p n 0) x),
        ⟨0, fun j hj => by simp [Pi.single_eq_of_ne (show j ≠ 0 by omega)]⟩⟩,
      fun j hj => by simp [Pi.single_eq_of_ne (show j ≠ 0 by omega)]⟩
    map_add' := by intro x y; apply Subtype.ext; apply Subtype.ext; simp only [map_add, Pi.single_add]
    map_smul' := by intro r x; apply Subtype.ext; apply Subtype.ext; simp }

/-- Read the original weight-p coefficient at exponent zero. -/
def readFirst : term G p n ⟶ (G.weight p).X n := ModuleCat.ofHom
  { toFun x := (eqToHom (by simp) : factors G p n 0 ⟶ (G.weight p).X n) (x.val.val 0)
    map_add' := by intro x y; exact map_add _ _ _
    map_smul' := by intro r x; exact map_smul _ _ _ }

/-- The original first coefficient has its actual degreewise readout. -/
@[reassoc (attr := simp)]
theorem first_readFirst : first G p n ≫ readFirst G p n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  intro x
  simp [first, readFirst, factors]

variable {G} (M : ∀ q : ℤ, NegativeCyclicModel G q)

/-- The cyclic differential square is earned from the actual Laurent complex and quotient epimorphism. -/
theorem differential_square (p n : ℤ) : differential G p n ≫ differential G p (n + 1) = 0 := by
  apply (cancel_epi (project G p n)).1
  rw [← Category.assoc, ← differential_project, Category.assoc,
    ← differential_project, ← Category.assoc, LaurentDifferential.differential_square M,
    CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]

/-- The actual finite-nonpositive cyclic cochain complex. -/
def complex (p : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => term G p n) (fun n => differential G p n)
    (fun n => differential_square M p n)

/-- The original Laurent-to-cyclic coefficient quotient is an actual cochain map. -/
def projection (p : ℤ) : LaurentDifferential.complex M p ⟶ complex M p :=
  CochainComplex.ofHom (fun n => project G p n) (fun n => by
    simp only [complex, LaurentDifferential.complex, CochainComplex.of_d]
    exact (differential_project G p n).symm)

/-- The actual Laurent-to-cyclic quotient is an epimorphism in every cochain degree. -/
instance projection_f_epi (p n : ℤ) : Epi ((projection M p).f n) := by
  change Epi (project G p n)
  infer_instance

/-- The actual Laurent-to-cyclic quotient is an epimorphism of complexes. -/
instance projection_epi (p : ℤ) : Epi (projection M p) :=
  HomologicalComplex.epi_of_epi_f _ (fun n => inferInstance)

/-- The original weight-p complex injects as the actual first cyclic coefficient. -/
def I (p : ℤ) : G.weight p ⟶ complex M p :=
  CochainComplex.ofHom (fun n => first G p n) (fun n => by
    simp only [complex, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    funext j
    by_cases hj : j = 0
    · subst j
      simp [first, differential, «include», project, LaurentDifferential.differential,
        ambient, mixedEntry, factors]
    · by_cases hj' : j ≤ 0
      · have hprev : j - 1 ≠ 0 := by omega
        simp [first, differential, «include», project, LaurentDifferential.differential,
          ambient, mixedEntry, hj, hj', hprev]
      · simp [first, differential, «include», project, hj, hj'])

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.CyclicQuotient
