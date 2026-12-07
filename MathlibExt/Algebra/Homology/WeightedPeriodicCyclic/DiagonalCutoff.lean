/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

/-!
# Earned Laurent/full-product comparison under a diagonal cutoff

The bounded Laurent complex and the completed bilateral product have the
same mixed rows. Their coefficient inclusion becomes invertible when the
actual factors vanish sufficiently far down each negative diagonal.
This condition belongs to the comparison; it is not imposed on the
unbounded Laurent construction itself.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.DiagonalCutoff

variable {R : Type u} [CommRing R] (G : GradedMixed R)

/-- The actual weighted diagonal eventually consists of zero module objects. -/
def HasCutoff (p n : ℤ) : Prop :=
  ∃ k : ℕ, ∀ j : ℤ, j < -(k : ℤ) → IsZero (factors G p n j)

/-- A uniform native upper bound on the actual weight complexes earns every periodic diagonal cutoff. -/
theorem of_upperBound (b : ℤ)
    (h : ∀ w a : ℤ, b < a → IsZero ((G.weight w).X a)) (p n : ℤ) : HasCutoff G p n := by
  refine ⟨(n - b).natAbs + 1, ?_⟩
  intro j hj
  apply h
  have hn : -(n - b) ≤ ((n - b).natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -(n - b)))
  omega

/-- Read element vanishing from the native zero-object identity. -/
theorem element_eq_zero {X : ModuleCat.{u} R} (hX : IsZero X) (x : X) : x = 0 := by
  have h := ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero X).1 hX) x
  exact h

/-- The canonical Laurent coefficient inclusion retains every actual exponent. -/
def inclusion (p n : ℤ) : LaurentProduct.laurent (factors G p n) ⟶
    ModuleCat.of R (∀ j : ℤ, factors G p n j) :=
  ModuleCat.ofHom (LaurentProduct.boundedBelow (factors G p n)).subtype

/-- Under an earned cutoff every full coefficient vector has an actual Laurent lower bound. -/
def inverse (p n : ℤ) (h : HasCutoff G p n) :
    ModuleCat.of R (∀ j : ℤ, factors G p n j) ⟶ LaurentProduct.laurent (factors G p n) :=
  ModuleCat.ofHom
    { toFun x := ⟨x, ⟨h.choose, fun j hj => element_eq_zero (h.choose_spec j hj) (x j)⟩⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }

/-- The actual canonical coefficient comparison is an isomorphism under diagonal vanishing. -/
def termIso (p n : ℤ) (h : HasCutoff G p n) :
    LaurentProduct.laurent (factors G p n) ≅ ModuleCat.of R (∀ j : ℤ, factors G p n j) where
  hom := inclusion G p n
  inv := inverse G p n h
  hom_inv_id := by apply ModuleCat.hom_ext; intro x; rfl
  inv_hom_id := by apply ModuleCat.hom_ext; intro x; rfl

variable {G} (M : ∀ q : ℤ, NegativeCyclicModel G q)

/-- The actual completed bilateral cochain complex has the original mixed rows. -/
def productComplex (p : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of R (∀ j : ℤ, factors G p n j))
    (fun n => ambient G p n) (fun n => ambient_square M p n)

/-- The actual bounded Laurent complex maps into the full product by its original coefficient inclusion. -/
def map (p : ℤ) : LaurentDifferential.complex M p ⟶ productComplex M p :=
  CochainComplex.ofHom (fun n => inclusion G p n) (fun n => by
    simp only [LaurentDifferential.complex, productComplex, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    intro x
    rfl)

/-- Earned diagonal vanishing gives the actual Laurent/completed-product cochain comparison. -/
def complexIso (p : ℤ) (h : ∀ n : ℤ, HasCutoff G p n) :
    LaurentDifferential.complex M p ≅ productComplex M p :=
  HomologicalComplex.isoOfComponents (fun n => termIso G p n (h n))
    (fun n m hnm => (map M p).comm n m)

/-- The earned comparison has precisely the canonical Laurent inclusion as its forward map. -/
@[simp]
theorem complexIso_hom (p : ℤ) (h : ∀ n : ℤ, HasCutoff G p n) :
    (complexIso M p h).hom = map M p := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.DiagonalCutoff
