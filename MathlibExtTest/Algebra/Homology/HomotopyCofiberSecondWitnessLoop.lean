/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberMapHomotopy.SquareWitness
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic

/-!
# Distinct loop cofiber maps joined by a second witness

On the native Unit loop, the source differential is multiplication by 2
on ZMod 4 and the target differential is zero. The zero arrow between
them has two square homotopies, with components 2 and 0. They induce
distinct native cofiber maps: the shifted-source unit has target
coordinates 2 and 0. The second witness is the identity. Its signed
boundary is -2 = 2, and the constructed map homotopy has source-to-target
component 1. Thus the two different maps agree on actual homology.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex.homotopyCofiber
open HomologicalComplex.homotopyCofiber.MapHomotopy

namespace HomotopyCofiberSecondWitnessLoop

abbrev R := ZMod 4
abbrev A : ModuleCat R := ModuleCat.of R R
abbrev c := ComplexShape.refl Unit

def twice : A ⟶ A := ModuleCat.ofHom ((2 : R) • LinearMap.id)

theorem twice_square : twice ≫ twice = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change (2 : R) • ((2 : R) • x) = 0
  rw [smul_smul, show (2 : R) * 2 = 0 by decide, zero_smul]

theorem neg_twice : -twice = twice := by
  apply ModuleCat.hom_ext
  ext x
  change -((2 : R) • x) = (2 : R) • x
  rw [← neg_smul, show -(2 : R) = 2 by decide]

def F : HomologicalComplex (ModuleCat R) c where
  X _ := A
  d _ _ := twice
  shape i j hij := False.elim (hij (Subsingleton.elim i j))
  d_comp_d' _ _ _ _ _ := twice_square

def G : HomologicalComplex (ModuleCat R) c where
  X _ := A
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

abbrev φ : F ⟶ G := 0
abbrev K := homotopyCofiber φ

def firstWitness : Homotopy (φ ≫ 𝟙 G) (𝟙 F ≫ φ) where
  hom _ _ := twice
  zero i j hij := False.elim (hij (Subsingleton.elim j i))
  comm j := by
    simp [φ, F, G, HomologicalComplex.dNext, HomologicalComplex.prevD, twice_square]

def secondWitness : Homotopy (φ ≫ 𝟙 G) (𝟙 F ≫ φ) := Homotopy.ofEq (by simp)

def secondSource : SecondSourceData F G := fun _ _ _ => 𝟙 A

theorem secondSource_boundary (i j : Unit) (hji : c.Rel j i) :
    firstWitness.hom i j = boundary secondSource i j hji + secondWitness.hom i j := by
  have hp : c.Rel (c.prev j) j := Subsingleton.elim _ _
  have hn : c.Rel i (c.next i) := Subsingleton.elim _ _
  simp [firstWitness, secondWitness, boundary, incoming, outgoing, secondSource,
    hp, hn, F, G, neg_twice]

def firstMap : K ⟶ K := mapOfHomotopyAnyShape firstWitness
def secondMap : K ⟶ K := mapOfHomotopyAnyShape secondWitness

/-- The homotopy is constructed by the public second-witness API from
the actual scalar boundary, without a homotopy-of-maps premise. -/
def mapHomotopy : Homotopy firstMap secondMap :=
  homotopyOfSquareWitnessChange firstWitness secondWitness secondSource secondSource_boundary

theorem firstMap_source_target :
    inlX φ () () rfl ≫ firstMap.f () ≫ sndX φ () = twice := by
  simp [firstMap, firstWitness, Category.assoc,
    Preadditive.add_comp, Preadditive.comp_add]

theorem secondMap_source_target :
    inlX φ () () rfl ≫ secondMap.f () ≫ sndX φ () = 0 := by
  simp [secondMap, secondWitness, Category.assoc]

theorem firstMap_source_target_value :
    sndX φ () (firstMap.f () (inlX φ () () rfl (1 : R))) = (2 : R) := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) firstMap_source_target
  simpa [twice] using h

theorem secondMap_source_target_value :
    sndX φ () (secondMap.f () (inlX φ () () rfl (1 : R))) = (0 : R) := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) secondMap_source_target
  simpa using h

example : firstMap ≠ secondMap := by
  intro h
  have hv := firstMap_source_target_value
  rw [h, secondMap_source_target_value] at hv
  exact (by decide : (0 : R) ≠ 2) hv

theorem mapHomotopy_source_target :
    inlX φ () () rfl ≫ mapHomotopy.hom () () ≫ sndX φ () = 𝟙 A := by
  simp [mapHomotopy, secondSource, Category.assoc]

theorem mapHomotopy_source_target_value :
    sndX φ () (mapHomotopy.hom () () (inlX φ () () rfl (1 : R))) = (1 : R) := by
  have h := congrArg (fun f : A ⟶ A => f (1 : R)) mapHomotopy_source_target
  simpa using h

example : inrX φ () ≫ mapHomotopy.hom () () = 0 := by
  simp [mapHomotopy]

example : HomologicalComplex.homologyMap firstMap () =
    HomologicalComplex.homologyMap secondMap () := mapHomotopy.homologyMap_eq ()

example : QuasiIso firstMap ↔ QuasiIso secondMap := mapHomotopy.quasiIso_iff

end HomotopyCofiberSecondWitnessLoop
