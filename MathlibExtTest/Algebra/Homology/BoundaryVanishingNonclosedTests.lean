/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingImageHomology
public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingNaturality
public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingProjector
public import MathlibExtTest.Algebra.Homology.HomotopyCofiberBoundaryIndices

/-!
# Nonclosed image with zero crossing differentials and outside cohomology

The isolated Unit shape embeds at zero in integer cochains. Both geometric
closure conditions fail. A complex with ZMod 4 in every degree and zero
differentials has actual zero crossing differentials, so both native-component
comparison maps exist and its image-degree homology comparison is an
isomorphism. Its outside cohomology remains ZMod 4, so neither comparison
is a global quasi-isomorphism. Multiplication by 2 has a nonzero image readout.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomotopyCofiberBoundaryIndices

namespace BoundaryVanishingNonclosedTests

abbrev c := isolatedShape
abbrev d := ComplexShape.up ℤ

def e : c.Embedding d where
  f _ := 0
  injective_f _ _ _ := Subsingleton.elim _ _
  rel h := False.elim h

instance : e.IsRelIff where
  rel' _ _ h := by
    change (0 : ℤ) + 1 = 0 at h
    omega

theorem not_outgoingClosed : ¬ e.IsTruncGE := by
  intro h
  letI := h
  have hr : d.Rel (e.f ()) 1 := by change (0 : ℤ) + 1 = 1; omega
  obtain ⟨i, hi⟩ := e.mem_next hr
  change (0 : ℤ) = 1 at hi
  omega

theorem not_incomingClosed : ¬ e.IsTruncLE := by
  intro h
  letI := h
  have hr : d.Rel (-1) (e.f ()) := by change (-1 : ℤ) + 1 = 0; omega
  obtain ⟨i, hi⟩ := e.mem_prev hr
  change (0 : ℤ) = -1 at hi
  omega

def K : HomologicalComplex (ModuleCat R) d where
  X _ := A
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

abbrev L := K.restriction e

theorem outgoing_zero : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0 := by
  intro j hj
  rfl

theorem incoming_zero : ∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0 := by
  intro j hj
  rfl

def inclusion := ιStupidTruncOfBoundaryVanishing K e outgoing_zero
def projection := πStupidTruncOfBoundaryVanishing K e incoming_zero
def localIso := restrictionHomologyIsoOfBoundaryVanishing K e () (outgoing_zero ()) (incoming_zero ())

/-- Native homology inclusion and native zero incoming-differential
opcycles identify each ambient degree with its actual coefficient module. -/
def reader (n : ℤ) : K.homology n ≅ A :=
  K.isoHomologyι n (d.next n) rfl (by rfl) ≪≫
    (K.pOpcyclesIso (d.prev n) n rfl (by rfl)).symm

def restrictedReader : L.homology () ≅ A :=
  L.isoHomologyι () (c.next ()) rfl (by rfl) ≪≫
    (L.pOpcyclesIso (c.prev ()) () rfl (by rfl)).symm

theorem π_reader (n : ℤ) : K.homologyπ n ≫ (reader n).hom = K.iCycles n := by
  change K.homologyπ n ≫ K.homologyι n ≫
    (K.pOpcyclesIso (d.prev n) n rfl (by rfl)).inv = K.iCycles n
  rw [homology_π_ι_assoc, pOpcyclesIso_hom_inv_id]
  simp

theorem π_restrictedReader : L.homologyπ () ≫ restrictedReader.hom = L.iCycles () := by
  change L.homologyπ () ≫ L.homologyι () ≫
    (L.pOpcyclesIso (c.prev ()) () rfl (by rfl)).inv = L.iCycles ()
  rw [homology_π_ι_assoc, pOpcyclesIso_hom_inv_id]
  simp

/-- The local native comparison retains the original coefficient readout. -/
theorem localIso_reader : localIso.hom ≫ (reader 0).hom = restrictedReader.hom := by
  apply (cancel_epi (L.homologyπ ())).1
  change L.homologyπ () ≫
      restrictionHomologyMapOfBoundaryVanishing K e () (outgoing_zero ()) ≫
      K.homologyι 0 ≫ (K.pOpcyclesIso (d.prev 0) 0 rfl (by rfl)).inv =
    L.homologyπ () ≫ restrictedReader.hom
  rw [π_restrictionHomologyMapOfBoundaryVanishing_ι_assoc,
    π_restrictedReader]
  simp [restrictionXIso, Category.assoc, pOpcyclesIso_hom_inv_id]

def scalar : K ⟶ K where
  f _ := twice
  comm' _ _ _ := by simp [K]

theorem scalar_reader : homologyMap scalar 0 ≫ (reader 0).hom = (reader 0).hom ≫ twice := by
  apply (cancel_epi (K.homologyπ 0)).1
  rw [homologyπ_naturality_assoc, π_reader, π_reader]
  simp only [Category.assoc, cyclesMap_i, scalar]

def imageUnit : L.homology () := restrictedReader.inv (1 : R)
def outsideUnit : K.homology 1 := (reader 1).inv (1 : R)
def projector := boundaryVanishingProjector K e outgoing_zero incoming_zero

theorem local_unit_readout : (reader 0).hom (localIso.hom imageUnit) = (1 : R) := by
  have h := congrArg (fun f : L.homology () ⟶ A => f imageUnit) localIso_reader
  simpa [imageUnit] using h

theorem scalar_image_readout :
    (reader 0).hom (homologyMap scalar 0 (localIso.hom imageUnit)) = (2 : R) := by
  have h := congrArg (fun f : K.homology 0 ⟶ A => f (localIso.hom imageUnit)) scalar_reader
  simpa [local_unit_readout, twice] using h

theorem projector_image_unit :
    homologyMap projector 0 (localIso.hom imageUnit) = localIso.hom imageUnit := by
  have h := homologyMap_boundaryVanishingProjector_image K e outgoing_zero incoming_zero ()
  simpa only [projector] using congrArg (fun f => f (localIso.hom imageUnit)) h

theorem projector_outside_unit_readout :
    (reader 1).hom (homologyMap projector 1 outsideUnit) = (0 : R) := by
  have h := homologyMap_boundaryVanishingProjector_outside K e outgoing_zero incoming_zero 1
    (by intro i; change (0 : ℤ) ≠ 1; omega)
  rw [show homologyMap projector 1 = 0 from h]
  simp

theorem outsideUnit_nonzero : outsideUnit ≠ 0 := by
  intro h
  have hr : (reader 1).hom outsideUnit = (1 : R) := by simp [outsideUnit]
  rw [h] at hr
  have h10 : (1 : R) = 0 := hr.symm.trans (by simp)
  exact (by decide : (1 : R) ≠ 0) h10

theorem outside_homology_nonzero : ¬ IsZero (K.homology 1) := by
  intro h
  have ha : IsZero A := h.of_iso (reader 1).symm
  have hi := ha.eq_of_src (𝟙 A) (0 : A ⟶ A)
  have hv := congrArg (fun f : A ⟶ A => f (1 : R)) hi
  have h10 : (1 : R) = 0 := by simpa using hv
  exact (by decide : (1 : R) ≠ 0) h10

theorem extended_restriction_outside_zero : IsZero ((K.stupidTrunc e).homology 1) :=
  (extend_exactAt L e 1 (by intro i; change (0 : ℤ) ≠ 1; omega)).isZero_homology

theorem inclusion_not_quasiIso : ¬ QuasiIso inclusion := by
  intro h
  letI := h
  haveI : IsIso (homologyMap inclusion 1) := inferInstance
  exact outside_homology_nonzero
    (extended_restriction_outside_zero.of_iso (asIso (homologyMap inclusion 1)).symm)

theorem projection_not_quasiIso : ¬ QuasiIso projection := by
  intro h
  letI := h
  haveI : IsIso (homologyMap projection 1) := inferInstance
  exact outside_homology_nonzero
    (extended_restriction_outside_zero.of_iso (asIso (homologyMap projection 1)))

example : IsIso (homologyMap inclusion 0) :=
  isIso_homologyMap_ιStupidTruncOfBoundaryVanishing K e () outgoing_zero (incoming_zero ())

example : IsIso (homologyMap projection 0) :=
  isIso_homologyMap_πStupidTruncOfBoundaryVanishing K e () incoming_zero (outgoing_zero ())

example : homologyMap scalar 0 (localIso.hom imageUnit) ≠ 0 := by
  intro hz
  have hv := scalar_image_readout
  rw [hz] at hv
  have h20 : (2 : R) = 0 := hv.symm.trans (by simp)
  exact (by decide : (2 : R) ≠ 0) h20

end BoundaryVanishingNonclosedTests
