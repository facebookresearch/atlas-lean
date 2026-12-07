/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Homotopy.Connes

/-!
# SBI naturality for mixed homotopies and homotopy equivalences

The ordinary and cyclic maps of mixed-homotopic morphisms agree. This equality
is an equality of the existing SBI-diagram morphisms, so it retains the original
inclusion, periodicity and connecting morphism.

A mixed homotopy equivalence gives an SBI isomorphism with the original forward
and inverse mixed maps. Its component isomorphisms are the native homology
isomorphisms of the constructed ordinary and Connes homotopy equivalences.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace MixedComplex.Homotopy

variable {C : Type u} [Category.{v} C] [Abelian C]
  {M N : MixedComplex C} {f g : M ⟶ N}

/-- The actual SBI maps of mixed-homotopic morphisms are equal in all degrees. -/
theorem sbiMap_eq (h : MixedComplex.Homotopy f g) :
    (connesSBIDiagramFunctor (C := C)).map f =
      (connesSBIDiagramFunctor (C := C)).map g := by
  apply NatSBIDiagram.hom_ext
  · intro n
    exact h.homologyMap_eq n
  · intro n
    change (connesCyclicMap f).hcMap n = (connesCyclicMap g).hcMap n
    rw [connesCyclicMap_hcMap, connesCyclicMap_hcMap]
    exact h.connesHomologyMap_eq n

end MixedComplex.Homotopy

namespace MixedComplex.HomotopyEquiv

variable {C : Type u} [Category.{v} C] [Abelian C]
  {M N P : MixedComplex C}

/-- The stored inverse maps and mixed homotopies give the actual SBI-diagram
isomorphism, using the native Connes functor. -/
def sbiIso (e : MixedComplex.HomotopyEquiv M N) :
    (connesSBIDiagramFunctor (C := C)).obj M ≅
      (connesSBIDiagramFunctor (C := C)).obj N where
  hom := (connesSBIDiagramFunctor (C := C)).map e.hom
  inv := (connesSBIDiagramFunctor (C := C)).map e.inv
  hom_inv_id := by
    rw [← (connesSBIDiagramFunctor (C := C)).map_comp,
      e.homotopyHomInvId.sbiMap_eq]
    exact (connesSBIDiagramFunctor (C := C)).map_id M
  inv_hom_id := by
    rw [← (connesSBIDiagramFunctor (C := C)).map_comp,
      e.homotopyInvHomId.sbiMap_eq]
    exact (connesSBIDiagramFunctor (C := C)).map_id N

/-- The ordinary component is induced by the original forward chain map. -/
@[simp]
theorem sbiIso_hom_hMap (e : MixedComplex.HomotopyEquiv M N) (n : ℕ) :
    e.sbiIso.hom.hMap n = HomologicalComplex.homologyMap e.hom.underlying n :=
  rfl

/-- The cyclic component is induced by the actual forward Connes map. -/
@[simp]
theorem sbiIso_hom_hcMap (e : MixedComplex.HomotopyEquiv M N) (n : ℕ) :
    e.sbiIso.hom.hcMap n = (connesHomologyFunctor (C := C) n).map e.hom :=
  connesCyclicMap_hcMap e.hom n

/-- The inverse ordinary component uses the stored inverse map. -/
@[simp]
theorem sbiIso_inv_hMap (e : MixedComplex.HomotopyEquiv M N) (n : ℕ) :
    e.sbiIso.inv.hMap n = HomologicalComplex.homologyMap e.inv.underlying n :=
  rfl

/-- The inverse cyclic component uses the actual inverse Connes map. -/
@[simp]
theorem sbiIso_inv_hcMap (e : MixedComplex.HomotopyEquiv M N) (n : ℕ) :
    e.sbiIso.inv.hcMap n = (connesHomologyFunctor (C := C) n).map e.inv :=
  connesCyclicMap_hcMap e.inv n

/-- The earned ordinary and cyclic isomorphisms commute with inclusion. -/
theorem inclusion_comparison (e : MixedComplex.HomotopyEquiv M N) (n : ℕ) :
    M.connesSBIPresentation.I n ≫ (e.connesHomologyIso n).hom =
      (e.toHomologyIso n).hom ≫ N.connesSBIPresentation.I n := by
  simpa only [sbiIso_hom_hMap, sbiIso_hom_hcMap,
    toHomologyIso_hom, connesHomologyIso_hom] using e.sbiIso.hom.I_naturality n

/-- The earned cyclic isomorphisms commute with the original degree-two periodicity. -/
theorem periodicity_comparison (e : MixedComplex.HomotopyEquiv M N) (n : ℕ) :
    M.connesSBIPresentation.S n ≫ (e.connesHomologyIso n).hom =
      (e.connesHomologyIso (n + 2)).hom ≫ N.connesSBIPresentation.S n := by
  simpa only [sbiIso_hom_hcMap, connesHomologyIso_hom] using
    e.sbiIso.hom.S_naturality n

/-- The earned isomorphisms retain the native SBI connecting morphism and its sign. -/
theorem boundary_comparison (e : MixedComplex.HomotopyEquiv M N) (n : ℕ) :
    M.connesSBIPresentation.B n ≫ (e.toHomologyIso (n + 1)).hom =
      (e.connesHomologyIso n).hom ≫ N.connesSBIPresentation.B n := by
  simpa only [sbiIso_hom_hMap, sbiIso_hom_hcMap,
    toHomologyIso_hom, connesHomologyIso_hom] using e.sbiIso.hom.B_naturality n

/-- Composition of mixed equivalences gives composition of their earned SBI isomorphisms. -/
theorem sbiIso_trans (e : MixedComplex.HomotopyEquiv M N)
    (e' : MixedComplex.HomotopyEquiv N P) :
    (e.trans e').sbiIso = e.sbiIso ≪≫ e'.sbiIso := by
  apply Iso.ext
  exact (connesSBIDiagramFunctor (C := C)).map_comp e.hom e'.hom

/-- Reversing the mixed equivalence reverses the SBI isomorphism with the same maps. -/
theorem sbiIso_symm (e : MixedComplex.HomotopyEquiv M N) :
    e.symm.sbiIso = e.sbiIso.symm := by
  apply Iso.ext
  rfl

end MixedComplex.HomotopyEquiv
