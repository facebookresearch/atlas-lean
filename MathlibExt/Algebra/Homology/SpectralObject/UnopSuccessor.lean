/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.OppositeSuccessor
public import MathlibExt.Algebra.Homology.SpectralSequence.DoubleUnopCompatibility

/-!
# Full compatibility of native unop spectral-object charts

Transporting the opposite full comparison through the double-opposite
coefficient equivalence gives the unop comparison. Its components are
the unop page-object charts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uI uK

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I] {K : Type uK}
  {c : ℤ → ComplexShape K} {r₀ : ℤ}
  (data : SpectralSequenceDataCore I c r₀)
  (X : SpectralObject Cᵒᵖ I) [X.HasSpectralSequence data]

local instance unopFull_coefficient_additive : (unopUnop C).Additive where
  map_add := by
    intro A B f g
    change (f + g).unop.unop = f.unop.unop + g.unop.unop
    rw [unop_add, unop_add]

local instance unopFull_coefficient_preservesHomology :
    (unopUnop C).PreservesHomology := inferInstance

private theorem native_unop_full_comparison :
    ∃ e : X.unop.spectralSequence data.op ≅ (X.spectralSequence data).unop,
      ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : K), (e.hom.hom r hr).f pq =
        (unopSpectralSequencePageXIso data X r hr pq).hom := by
  let U := unopUnop C
  let a := U.mapSpectralObjectSpectralSequenceIso X.op data.op
  let b := (U.mapSpectralSequenceFunctor).mapIso (opSpectralSequenceIso data X)
  let d := Functor.mapDoubleUnopOpSpectralSequenceIso (X.spectralSequence data)
  let e := a.symm ≪≫ b ≪≫ d
  refine ⟨e, ?_⟩
  intro r hr pq
  have ha : a.inv.hom r hr =
      (U.mapSpectralObjectSpectralSequencePageIso X.op data.op r hr).inv := by
    have h : (CategoryTheory.SpectralSequence.pageFunctor C
        (fun s => (c s).symm) r₀ r hr).mapIso a =
        U.mapSpectralObjectSpectralSequencePageIso X.op data.op r hr := by
      apply Iso.ext
      exact U.mapSpectralObjectSpectralSequenceIso_hom_hom X.op data.op r hr
    exact congrArg Iso.inv h
  simpa only [e, Iso.trans_hom, Iso.symm_hom, CategoryTheory.SpectralSequence.comp_hom,
    HomologicalComplex.comp_f, b, Functor.mapIso_hom, Functor.mapSpectralSequenceHom_hom,
    Functor.mapSpectralSequenceFunctor, opSpectralSequenceIso_hom_f, ha, d,
    Functor.mapDoubleUnopOpSpectralSequenceIso_hom_hom,
    HomologicalComplex.id_f, Category.comp_id, unopSpectralSequencePageXIso]

/-- Unop page-object charts commute with the page differentials. -/
theorem unopSpectralSequencePageXIso_d (r : ℤ) (hr : r₀ ≤ r) (pq pq' : K) :
    (unopSpectralSequencePageXIso data X r hr pq).hom ≫
        (((X.spectralSequence data).unop).page r hr).d pq pq' =
      ((X.unop.spectralSequence data.op).page r hr).d pq pq' ≫
        (unopSpectralSequencePageXIso data X r hr pq').hom := by
  obtain ⟨e, he⟩ := native_unop_full_comparison data X
  have h := (e.hom.hom r hr).comm pq pq'
  rw [he, he] at h
  exact h

/-- Unop page-object charts identify the two page complexes. -/
def unopSpectralSequencePageIso (r : ℤ) (hr : r₀ ≤ r) :
    (X.unop.spectralSequence data.op).page r hr ≅ ((X.spectralSequence data).unop).page r hr :=
  HomologicalComplex.Hom.isoOfComponents (fun pq => unopSpectralSequencePageXIso data X r hr pq)
    (fun pq pq' _ => unopSpectralSequencePageXIso_d data X r hr pq pq')

/-- Unop page charts commute with the successor homology isomorphisms. -/
theorem unopSpectralSequencePageIso_comm (r r' : ℤ) (pq : K)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    HomologicalComplex.homologyMap (unopSpectralSequencePageIso data X r hr).hom pq ≫
        (((X.spectralSequence data).unop).iso r r' pq hrr' hr).hom =
      ((X.unop.spectralSequence data.op).iso r r' pq hrr' hr).hom ≫
        (unopSpectralSequencePageIso data X r' (by omega)).hom.f pq := by
  obtain ⟨e, he⟩ := native_unop_full_comparison data X
  have hm : e.hom.hom r hr = (unopSpectralSequencePageIso data X r hr).hom := by
    apply HomologicalComplex.Hom.ext
    funext q
    exact he r hr q
  have h := e.hom.comm r r' pq hrr' hr
  rw [hm, he] at h
  exact h

/-- Unop page charts identify the full spectral sequences. -/
def unopSpectralSequenceIso :
    X.unop.spectralSequence data.op ≅ (X.spectralSequence data).unop := by
  let φ : X.unop.spectralSequence data.op ⟶ (X.spectralSequence data).unop :=
    { hom r hr := (unopSpectralSequencePageIso data X r hr).hom
      comm r r' pq hrr' hr := unopSpectralSequencePageIso_comm data X r r' pq hrr' hr }
  letI : ∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr) :=
    fun r hr => (unopSpectralSequencePageIso data X r hr).isIso_hom
  letI : IsIso φ := by exact CategoryTheory.SpectralSequence.isIso_of_isIso_hom φ
  exact asIso φ

/-- The full unop comparison retains every original objectwise page chart. -/
@[simp]
theorem unopSpectralSequenceIso_hom_f (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    ((unopSpectralSequenceIso data X).hom.hom r hr).f pq =
      (unopSpectralSequencePageXIso data X r hr pq).hom := rfl

/-- The full unop comparison is natural for the original spectral-object
maps, retaining their actual native sequence maps and objectwise charts. -/
@[reassoc]
theorem unopSpectralSequenceIso_naturality {Y : SpectralObject Cᵒᵖ I}
    [Y.HasSpectralSequence data] (φ : X ⟶ Y) :
    (unopMap φ).spectralSequenceMap data.op ≫ (unopSpectralSequenceIso data X).hom =
      (unopSpectralSequenceIso data Y).hom ≫
        CategoryTheory.SpectralSequence.unopMap (φ.spectralSequenceMap data) := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  apply HomologicalComplex.Hom.ext
  funext pq
  exact unopSpectralSequencePageXIso_naturality data φ r hr pq

end CategoryTheory.Abelian.SpectralObject
