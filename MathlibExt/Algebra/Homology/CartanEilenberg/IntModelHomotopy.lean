/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.TotalComplexHorizontalHomotopy
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntHypercohomologyFunctor

/-!
# Homotopy invariance for the supplied CE model functors

The datum is a native outer homotopy of the two actual CE lifts. Each
component is a chain map in the resolution coordinate. Evaluating that
coordinate gives a native homotopy of horizontal rows, so their homology
maps agree. The established first-page coordinate square gives equality
of the actual first-page maps; the native successor squares then determine
every subsequent page map.

The same homotopy totalizes on the original product totals, giving equal
maps on every integer total-cohomology degree. On the model category each
input morphism already retains its original augmentation square. The
standard second-page natural isomorphism consequently identifies the
equal page-two maps with equal ordinary `RᵖF(Hᑫ f)` maps, for every natural
`p` and integer `q`. Neither a convergence hypothesis nor a model-comparison
isomorphism is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD uI

private theorem sequence_hom_eq_of_initial
    {D : Type uD} [Category.{vD} D] [Abelian D]
    {I : Type uI} {c : ℤ → ComplexShape I} {r₀ : ℤ}
    {S T : CategoryTheory.SpectralSequence D c r₀} {φ ψ : S ⟶ T}
    (h₀ : φ.hom r₀ le_rfl = ψ.hom r₀ le_rfl) : φ = ψ := by
  have step (r : ℤ) (hr : r₀ ≤ r) (h : φ.hom r hr = ψ.hom r hr) :
      φ.hom (r + 1) (by omega) = ψ.hom (r + 1) (by omega) := by
    apply HomologicalComplex.hom_ext
    intro i
    apply (cancel_epi (S.iso r (r + 1) i rfl hr).hom).1
    rw [← φ.comm r (r + 1) i rfl hr, ← ψ.comm r (r + 1) i rfl hr, h]
  have hnat (k : ℕ) :
      φ.hom (r₀ + (k : ℤ)) (by omega) = ψ.hom (r₀ + (k : ℤ)) (by omega) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, add_zero] using h₀
    | succ k ih =>
      simpa only [Nat.cast_succ, add_assoc] using step (r₀ + (k : ℤ)) (by omega) ih
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  have hindex : r₀ + ((r - r₀).toNat : ℤ) = r := by
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  simpa only [hindex] using hnat (r - r₀).toNat

namespace HomologicalComplex₂.ResolutionProductTailComplexMorphism

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {K L : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)]
  {w v : K ⟶ L} (H : Homotopy w v)

include H

/-- Evaluating a resolution degree in the actual lift homotopy makes
the induced horizontal-homology complex maps equal in every row degree. -/
theorem horizontalComplexMap_eq_of_homotopy (q : ℤ) :
    horizontalComplexMap w q = horizontalComplexMap v q := by
  apply HomologicalComplex.hom_ext
  intro p
  change
    (homologyMap (((HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ)).map w).f p)
      q).unop =
    (homologyMap (((HomologicalComplex₂.flipFunctor Dᵒᵖ (.down ℤ) (.down ℤ)).map v).f p)
      q).unop
  exact congrArg Quiver.Hom.unop
    (((HomologicalComplex.eval Dᵒᵖ (.down ℤ) p).mapHomotopy H).homologyMap_eq q)

/-- The genuine first-page coordinate square and native successor maps
make all full spectral-sequence maps of horizontally homotopic lifts equal. -/
theorem spectralSequenceHom_eq_of_homotopy : spectralSequenceHom w = spectralSequenceHom v := by
  apply sequence_hom_eq_of_initial
  apply HomologicalComplex.hom_ext
  rintro ⟨p, q⟩
  apply (cancel_mono (K.dualResolutionTailE1TermIso p q).hom).1
  rw [firstPageTerm_complexMap w p q, firstPageTerm_complexMap v p q,
    horizontalComplexMap_eq_of_homotopy H q]

/-- The same native outer homotopy gives a cochain homotopy of the
specified product-total maps by opposite transport of totalization. -/
def oppositeTotalMapHomotopy : Homotopy (oppositeTotalMap w) (oppositeTotalMap v) :=
  (HomologicalComplex₂.horizontalTotalHomotopy H).unop

/-- The original product-total cohomology maps agree in every integer degree. -/
theorem oppositeTotalMap_homology_eq (n : ℤ) :
    homologyMap (oppositeTotalMap w) n = homologyMap (oppositeTotalMap v) n :=
  (oppositeTotalMapHomotopy H).homologyMap_eq n

end HomologicalComplex₂.ResolutionProductTailComplexMorphism

namespace CochainComplex.SpecifiedCE

open HomologicalComplex₂.ResolutionProductTailComplexMorphism

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (P : ObjectProperty (Models C)) (F : C ⥤ D) [F.Additive]
  [hF : ∀ X : P.FullSubcategory,
    (F.op.mapBicomplexInt X.obj.resolution.bicomplex).HasTotal (.down ℤ)]
  {X Y : P.FullSubcategory} {f g : X ⟶ Y}
  (H : Homotopy (lift f.hom) (lift g.hom))

include H

/-- An actual lift homotopy is mapped by the additive coefficient functor
and gives a native homotopy of the original specified model-total maps. -/
def totalFunctorMapHomotopy : Homotopy ((totalFunctor P F).map f) ((totalFunctor P F).map g) :=
  oppositeTotalMapHomotopy ((F.op.mapHomologicalComplex (.down ℤ)).mapHomotopy H)

/-- Every all-integer model-cohomology functor identifies horizontally
homotopic actual CE lifts, without any convergence or target comparison. -/
theorem hypercohomologyDegreeFunctor_map_eq (n : ℤ) :
    (hypercohomologyDegreeFunctor P F n).map f =
      (hypercohomologyDegreeFunctor P F n).map g :=
  (totalFunctorMapHomotopy P F H).homologyMap_eq n

/-- The complete native model spectral-sequence functor identifies the
same actual lift homotopies, using the first-page proof above. -/
theorem fullSpectralSequenceFunctor_map_eq :
    (fullSpectralSequenceFunctor P F).map f = (fullSpectralSequenceFunctor P F).map g :=
  spectralSequenceHom_eq_of_homotopy
    ((F.op.mapHomologicalComplex (.down ℤ)).mapHomotopy H)

variable [HasInjectiveResolutions C]

/-- The actual standard second-page chart transfers the earned page-map
equality to `RᵖF(Hᑫ f) = RᵖF(Hᑫ g)` in every ordinary derived degree. -/
theorem ordinaryDegreeFunctor_map_eq (p : ℕ) (q : ℤ) :
    (ordinaryDegreeFunctor P F p q).map f = (ordinaryDegreeFunctor P F p q).map g := by
  have hpage : (pageTermFunctor P F 2 (by omega) ((p : ℤ), q)).map f =
      (pageTermFunctor P F 2 (by omega) ((p : ℤ), q)).map g := by
    change (((fullSpectralSequenceFunctor P F).map f).hom 2 (by omega)).f ((p : ℤ), q) =
      (((fullSpectralSequenceFunctor P F).map g).hom 2 (by omega)).f ((p : ℤ), q)
    rw [fullSpectralSequenceFunctor_map_eq P F H]
  apply (cancel_epi (secondPageNatIso P F p q).hom.app X).1
  rw [← (secondPageNatIso P F p q).hom.naturality f,
    ← (secondPageNatIso P F p q).hom.naturality g, hpage]

end CochainComplex.SpecifiedCE
