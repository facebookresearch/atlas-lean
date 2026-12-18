/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaExactChartTransport

/-!
# Iterated exact coefficient transport of original charted connecting maps

For independent abelian C,D,V and actual additive exact E:C→D,F:D→V,
compare the native charted connecting map of S.map(E⋙F) with successive
mapping of the same original S. The native composition of mapShortComplex
and mapIso identifies both actual sequences and endpoint charts. Native
singleδ transport can then be applied twice without dropping a comparison
factor or postulating the final connecting map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC tC uD vD tD uV vV tV

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{tD} D]
  {V : Type uV} [Category.{vV} V] [Abelian V] [HasDerivedCategory.{tV} V]
  (E : C ⥤ D) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  (F : D ⥤ V) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)

/-- **Direct and successive exact mapping retain the same native intrinsic δ.**
For genuine S and actual exact E,F, S.map(E⋙F)=(S.map E).map F
with the same underlying objects/maps. Their genuine short exact proofs are
propositional, so their native singleδ maps are equal in DerivedCategory V.
This is coherence of actual mappings, not an assumed endpoint comparison.

Source: derived here.
-/
theorem singleDelta_iterated_exact :
    (hS.map_of_exact (E ⋙ F)).singleδ = ((hS.map_of_exact E).map_of_exact F).singleδ :=
  rfl

/-- **Direct and successive exact mapping retain the same actual endpoint charts.**
For genuine S and b₁:S.X₁≅K,b₃:S.X₃≅Q, the mapIso of E⋙F is the
successive mapIso under E,F. The charted native connecting maps of these
same mapped original sequences are equal, with the same positive shift.

Source: derived here.
-/
theorem singleDeltaInCharts_iterated_exact {K Q : C}
    (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) :
    singleDeltaInCharts (hS.map_of_exact (E ⋙ F))
        ((E ⋙ F).mapIso b₁) ((E ⋙ F).mapIso b₃) =
      singleDeltaInCharts ((hS.map_of_exact E).map_of_exact F)
        (F.mapIso (E.mapIso b₁)) (F.mapIso (E.mapIso b₃)) := rfl

/-- **The second exact transport gives the same direct native δ with all single factors.**
For genuine S, transport δ(S.map E) through F.mapDerivedCategory. Its
native single inverse at E(S.X₃) and shifted hom at E(S.X₁) yield
δ(S.map(E⋙F)), since the direct and successive mapped sequences agree.
This retains the native exact shift convention and inserts no additional sign.

Source: derived here.
-/
theorem singleDelta_iterated_native_transport :
    (F.mapDerivedCategorySingleFunctor 0).inv.app (E.obj S.X₃) ≫
        ShiftedHom.map (hS.map_of_exact E).singleδ F.mapDerivedCategory ≫
          ((F.mapDerivedCategorySingleFunctor 0).hom.app (E.obj S.X₁))⟦(1 : ℤ)⟧' =
      (hS.map_of_exact (E ⋙ F)).singleδ := by
  rw [(hS.map_of_exact E).mapShiftedHom_singleδ' F]
  rfl

/-- **The second exact transport retains the direct original endpoint charts.**
For b₁,b₃ of genuine S, conjugate the full native second-transport expression
by single(F(E(b₃⁻¹))) and single(F(E(b₁)))[1]. It equals the direct
charted map of S.map(E⋙F), preserving the exact original endpoint isomorphisms.

Source: derived here.
-/
theorem singleDeltaInCharts_iterated_native_transport {K Q : C}
    (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) :
    (singleFunctor V 0).map (F.map (E.map b₃.inv)) ≫
        ((F.mapDerivedCategorySingleFunctor 0).inv.app (E.obj S.X₃) ≫
          ShiftedHom.map (hS.map_of_exact E).singleδ F.mapDerivedCategory ≫
            ((F.mapDerivedCategorySingleFunctor 0).hom.app (E.obj S.X₁))⟦(1 : ℤ)⟧') ≫
        ((singleFunctor V 0).map (F.map (E.map b₁.hom)))⟦(1 : ℤ)⟧' =
      singleDeltaInCharts (hS.map_of_exact (E ⋙ F))
        ((E ⋙ F).mapIso b₁) ((E ⋙ F).mapIso b₃) := by
  rw [singleDelta_iterated_native_transport E F hS]
  rfl

/-- **An original source square remains natural after both exact coefficient functors.**
For actual φ:S→T and genuine hS,hT, the direct native δ square uses
F(Eφ₁) and F(Eφ₃). These are the same original endpoint maps obtained
by successive exact mapping, with the target shifted by native +1.

Source: derived here.
-/
theorem singleDelta_iterated_exact_source_naturality (φ : S ⟶ T) :
    (hS.map_of_exact (E ⋙ F)).singleδ ≫
        ((singleFunctor V 0).map (F.map (E.map φ.τ₁)))⟦(1 : ℤ)⟧' =
      (singleFunctor V 0).map (F.map (E.map φ.τ₃)) ≫
        (hT.map_of_exact (E ⋙ F)).singleδ :=
  singleDelta_exact_source_naturality hS hT φ

/-- **The direct and successive charted source squares have identical endpoint morphisms.**
For φ:S→T and actual bᵢ at S,cᵢ at T, apply E⋙F to the original
chart-conjugated endpoints bᵢ⁻¹;φᵢ;cᵢ. The original source map gives
native charted δ naturality after both exact coefficients. All charts belong
to the mapped original sequences, with no independently supplied model.

Source: derived here.
-/
theorem singleDeltaInCharts_iterated_exact_source_naturality (φ : S ⟶ T)
    {K Q K' Q' : C} (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q)
    (c₁ : T.X₁ ≅ K') (c₃ : T.X₃ ≅ Q') :
    singleDeltaInCharts (hS.map_of_exact (E ⋙ F))
        ((E ⋙ F).mapIso b₁) ((E ⋙ F).mapIso b₃) ≫
      ((singleFunctor V 0).map
        (F.map (E.map (b₁.inv ≫ φ.τ₁ ≫ c₁.hom))))⟦(1 : ℤ)⟧' =
      (singleFunctor V 0).map
          (F.map (E.map (b₃.inv ≫ φ.τ₃ ≫ c₃.hom))) ≫
        singleDeltaInCharts (hT.map_of_exact (E ⋙ F))
          ((E ⋙ F).mapIso c₁) ((E ⋙ F).mapIso c₃) := by
  simpa only [Functor.comp_map, Functor.mapIso, Functor.map_comp,
    Functor.mapShortComplex] using
      singleDeltaInCharts_naturality (hS.map_of_exact (E ⋙ F))
        (hT.map_of_exact (E ⋙ F)) ((E ⋙ F).mapShortComplex.map φ)
        ((E ⋙ F).mapIso b₁) ((E ⋙ F).mapIso b₃)
        ((E ⋙ F).mapIso c₁) ((E ⋙ F).mapIso c₃)

end CategoryTheory.ShortComplex
