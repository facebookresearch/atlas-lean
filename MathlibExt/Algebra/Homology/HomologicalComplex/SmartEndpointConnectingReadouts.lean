/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartTruncationEndpointFunctors
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Original native connecting maps on smart coefficient endpoint models

The actual native connecting map of a given short exact cochain diagram can be
read on the coefficient homology of its actual smart endpoint models. The upper
models need a right-exact additive coefficient functor; the lower models need a
left-exact one. Source morphisms and arbitrary natural coefficient transformations
commute with these readouts. The original native connecting map and its signs are
retained. These are transported original maps, not an assertion of short exactness
of the coefficient image of the entire original sequence.

Source: native `HomologySequence.δ_naturality`, the actual smart endpoint
isomorphisms, and native preservation of isomorphisms by a functor.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Transport of an actual commuting map square through given object charts.**
For `D : Type uD` with `Category.{vD} D`, actual isomorphisms `eA₁,eA₂,eB₁,eB₂`,
original square `a d₂ = d₁ b`, and model maps `ma,mb` commuting with the charts,
\[
  ma(eA_2d_2eB_2^{-1})=(eA_1d_1eB_1^{-1})mb.
\]

Source: native categorical associativity and actual inverse-isomorphism identities. -/
private lemma transported_square {A₁ A₂ B₁ B₂ M₁ M₂ N₁ N₂ : D}
    (eA₁ : M₁ ≅ A₁) (eA₂ : M₂ ≅ A₂) (eB₁ : N₁ ≅ B₁) (eB₂ : N₂ ≅ B₂)
    (a : A₁ ⟶ A₂) (b : B₁ ⟶ B₂) (d₁ : A₁ ⟶ B₁) (d₂ : A₂ ⟶ B₂)
    (h : a ≫ d₂ = d₁ ≫ b) (ma : M₁ ⟶ M₂) (mb : N₁ ⟶ N₂)
    (ha : ma ≫ eA₂.hom = eA₁.hom ≫ a) (hb : mb ≫ eB₂.hom = eB₁.hom ≫ b) :
    ma ≫ (eA₂.hom ≫ d₂ ≫ eB₂.inv) = (eA₁.hom ≫ d₁ ≫ eB₁.inv) ≫ mb := by
  apply (cancel_mono eB₂.hom).1
  calc
    _ = (ma ≫ eA₂.hom) ≫ d₂ := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = (eA₁.hom ≫ a) ≫ d₂ := congrArg (fun x ↦ x ≫ d₂) ha
    _ = eA₁.hom ≫ (d₁ ≫ b) := by rw [Category.assoc, h]
    _ = ((eA₁.hom ≫ d₁ ≫ eB₁.inv) ≫ mb) ≫ eB₂.hom := by
      symm
      calc
        _ = eA₁.hom ≫ d₁ ≫ (eB₁.inv ≫ (mb ≫ eB₂.hom)) := by
          simp only [Category.assoc]
        _ = eA₁.hom ≫ d₁ ≫ (eB₁.inv ≫ (eB₁.hom ≫ b)) :=
          congrArg (fun x ↦ eA₁.hom ≫ d₁ ≫ (eB₁.inv ≫ x)) hb
        _ = _ := by
          rw [← Category.assoc eB₁.inv eB₁.hom b, Iso.inv_hom_id, Category.id_comp]

/-- **Upper smart coefficient readout of the original native boundary.**
For abelian `C : Type uC`, `Category.{vC} C`, abelian `D : Type uD`,
`Category.{vD} D`, an actual short exact cochain diagram `S`, additive
`F : C ⥤ D` preserving finite colimits, and `hij : (.up ℤ).Rel i j`, the map is
\[
  H^i(F\tau_{\le i}S_3)\xrightarrow{e_3}
  F(H^iS_3)\xrightarrow{F(\delta_S)}F(H^jS_1)
  \xrightarrow{e_1^{-1}}H^j(F\tau_{\le j}S_1).
\]
The original native connecting map is used without a coefficient-sequence exactness premise.

Source: the earned smart upper endpoint isomorphisms and the native original boundary. -/
noncomputable def upperSmartConnectingReadout {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (S.X₃.truncLE i)).homology i ⟶
      ((F.mapHomologicalComplex (.up ℤ)).obj (S.X₁.truncLE j)).homology j :=
  (upperSmartEndpointIso S.X₃ F i).hom ≫ F.map (hS.δ i j hij) ≫
    (upperSmartEndpointIso S.X₁ F j).inv

/-- **Lower smart coefficient readout of the original native boundary.**
For the same abelian categories, actual short exact cochain `S`, additive
`F : C ⥤ D` preserving finite limits, and `hij : (.up ℤ).Rel i j`, the actual map is
\[
  H^i(F\tau_{\ge i}S_3)\xrightarrow{e_3}F(H^iS_3)
  \xrightarrow{F(\delta_S)}F(H^jS_1)
  \xrightarrow{e_1^{-1}}H^j(F\tau_{\ge j}S_1).
\]
No exactness of `F` on the entire original sequence is required.

Source: actual lower smart endpoint isomorphisms and the original native connecting map. -/
noncomputable def lowerSmartConnectingReadout {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (S.X₃.truncGE i)).homology i ⟶
      ((F.mapHomologicalComplex (.up ℤ)).obj (S.X₁.truncGE j)).homology j :=
  (lowerSmartEndpointIso S.X₃ F i).hom ≫ F.map (hS.δ i j hij) ≫
    (lowerSmartEndpointIso S.X₁ F j).inv

/-- **Upper readout coefficient naturality, including noninvertible transformations.**
For the same abelian categories, actual short exact `S`, additive right-exact
`F,G : C ⥤ D`, arbitrary `τ : F ⟶ G`, and actual degrees `i,j` with `hij`,
\[
  H^i(\tau_{\tau_{\le i}S_3})\,\partial_G
    =\partial_F\,H^j(\tau_{\tau_{\le j}S_1}).
\]
The two coefficient maps are native mapped-complex natural-transformation components.

Source: actual endpoint coefficient squares and `τ.naturality` on the original boundary. -/
lemma upperSmartConnectingReadout_coefficient {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G] (τ : F ⟶ G)
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (S.X₃.truncLE i)) i ≫
        upperSmartConnectingReadout hS G i j hij =
      upperSmartConnectingReadout hS F i j hij ≫
        homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (S.X₁.truncLE j)) j :=
  transported_square (upperSmartEndpointIso S.X₃ F i) (upperSmartEndpointIso S.X₃ G i)
    (upperSmartEndpointIso S.X₁ F j) (upperSmartEndpointIso S.X₁ G j)
    _ _ _ _ (τ.naturality (hS.δ i j hij)).symm _ _
    (upperSmartEndpointIso_coefficient S.X₃ τ i) (upperSmartEndpointIso_coefficient S.X₁ τ j)

/-- **Lower readout coefficient naturality, including noninvertible transformations.**
For the same abelian categories, actual short exact `S`, additive left-exact
`F,G : C ⥤ D`, arbitrary `τ : F ⟶ G`, and actual degrees `i,j` with `hij`,
\[
  H^i(\tau_{\tau_{\ge i}S_3})\,\partial_G
    =\partial_F\,H^j(\tau_{\tau_{\ge j}S_1}).
\]

Source: actual lower endpoint coefficient squares and native naturality of `τ`. -/
lemma lowerSmartConnectingReadout_coefficient {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G] (τ : F ⟶ G)
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (S.X₃.truncGE i)) i ≫
        lowerSmartConnectingReadout hS G i j hij =
      lowerSmartConnectingReadout hS F i j hij ≫
        homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (S.X₁.truncGE j)) j :=
  transported_square (lowerSmartEndpointIso S.X₃ F i) (lowerSmartEndpointIso S.X₃ G i)
    (lowerSmartEndpointIso S.X₁ F j) (lowerSmartEndpointIso S.X₁ G j)
    _ _ _ _ (τ.naturality (hS.δ i j hij)).symm _ _
    (lowerSmartEndpointIso_coefficient S.X₃ τ i) (lowerSmartEndpointIso_coefficient S.X₁ τ j)

/-- **Upper native-boundary readout is natural in the original exact diagram.**
For the same abelian categories, actual short exact `S,T`, `φ : S ⟶ T`, additive
right-exact `F`, and `hij : (.up ℤ).Rel i j`, the square is
\[
  H^i(F\tau_{\le i}\varphi_3)\,\partial_T
    =\partial_S\,H^j(F\tau_{\le j}\varphi_1).
\]
All source maps are truncations of the given original `φ`, not chosen replacement maps.

Source: native `HomologySequence.δ_naturality` and actual endpoint source squares. -/
lemma upperSmartConnectingReadout_source {S T : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (F : C ⥤ D)
    [F.Additive] [PreservesFiniteColimits F] (i j : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (truncLEMap φ.τ₃ i)) i ≫
        upperSmartConnectingReadout hT F i j hij =
      upperSmartConnectingReadout hS F i j hij ≫
        homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (truncLEMap φ.τ₁ j)) j := by
  have hn := (HomologySequence.δ_naturality φ hS hT i j hij).symm
  have h : F.map (homologyMap φ.τ₃ i) ≫ F.map (hT.δ i j hij) =
      F.map (hS.δ i j hij) ≫ F.map (homologyMap φ.τ₁ j) := by
    rw [← F.map_comp, hn, F.map_comp]
  exact transported_square (upperSmartEndpointIso S.X₃ F i) (upperSmartEndpointIso T.X₃ F i)
    (upperSmartEndpointIso S.X₁ F j) (upperSmartEndpointIso T.X₁ F j) _ _ _ _ h _ _
    (upperSmartEndpointIso_naturality φ.τ₃ F i) (upperSmartEndpointIso_naturality φ.τ₁ F j)

/-- **Lower native-boundary readout is natural in the original exact diagram.**
For the same abelian categories, actual short exact `S,T`, given `φ : S ⟶ T`,
additive left-exact `F`, and `hij : (.up ℤ).Rel i j`,
\[
  H^i(F\tau_{\ge i}\varphi_3)\,\partial_T
    =\partial_S\,H^j(F\tau_{\ge j}\varphi_1).
\]

Source: the original native connecting-map square and actual lower endpoint source naturality. -/
lemma lowerSmartConnectingReadout_source {S T : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] (i j : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap φ.τ₃ i)) i ≫
        lowerSmartConnectingReadout hT F i j hij =
      lowerSmartConnectingReadout hS F i j hij ≫
        homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap φ.τ₁ j)) j := by
  have hn := (HomologySequence.δ_naturality φ hS hT i j hij).symm
  have h : F.map (homologyMap φ.τ₃ i) ≫ F.map (hT.δ i j hij) =
      F.map (hS.δ i j hij) ≫ F.map (homologyMap φ.τ₁ j) := by
    rw [← F.map_comp, hn, F.map_comp]
  exact transported_square (lowerSmartEndpointIso S.X₃ F i) (lowerSmartEndpointIso T.X₃ F i)
    (lowerSmartEndpointIso S.X₁ F j) (lowerSmartEndpointIso T.X₁ F j) _ _ _ _ h _ _
    (lowerSmartEndpointIso_naturality φ.τ₃ F i) (lowerSmartEndpointIso_naturality φ.τ₁ F j)

/-- **Actual middle-homology vanishing makes the upper readout an isomorphism.**
For the same abelian categories, actual short exact `S`, additive right-exact
`F`, related degrees `i,j`, and actual zeros `H^i(S₂)=H^j(S₂)=0`,
\[
  \partial_F:H^i(F\tau_{\le i}S_3)\xrightarrow{\sim}H^j(F\tau_{\le j}S_1).
\]
No connecting-map isomorphism is supplied as a premise.

Source: native `ShortExact.isIso_δ`, functor preservation of that earned isomorphism,
and the actual endpoint charts. -/
lemma isIso_upperSmartConnectingReadout {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j)
    (hi : IsZero (S.X₂.homology i)) (hj : IsZero (S.X₂.homology j)) :
    IsIso (upperSmartConnectingReadout hS F i j hij) := by
  letI : IsIso (hS.δ i j hij) := hS.isIso_δ i j hij hi hj
  unfold upperSmartConnectingReadout
  infer_instance

/-- **Actual middle-homology vanishing makes the lower readout an isomorphism.**
For the same abelian categories, actual short exact `S`, additive left-exact
`F`, related degrees `i,j`, and actual zeros `H^i(S₂)=H^j(S₂)=0`,
\[
  \partial_F:H^i(F\tau_{\ge i}S_3)\xrightarrow{\sim}H^j(F\tau_{\ge j}S_1).
\]

Source: the native earned connecting isomorphism and actual lower endpoint charts. -/
lemma isIso_lowerSmartConnectingReadout {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j)
    (hi : IsZero (S.X₂.homology i)) (hj : IsZero (S.X₂.homology j)) :
    IsIso (lowerSmartConnectingReadout hS F i j hij) := by
  letI : IsIso (hS.δ i j hij) := hS.isIso_δ i j hij hi hj
  unfold lowerSmartConnectingReadout
  infer_instance

end CochainComplex
