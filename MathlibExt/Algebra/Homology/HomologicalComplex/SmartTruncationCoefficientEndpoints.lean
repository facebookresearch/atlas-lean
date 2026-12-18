/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.OneSidedCoefficientHomology

/-!
# Coefficient homology of actual smart truncation endpoints

An actual smart upper truncation has a zero outgoing differential at its endpoint;
an actual smart lower truncation has a zero incoming differential there. The
native truncation quasi-isomorphism identifies endpoint homology with the original
homology. Combining these facts gives a coefficient comparison using only the
relevant cokernel or kernel preservation. It compares the coefficient image of
the smart truncation with the original homology; it does not interchange the
coefficient functor with the smart truncation of the original coefficient complex.

Source: native smart truncations, their actual endpoint quasi-isomorphisms, and
the native one-sided homology-preservation interfaces used in
`OneSidedCoefficientHomology`.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Coefficient homology of the actual upper smart endpoint.**
For abelian `C : Type uC`, `Category.{vC} C`, abelian `D : Type uD`,
`Category.{vD} D`, an actual integer cochain complex `K`, additive `F : C ⥤ D`,
and `n : ℤ`, assume preservation of the incoming cokernel of `(K.truncLE n).sc n`.
The earned endpoint comparison is
\[
  H^n(F(\tau_{\le n}K))\cong F(H^nK).
\]
There is no assertion that `F(τ≤n K)` equals `τ≤n(FK)`.

Source: actual zero outgoing differential, one-sided coefficient comparison, and
the native endpoint quasi-isomorphism `K.ιTruncLE n`. -/
noncomputable def upperSmartEndpointIso (K : CochainComplex C ℤ) (F : C ⥤ D)
    [F.Additive] (n : ℤ)
    [PreservesColimit (parallelPair ((K.truncLE n).sc n).f 0) F] :
    ((F.mapHomologicalComplex (.up ℤ)).obj (K.truncLE n)).homology n ≅
      F.obj (K.homology n) :=
  upperEndpointHomologyIso (K.truncLE n) F n (sc_g_eq_zero_of_strictlyLE _ _) ≪≫
    F.mapIso (asIso (homologyMap (K.ιTruncLE n) n))

/-- **Coefficient homology of the actual lower smart endpoint.**
In the same abelian categories, for actual integer cochain `K`, additive
`F : C ⥤ D`, and `n : ℤ`, assume preservation of the outgoing kernel of
`(K.truncGE n).sc n`. Then
\[
  H^n(F(\tau_{\ge n}K))\cong F(H^nK).
\]
Preservation of the incoming quotient used to form the truncation is not assumed.

Source: actual zero incoming differential, one-sided coefficient comparison, and
the native endpoint quasi-isomorphism `K.πTruncGE n`. -/
noncomputable def lowerSmartEndpointIso (K : CochainComplex C ℤ) (F : C ⥤ D)
    [F.Additive] (n : ℤ)
    [PreservesLimit (parallelPair ((K.truncGE n).sc n).g 0) F] :
    ((F.mapHomologicalComplex (.up ℤ)).obj (K.truncGE n)).homology n ≅
      F.obj (K.homology n) :=
  lowerEndpointHomologyIso (K.truncGE n) F n (sc_f_eq_zero_of_strictlyGE _ _) ≪≫
    (F.mapIso (asIso (homologyMap (K.πTruncGE n) n))).symm

/-- **Source naturality of upper smart endpoint comparison.**
For the same abelian categories, actual integer cochains `K,L`, `φ : K ⟶ L`,
additive `F`, and `n : ℤ`, assume preservation of both upper-endpoint incoming
cokernels. The actual source square is
\[
  H^n(F(\tau_{\le n}\varphi))\,e_L=e_K\,F(H^n\varphi).
\]

Source: one-sided native homology-map naturality and native `ιTruncLE_naturality`. -/
lemma upperSmartEndpointIso_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (n : ℤ)
    [PreservesColimit (parallelPair ((K.truncLE n).sc n).f 0) F]
    [PreservesColimit (parallelPair ((L.truncLE n).sc n).f 0) F] :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (truncLEMap φ n)) n ≫
        (upperSmartEndpointIso L F n).hom =
      (upperSmartEndpointIso K F n).hom ≫ F.map (homologyMap φ n) := by
  let bK := upperEndpointHomologyIso (K.truncLE n) F n (sc_g_eq_zero_of_strictlyLE _ _)
  let bL := upperEndpointHomologyIso (L.truncLE n) F n (sc_g_eq_zero_of_strictlyLE _ _)
  have hn : homologyMap (truncLEMap φ n) n ≫ homologyMap (L.ιTruncLE n) n =
      homologyMap (K.ιTruncLE n) n ≫ homologyMap φ n := by
    rw [← homologyMap_comp, ιTruncLE_naturality, homologyMap_comp]
  change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (truncLEMap φ n)) n ≫
      (bL.hom ≫ F.map (homologyMap (L.ιTruncLE n) n)) =
    (bK.hom ≫ F.map (homologyMap (K.ιTruncLE n) n)) ≫ F.map (homologyMap φ n)
  calc
    _ = (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (truncLEMap φ n)) n ≫
        bL.hom) ≫ F.map (homologyMap (L.ιTruncLE n) n) := (Category.assoc _ _ _).symm
    _ = (bK.hom ≫ F.map (homologyMap (truncLEMap φ n) n)) ≫
        F.map (homologyMap (L.ιTruncLE n) n) :=
      congrArg (fun x ↦ x ≫ F.map (homologyMap (L.ιTruncLE n) n))
        (upperEndpointHomologyIso_naturality (truncLEMap φ n) F n
          (sc_g_eq_zero_of_strictlyLE _ _) (sc_g_eq_zero_of_strictlyLE _ _))
    _ = bK.hom ≫ F.map (homologyMap (truncLEMap φ n) n ≫
        homologyMap (L.ιTruncLE n) n) := by rw [F.map_comp, Category.assoc]
    _ = bK.hom ≫ F.map (homologyMap (K.ιTruncLE n) n ≫ homologyMap φ n) :=
      congrArg (fun x ↦ bK.hom ≫ F.map x) hn
    _ = _ := by rw [F.map_comp, ← Category.assoc]

/-- **Source naturality of lower smart endpoint comparison.**
For the same abelian categories, actual integer cochains `K,L`, `φ : K ⟶ L`,
additive `F`, and `n : ℤ`, assume preservation of both lower-endpoint outgoing
kernels. The source square is
\[
  H^n(F(\tau_{\ge n}\varphi))\,e_L=e_K\,F(H^n\varphi).
\]

Source: native `πTruncGE_naturality`, its actual homology inverse square, and
one-sided native homology-map naturality. -/
lemma lowerSmartEndpointIso_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (F : C ⥤ D) [F.Additive] (n : ℤ)
    [PreservesLimit (parallelPair ((K.truncGE n).sc n).g 0) F]
    [PreservesLimit (parallelPair ((L.truncGE n).sc n).g 0) F] :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap φ n)) n ≫
        (lowerSmartEndpointIso L F n).hom =
      (lowerSmartEndpointIso K F n).hom ≫ F.map (homologyMap φ n) := by
  let bK := lowerEndpointHomologyIso (K.truncGE n) F n (sc_f_eq_zero_of_strictlyGE _ _)
  let bL := lowerEndpointHomologyIso (L.truncGE n) F n (sc_f_eq_zero_of_strictlyGE _ _)
  let aK := asIso (homologyMap (K.πTruncGE n) n)
  let aL := asIso (homologyMap (L.πTruncGE n) n)
  have hn : aK.hom ≫ homologyMap (truncGEMap φ n) n = homologyMap φ n ≫ aL.hom := by
    change homologyMap (K.πTruncGE n) n ≫ homologyMap (truncGEMap φ n) n =
      homologyMap φ n ≫ homologyMap (L.πTruncGE n) n
    rw [← homologyMap_comp, πTruncGE_naturality, homologyMap_comp]
  have hi : homologyMap (truncGEMap φ n) n ≫ aL.inv = aK.inv ≫ homologyMap φ n := by
    apply (cancel_mono aL.hom).1
    calc
      _ = homologyMap (truncGEMap φ n) n := by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = aK.inv ≫ (aK.hom ≫ homologyMap (truncGEMap φ n) n) := by
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = aK.inv ≫ (homologyMap φ n ≫ aL.hom) := congrArg (fun x ↦ aK.inv ≫ x) hn
      _ = _ := (Category.assoc _ _ _).symm
  change homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap φ n)) n ≫
      (bL.hom ≫ F.map aL.inv) = (bK.hom ≫ F.map aK.inv) ≫ F.map (homologyMap φ n)
  calc
    _ = (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (truncGEMap φ n)) n ≫
        bL.hom) ≫ F.map aL.inv := (Category.assoc _ _ _).symm
    _ = (bK.hom ≫ F.map (homologyMap (truncGEMap φ n) n)) ≫ F.map aL.inv :=
      congrArg (fun x ↦ x ≫ F.map aL.inv)
        (lowerEndpointHomologyIso_naturality (truncGEMap φ n) F n
          (sc_f_eq_zero_of_strictlyGE _ _) (sc_f_eq_zero_of_strictlyGE _ _))
    _ = bK.hom ≫ F.map (homologyMap (truncGEMap φ n) n ≫ aL.inv) := by
      rw [F.map_comp, Category.assoc]
    _ = bK.hom ≫ F.map (aK.inv ≫ homologyMap φ n) := congrArg (fun x ↦ bK.hom ≫ F.map x) hi
    _ = _ := by rw [F.map_comp, ← Category.assoc]

/-- **Noninvertible coefficient square for upper smart truncation.**
For the same abelian categories, actual integer cochain `K`, degree `n`, additive
`F,G : C ⥤ D`, and arbitrary `τ : F ⟶ G`, assume both functors preserve the
incoming cokernel at the actual upper smart endpoint. Then
\[
  H^n(\tau_{\tau_{\le n}K})\,e_G=e_F\,\tau_{H^nK}.
\]

Source: native endpoint coefficient naturality and naturality of `τ` at the
actual homology map of `K.ιTruncLE n`. -/
lemma upperSmartEndpointIso_coefficient (K : CochainComplex C ℤ)
    {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (n : ℤ)
    [PreservesColimit (parallelPair ((K.truncLE n).sc n).f 0) F]
    [PreservesColimit (parallelPair ((K.truncLE n).sc n).f 0) G] :
    homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (K.truncLE n)) n ≫
        (upperSmartEndpointIso K G n).hom =
      (upperSmartEndpointIso K F n).hom ≫ τ.app (K.homology n) := by
  let bF := upperEndpointHomologyIso (K.truncLE n) F n (sc_g_eq_zero_of_strictlyLE _ _)
  let bG := upperEndpointHomologyIso (K.truncLE n) G n (sc_g_eq_zero_of_strictlyLE _ _)
  let a := homologyMap (K.ιTruncLE n) n
  change homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (K.truncLE n)) n ≫
    (bG.hom ≫ G.map a) = (bF.hom ≫ F.map a) ≫ τ.app (K.homology n)
  calc
    _ = (homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (K.truncLE n)) n ≫
        bG.hom) ≫ G.map a := (Category.assoc _ _ _).symm
    _ = (bF.hom ≫ τ.app ((K.truncLE n).homology n)) ≫ G.map a :=
      congrArg (fun x ↦ x ≫ G.map a)
        (upperEndpointHomologyIso_coefficient (K.truncLE n) τ n (sc_g_eq_zero_of_strictlyLE _ _))
    _ = bF.hom ≫ (F.map a ≫ τ.app (K.homology n)) := by
      rw [Category.assoc, ← τ.naturality a]
    _ = _ := (Category.assoc _ _ _).symm

/-- **Noninvertible coefficient square for lower smart truncation.**
For the same abelian categories, actual integer cochain `K`, degree `n`, additive
`F,G : C ⥤ D`, and arbitrary `τ : F ⟶ G`, assume both functors preserve the
outgoing kernel at the actual lower smart endpoint. Then
\[
  H^n(\tau_{\tau_{\ge n}K})\,e_G=e_F\,\tau_{H^nK}.
\]

Source: native endpoint coefficient naturality and naturality of `τ` at the
actual inverse homology map of `K.πTruncGE n`. -/
lemma lowerSmartEndpointIso_coefficient (K : CochainComplex C ℤ)
    {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G) (n : ℤ)
    [PreservesLimit (parallelPair ((K.truncGE n).sc n).g 0) F]
    [PreservesLimit (parallelPair ((K.truncGE n).sc n).g 0) G] :
    homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (K.truncGE n)) n ≫
        (lowerSmartEndpointIso K G n).hom =
      (lowerSmartEndpointIso K F n).hom ≫ τ.app (K.homology n) := by
  let bF := lowerEndpointHomologyIso (K.truncGE n) F n (sc_f_eq_zero_of_strictlyGE _ _)
  let bG := lowerEndpointHomologyIso (K.truncGE n) G n (sc_f_eq_zero_of_strictlyGE _ _)
  let a := (asIso (homologyMap (K.πTruncGE n) n)).inv
  change homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (K.truncGE n)) n ≫
    (bG.hom ≫ G.map a) = (bF.hom ≫ F.map a) ≫ τ.app (K.homology n)
  calc
    _ = (homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (K.truncGE n)) n ≫
        bG.hom) ≫ G.map a := (Category.assoc _ _ _).symm
    _ = (bF.hom ≫ τ.app ((K.truncGE n).homology n)) ≫ G.map a :=
      congrArg (fun x ↦ x ≫ G.map a)
        (lowerEndpointHomologyIso_coefficient (K.truncGE n) τ n (sc_f_eq_zero_of_strictlyGE _ _))
    _ = bF.hom ≫ (F.map a ≫ τ.app (K.homology n)) := by
      rw [Category.assoc, ← τ.naturality a]
    _ = _ := (Category.assoc _ _ _).symm

end CochainComplex
