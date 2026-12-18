/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CoincidentSmartIntervalHomologyModel
public import Mathlib.Algebra.Homology.Additive

/-!
# Additive coefficients of the original coincident-cut single model

An arbitrary additive functor sends the proved original coincident-cut model to
the single complex of the coefficient image of the original homology object.
The native coefficient/single-complex comparison supplies the last isomorphism.
This gives actual complex maps, source naturality, and arbitrary noninvertible
coefficient naturality without claiming that the coefficient preserves original
homology. The nonflat example distinguishes this model from cutting the mapped
complex, whose single model instead uses the mapped complex's actual homology.

Source: the proved original coincident homology single model and the native
single/mapped-complex comparison; the coefficient squares are derived here.
-/

@[expose] public section

universe vC uC vD uD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Every additive coefficient sends the original coincident interval to its single model.**
For abelian `C,D` with independent object/Hom worlds, additive `Φ:C⥤D`, integer
cochain `K` and degree `n`, the proved original complex model and native single
comparison give the actual isomorphism
\[
 M_{\Phi,K,n}:\Phi(\tau_{\le n}\tau_{\ge n}K)
    \simeq\operatorname{single}_n(\Phi(H^nK)).
\]
No preservation of the original homology object is asserted.

Source: derived here by mapping the original model and using native single
coefficient commutation. -/
noncomputable def mappedCoincidentSmartIntervalModel (K : CochainComplex C ℤ)
    (Φ : C ⥤ D) [Φ.Additive] (n : ℤ) :
    (Φ.mapHomologicalComplex (.up ℤ)).obj ((K.truncGE n).truncLE n) ≅
      (singleFunctor D n).obj (Φ.obj (K.homology n)) :=
  (Φ.mapHomologicalComplex (.up ℤ)).mapIso (coincidentSmartIntervalComplexIso K n) ≪≫
    (HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) n).app (K.homology n)

/-- **The mapped coincident model keeps its two actual native factors.**
For abelian `C,D`, additive `Φ:C⥤D`, integer cochain `K`, degree `n`, original
model `T_K` and native single comparison `χ_Φ`, the actual model hom is
\[
 (M_{\Phi,K,n})_{\mathrm{hom}}=\Phi(T_{K,n})\,\chi_{\Phi,H^nK}.
\]

Source: the actual mapped-Iso composition and native single comparison used in the definition. -/
lemma mappedCoincidentSmartIntervalModel_hom (K : CochainComplex C ℤ)
    (Φ : C ⥤ D) [Φ.Additive] (n : ℤ) :
    (mappedCoincidentSmartIntervalModel K Φ n).hom =
      (Φ.mapHomologicalComplex (.up ℤ)).map (coincidentSmartIntervalComplexIso K n).hom ≫
        (HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) n).hom.app (K.homology n) :=
  rfl

/-- **The original mapped coincident single model is source-natural.**
For abelian `C,D`, additive `Φ:C⥤D`, integer source map `φ:K→L`, and degree
`n`, let `Uφ=τ≤n τ≥n φ`. The original source maps give
\[
 \Phi(U\varphi)\,M_{\Phi,L,n}
   =M_{\Phi,K,n}\,\operatorname{single}_n(\Phi(H^n\varphi)).
\]

Source: derived here from original model naturality and native single-comparison naturality. -/
lemma mappedCoincidentSmartIntervalModel_naturality {K L : CochainComplex C ℤ}
    (φ : K ⟶ L) (Φ : C ⥤ D) [Φ.Additive] (n : ℤ) :
    (Φ.mapHomologicalComplex (.up ℤ)).map (truncLEMap (truncGEMap φ n) n) ≫
        (mappedCoincidentSmartIntervalModel L Φ n).hom =
      (mappedCoincidentSmartIntervalModel K Φ n).hom ≫
        (singleFunctor D n).map (Φ.map (homologyMap φ n)) := by
  have hT := congrArg (Φ.mapHomologicalComplex (.up ℤ)).map
    (coincidentSmartIntervalComplexIso_naturality φ n)
  simp only [Functor.map_comp] at hT
  have hχ := (HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) n).hom.naturality
    (homologyMap φ n)
  calc
    _ = ((Φ.mapHomologicalComplex (.up ℤ)).map (truncLEMap (truncGEMap φ n) n) ≫
        (Φ.mapHomologicalComplex (.up ℤ)).map (coincidentSmartIntervalComplexIso L n).hom) ≫
          (HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) n).hom.app
            (L.homology n) := by
      rw [mappedCoincidentSmartIntervalModel_hom, ← Category.assoc]
    _ = ((Φ.mapHomologicalComplex (.up ℤ)).map (coincidentSmartIntervalComplexIso K n).hom ≫
        (Φ.mapHomologicalComplex (.up ℤ)).map ((singleFunctor C n).map (homologyMap φ n))) ≫
          (HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) n).hom.app
            (L.homology n) := by rw [hT]
    _ = (Φ.mapHomologicalComplex (.up ℤ)).map (coincidentSmartIntervalComplexIso K n).hom ≫
        ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) n).hom.app
          (K.homology n) ≫ (singleFunctor D n).map (Φ.map (homologyMap φ n))) := by
      rw [Category.assoc, hχ]
    _ = _ := by rw [← Category.assoc, ← mappedCoincidentSmartIntervalModel_hom]

private lemma singleComparison_coefficient_square (X : C)
    {Φ Ψ : C ⥤ D} [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ) (n : ℤ) :
    (τ.mapHomologicalComplex (.up ℤ)).app ((singleFunctor C n).obj X) ≫
        (HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) n).hom.app X =
      (HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) n).hom.app X ≫
        (singleFunctor D n).map (τ.app X) := by
  have h := congrArg (fun f => f ≫
    (HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) n).hom.app X)
    (HomologicalComplex.natTransMapHomologicalComplex_app_single_obj Φ Ψ τ (.up ℤ) n X)
  simpa only [Category.assoc, NatIso.inv_hom_id_app, Category.comp_id] using h

/-- **Arbitrary noninvertible coefficients commute with the original mapped coincident model.**
For abelian `C,D`, additive `Φ,Ψ:C⥤D`, an arbitrary `τ:Φ⟶Ψ`, integer cochain
`K` and degree `n`, use the original homology object on the single-complex side:
\[
 \tau_{\tau_{\le n}\tau_{\ge n}K}\,M_{\Psi,K,n}
   =M_{\Phi,K,n}\,\operatorname{single}_n(\tau_{H^nK}).
\]

Source: derived here from actual coefficient naturality and native single-component
normalization. -/
lemma mappedCoincidentSmartIntervalModel_coefficient (K : CochainComplex C ℤ)
    {Φ Ψ : C ⥤ D} [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ) (n : ℤ) :
    (τ.mapHomologicalComplex (.up ℤ)).app ((K.truncGE n).truncLE n) ≫
        (mappedCoincidentSmartIntervalModel K Ψ n).hom =
      (mappedCoincidentSmartIntervalModel K Φ n).hom ≫
        (singleFunctor D n).map (τ.app (K.homology n)) := by
  have hT := (τ.mapHomologicalComplex (.up ℤ)).naturality
    (coincidentSmartIntervalComplexIso K n).hom
  calc
    _ = ((τ.mapHomologicalComplex (.up ℤ)).app ((K.truncGE n).truncLE n) ≫
        (Ψ.mapHomologicalComplex (.up ℤ)).map (coincidentSmartIntervalComplexIso K n).hom) ≫
          (HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) n).hom.app
            (K.homology n) := by
      rw [mappedCoincidentSmartIntervalModel_hom, ← Category.assoc]
    _ = ((Φ.mapHomologicalComplex (.up ℤ)).map (coincidentSmartIntervalComplexIso K n).hom ≫
        (τ.mapHomologicalComplex (.up ℤ)).app ((singleFunctor C n).obj (K.homology n))) ≫
          (HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) n).hom.app
            (K.homology n) := by rw [hT]
    _ = (Φ.mapHomologicalComplex (.up ℤ)).map (coincidentSmartIntervalComplexIso K n).hom ≫
        ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) n).hom.app
          (K.homology n) ≫ (singleFunctor D n).map (τ.app (K.homology n))) := by
      rw [Category.assoc, singleComparison_coefficient_square]
    _ = _ := by rw [← Category.assoc, ← mappedCoincidentSmartIntervalModel_hom]

end CochainComplex
