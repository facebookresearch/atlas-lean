/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
import MathlibExt.AlgebraicGeometry.CompletedFibreIsomorphism
import MathlibExt.AlgebraicGeometry.GenericSectionMaps

/-!
# Completed-fibre isomorphisms at every adelic place

Pull back the given isomorphism of module sheaves to each completed place, then take its
completed-residue-field fibre. Naturality of local section pullback fixes the images of the
original section values. No metric is transported.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts (pullbackSection)

namespace WantedExt.AlgebraicGeometry.AdelicCompletionOperations

-- The three factors of the open-section comparison are natural: restriction versus pullback,
-- evaluation of the restricted sheaf, and transport from the image of the top open to `U`.
private theorem openSectionsIso_hom_map {X : Scheme.{0}} {L M : X.Modules} (g : L ⟶ M)
    (U : X.Opens) (t : Γ((Scheme.Modules.pullback U.ι).obj L, ⊤)) :
    (openSectionsIso (Over.mk X.toSpecΓ) M U).hom
        (((Scheme.Modules.pullback U.ι).map g).app ⊤ t) =
      g.app U ((openSectionsIso (Over.mk X.toSpecΓ) L U).hom t) := by
  let R := (Scheme.Modules.restrictFunctorIsoPullback U.ι).inv
  have hU : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by
    ext x
    simp
  let i : U ⟶ U.ι ''ᵁ (⊤ : U.toScheme.Opens) := (eqToIso hU).inv
  let a := (R.app L).app ⊤ t
  have hR : (R.app M).app ⊤ (((Scheme.Modules.pullback U.ι).map g).app ⊤ t) =
      ((Scheme.Modules.restrictFunctor U.ι).map g).app ⊤ a := by
    have hn := congrArg (fun k => Scheme.Modules.Hom.app k ⊤ t) (R.naturality g)
    simpa only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, a] using hn
  change M.presheaf.map i.op
      ((M.restrictAppIso U.ι ⊤).hom
        ((R.app M).app ⊤ (((Scheme.Modules.pullback U.ι).map g).app ⊤ t))) =
    g.app U (L.presheaf.map i.op ((L.restrictAppIso U.ι ⊤).hom a))
  rw [hR]
  have hrest : (M.restrictAppIso U.ι ⊤).hom
      (((Scheme.Modules.restrictFunctor U.ι).map g).app ⊤ a) =
      g.app (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) ((L.restrictAppIso U.ι ⊤).hom a) := rfl
  rw [hrest]
  exact (PresheafOfModules.naturality_apply g.val i.op ((L.restrictAppIso U.ι ⊤).hom a)).symm

private theorem topSectionHom_map {X : Scheme.{0}} {L M : X.Modules} (g : L ⟶ M)
    (t : Γ(L, ⊤)) : topSectionHom X M (g.app ⊤ t) = topSectionHom X L t ≫ g := by
  let S := Over.mk X.toSpecΓ
  change sectionHom S M (g.app ⊤ t) = sectionHom S L t ≫ g
  apply (Function.LeftInverse.injective (sectionHom_homSection S M))
  rw [homSection_sectionHom]
  change g.app ⊤ t = g.app ⊤ (homSection S (sectionHom S L t))
  rw [homSection_sectionHom]

-- Use the actual pullback on the restricted open in `localPullbackSection`, including its
-- comparison with restriction of the global pullback. No change of section convention is needed.
private theorem localPullbackSection_map {X Y : Scheme.{0}} (f : Y ⟶ X)
    {L M : X.Modules} (g : L ⟶ M) (U : X.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U)
    (s : Γ(L, U)) :
    localPullbackSection f M U W h (g.app U s) =
      ((Scheme.Modules.pullback f).map g).app W (localPullbackSection f L U W h s) := by
  let XR := Over.mk X.toSpecΓ
  let YR := Over.mk Y.toSpecΓ
  let WR := Over.mk W.toScheme.toSpecΓ
  let a := f.resLE U W h
  let c := (Scheme.Modules.pullbackComp a U.ι).hom ≫
    (Scheme.Modules.pullbackCongr (Scheme.Hom.resLE_comp_ι f h)).hom ≫
    (Scheme.Modules.pullbackComp W.ι f).inv
  let gU := (Scheme.Modules.pullback U.ι).map g
  let gW := (Scheme.Modules.pullback W.ι).map ((Scheme.Modules.pullback f).map g)
  let t := (openSectionsIso XR L U).inv s
  let q := topSectionHom U.toScheme ((Scheme.Modules.pullback U.ι).obj L) t
  have ht : (openSectionsIso XR M U).inv (g.app U s) = gU.app ⊤ t := by
    apply (ConcreteCategory.bijective_of_isIso (openSectionsIso XR M U).hom).1
    rw [Iso.inv_hom_id_apply, show (openSectionsIso XR M U).hom (gU.app ⊤ t) =
      g.app U ((openSectionsIso XR L U).hom t) from openSectionsIso_hom_map g U t]
    rw [show (openSectionsIso XR L U).hom t = s from (openSectionsIso XR L U).inv_hom_id_apply s]
  have hq : topSectionHom U.toScheme ((Scheme.Modules.pullback U.ι).obj M) (gU.app ⊤ t) =
      q ≫ gU := topSectionHom_map gU t
  have hc : (Scheme.Modules.pullback a).map gU ≫ c.app M = c.app L ≫ gW :=
    c.naturality g
  have hpull : pullbackSection a (q ≫ gU) ≫ c.app M =
      (pullbackSection a q ≫ c.app L) ≫ gW := by
    have hm : pullbackSection a (q ≫ gU) =
        pullbackSection a q ≫ (Scheme.Modules.pullback a).map gU := by
      simp only [pullbackSection, Functor.map_comp, Category.assoc]
    rw [hm]
    simp only [Category.assoc, hc]
  change (openSectionsIso YR ((Scheme.Modules.pullback f).obj M) W).hom
      (homSection WR (pullbackSection a (topSectionHom U.toScheme
        ((Scheme.Modules.pullback U.ι).obj M) ((openSectionsIso XR M U).inv (g.app U s))) ≫
          c.app M)) =
    ((Scheme.Modules.pullback f).map g).app W
      ((openSectionsIso YR ((Scheme.Modules.pullback f).obj L) W).hom
        (homSection WR (pullbackSection a q ≫ c.app L)))
  rw [ht, hq, hpull]
  exact openSectionsIso_hom_map ((Scheme.Modules.pullback f).map g) W
    (homSection WR (pullbackSection a q ≫ c.app L))

open MathlibExt.AlgebraicGeometry.AdelicCompletionOperations (AllPlaceIso)
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics (placeSection)
open WantedExt.AlgebraicGeometry.MetrizedLineOperations (lineFibreIso)

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K)))
  (L M : X.left.Modules)

/-- Let `K` be a field with adelic data `A`, let `X` be a `K`-scheme, and let `e : L ≅ M` be
an isomorphism of module sheaves on `X`. For each place `v`, write `K_v` for its completed
field and `f_v : X_{K_v} → X` for the base-change projection. A valued point `p` of `X_{K_v}`
is a scheme point with a residue-field absolute value extending the norm on `K_v`. The map
induced by `e` is a linear equivalence between the fibres of the pulled-back sheaves over the
same completed residue field `H(p)`.

For an original open `U ⊆ X` and a section `s` of `L` over `U`, suppose the underlying scheme
point of `p` lies in `f_v⁻¹(U)`. The equivalence sends the value at `p` of the pullback of `s`
to the value at the same point of the pullback of `e_U(s)` (`AllPlaceIso`). No rank condition
is required, and the construction does not transport fibre norms or metrics.

The completed-fibre convention follows Yuan–Zhang, §3.2.2, as recorded in ATLAS's
`CompletedFibreIsomorphism` module. -/
public def allPlaceIso (e : L ≅ M) : AllPlaceIso (A := A) (X := X) e where
  map v p := (lineFibreIso (A.completion v) (placeScheme A X v)
    (placeLine A X L v) (placeLine A X M v)
    ((Scheme.Modules.pullback (placeProjection A X v)).mapIso e)).map p
  normalized U s v p hp := by
    let f := placeProjection A X v
    let E := lineFibreIso (A.completion v) (placeScheme A X v)
      (placeLine A X L v) (placeLine A X M v) ((Scheme.Modules.pullback f).mapIso e)
    change E.map p (ValuedLineFibres.evaluateSection _ _ _ (placeSection U s v) p hp) = _
    have hs : (((Scheme.Modules.pullback f).mapIso e).hom).app (f ⁻¹ᵁ U)
        (placeSection U s v) = placeSection U (e.hom.app U s) v :=
      (localPullbackSection_map f e.hom U (f ⁻¹ᵁ U) le_rfl s).symm
    rw [E.section_normalized, hs]

end WantedExt.AlgebraicGeometry.AdelicCompletionOperations
