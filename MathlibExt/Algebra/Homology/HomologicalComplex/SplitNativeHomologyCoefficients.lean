/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyFunctor
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingHomologyFunctorCoherence

/-!
# Coefficients on the native homology zero complex and its splitting maps

Let \(K\) have an actual splitting \(s\) in abelian \(C\). Use the existing
native zero-differential complex \(H^0K\), whose terms are \(H_i(K)\), and
the existing splitting projection \(p_s:K\to H^0K\) and inclusion \(j_s\).

For additive \(F:C\to D\), the original canonical \(s.\mathrm{mapHomologyIso}\)
gives \(F(H^0K)\cong H^0(FK)\). This isomorphism preserves the two native
splitting maps. It is natural in arbitrary source maps and arbitrary
coefficient transformations, and independent of the splitting certificate.
Its components reuse the original canonical comparison; no new ordinary
homology comparison or zero-complex factory is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex.Splitting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I} {K L : HomologicalComplex C c}

/-- **The canonical split homology comparisons give the native complex iso.**
For abelian \(C,D\), an arbitrary-shape \(K\), actual splitting \(s\), and
additive \(F:C\to D\), assemble
\(\kappa_{F,s}:F(H^0K)\cong H^0(FK)\) from the inverses of the existing
native \(s.\mathrm{mapHomologyIso}\) in each degree.

Source: derived here. -/
def nativeHomologyCoefficientComplexIso (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).obj (homologyZeroComplex K) ≅
      homologyZeroComplex ((F.mapHomologicalComplex c).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (s.mapHomologyIso F i).symm) (by
    intro i j hij
    change (s.mapHomologyIso F i).inv ≫
        (homologyZeroComplex ((F.mapHomologicalComplex c).obj K)).d i j =
      F.map ((homologyZeroComplex K).d i j) ≫ (s.mapHomologyIso F j).inv
    rw [homologyZeroComplex_d, homologyZeroComplex_d, F.map_zero, comp_zero, zero_comp])

/-- **The forward components are the original canonical inverse comparisons.**
For the actual \(K,s,F\) in abelian \(C,D\) and degree \(i\),
\((\kappa_{F,s})_i=(s.\mathrm{mapHomologyIso}(F,i))^{-1}\).
The target is the native homology of the actual mapped complex.

Source: derived here. -/
theorem nativeHomologyCoefficientComplexIso_hom_f (s : Splitting K) (F : C ⥤ D)
    [F.Additive] (i : I) :
    (s.nativeHomologyCoefficientComplexIso F).hom.f i = (s.mapHomologyIso F i).inv := rfl

/-- **The reverse components are the original canonical comparisons.** With
abelian \(C,D\), arbitrary \(K,s,F,i\), the inverse component of
\(\kappa_{F,s}\) is \((s.\mathrm{mapHomologyIso}(F,i))\)'s forward map.

Source: derived here. -/
theorem nativeHomologyCoefficientComplexIso_inv_f (s : Splitting K) (F : C ⥤ D)
    [F.Additive] (i : I) :
    (s.nativeHomologyCoefficientComplexIso F).inv.f i = (s.mapHomologyIso F i).hom := rfl

/-- **The native coefficient complex isomorphism is independent of the splitting.**
For two actual splittings \(s,t\) of a shape-\(c\) complex \(K\) in
abelian \(C\), and additive \(F:C\to D\), their assembled native
coefficient isomorphisms are equal. The original canonical comparison supplies
the splitting-independence in every degree.

Source: derived here. -/
theorem nativeHomologyCoefficientComplexIso_eq (s t : Splitting K)
    (F : C ⥤ D) [F.Additive] :
    s.nativeHomologyCoefficientComplexIso F = t.nativeHomologyCoefficientComplexIso F := by
  apply Iso.ext
  apply HomologicalComplex.hom_ext
  intro i
  change (s.mapHomologyIso F i).inv = (t.mapHomologyIso F i).inv
  rw [mapHomologyIso_eq s t F i]

/-- **The original native homology inclusion is preserved by coefficients.**
For abelian \(C,D\), arbitrary \(K,s\), and additive \(F\), the actual
maps satisfy \(j_{F(s)}\kappa_{F,s}=F(j_s)\). The proof uses the original
canonical homology-inclusion component theorem.

Source: derived here. -/
@[reassoc]
theorem nativeHomologyCoefficientComplexIso_inclusion (s : Splitting K)
    (F : C ⥤ D) [F.Additive] :
    (s.nativeHomologyCoefficientComplexIso F).hom ≫ (s.map F).homologyInclusion =
      (F.mapHomologicalComplex c).map s.homologyInclusion := by
  apply HomologicalComplex.hom_ext
  intro i
  letI := s.preservesLeftHomologyOf F i
  change (s.mapHomologyIso F i).inv ≫ (s.map F).homologyInclusionComponent i =
    F.map (s.homologyInclusionComponent i)
  exact homologyInclusionComponent_map s F i

/-- **The original projection-inclusion product is the existing normalized projector.**
For a shape-\(c\) complex \(K\) with splitting \(s\) in abelian \(C\),
\(j_sp_s=P_s\). Both sides use the original native splitting maps and the
existing normalized chain projector.

Source: derived here. -/
theorem nativeHomologyProjectionInclusion_projector (s : Splitting K) :
    s.homologyProjection ≫ s.homologyInclusion = s.normalizedHomologyProjector := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [HomologicalComplex.comp_f, homologyProjection_f, homologyInclusion_f,
    normalizedHomologyProjector_f_eq_pointwise]
  exact Category.assoc _ _ _

/-- **The original native homology projection is preserved by coefficients.**
For abelian \(C,D\), arbitrary \(K,s\), and additive \(F\),
\(\kappa_{F,s}F(p_s)=p_{F(s)}\). This follows from the inclusion square,
the native normalized-projector map theorem, and the original retract identity.

Source: derived here. -/
@[reassoc]
theorem nativeHomologyCoefficientComplexIso_projection (s : Splitting K)
    (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).map s.homologyProjection ≫
        (s.nativeHomologyCoefficientComplexIso F).hom = (s.map F).homologyProjection := by
  have h : ((F.mapHomologicalComplex c).map s.homologyProjection ≫
        (s.nativeHomologyCoefficientComplexIso F).hom) ≫ (s.map F).homologyInclusion =
      (s.map F).homologyProjection ≫ (s.map F).homologyInclusion := by
    rw [Category.assoc, nativeHomologyCoefficientComplexIso_inclusion, ← Functor.map_comp,
      nativeHomologyProjectionInclusion_projector, nativeHomologyProjectionInclusion_projector,
      normalizedHomologyProjector_map]
  calc
    _ = (((F.mapHomologicalComplex c).map s.homologyProjection ≫
          (s.nativeHomologyCoefficientComplexIso F).hom) ≫ (s.map F).homologyInclusion) ≫
            (s.map F).homologyProjection := by
      rw [Category.assoc, homologyInclusion_homologyProjection, Category.comp_id]
    _ = ((s.map F).homologyProjection ≫ (s.map F).homologyInclusion) ≫
        (s.map F).homologyProjection := by rw [h]
    _ = (s.map F).homologyProjection := by
      rw [Category.assoc, homologyInclusion_homologyProjection, Category.comp_id]

/-- **Arbitrary original complex maps preserve the native coefficient complex iso.**
Let \(K,L\) have shape \(c\) in abelian \(C\), with actual splittings
\(s,t\) and any complex map \(\phi:K\to L\). For additive \(F:C\to D\),
the original native zero-complex maps commute with \(\kappa_{F,s},\kappa_{F,t}\),
without compatibility of \(\phi\) with chosen reverse-degree components.

Source: derived here. -/
theorem nativeHomologyCoefficientComplexIso_source_naturality
    (s : Splitting K) (t : Splitting L) (φ : K ⟶ L) (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).map (homologyZeroComplexMap φ) ≫
        (t.nativeHomologyCoefficientComplexIso F).hom =
      (s.nativeHomologyCoefficientComplexIso F).hom ≫
        homologyZeroComplexMap ((F.mapHomologicalComplex c).map φ) := by
  apply HomologicalComplex.hom_ext
  intro i
  change F.map (homologyMap φ i) ≫ (t.mapHomologyIso F i).inv =
    (s.mapHomologyIso F i).inv ≫ homologyMap ((F.mapHomologicalComplex c).map φ) i
  apply (cancel_mono (t.mapHomologyIso F i).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    mapHomologyIso_naturality s t φ F i, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **Arbitrary coefficient transformations preserve the native coefficient complex iso.**
For abelian \(C,D\), arbitrary \(K,s\), additive \(F,G:C\to D\), and any
\(\tau:F\to G\), the native maps on \(F(H^0K)\), \(G(H^0K)\),
\(H^0(FK)\), and \(H^0(GK)\) commute with \(\kappa_{F,s},\kappa_{G,s}\).
The ordinary homology comparison is the existing canonical one.

Source: derived here. -/
theorem nativeHomologyCoefficientComplexIso_coefficient_naturality (s : Splitting K)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) :
    (NatTrans.mapHomologicalComplex τ c).app (homologyZeroComplex K) ≫
        (s.nativeHomologyCoefficientComplexIso G).hom =
      (s.nativeHomologyCoefficientComplexIso F).hom ≫
        homologyZeroComplexMap ((NatTrans.mapHomologicalComplex τ c).app K) := by
  apply HomologicalComplex.hom_ext
  intro i
  letI := s.preservesLeftHomologyOf F i
  letI := s.preservesRightHomologyOf F i
  letI := s.preservesLeftHomologyOf G i
  letI := s.preservesRightHomologyOf G i
  change τ.app (K.homology i) ≫ (s.mapHomologyIso G i).inv =
    (s.mapHomologyIso F i).inv ≫ homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i
  have h : homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i =
      (s.mapHomologyIso F i).hom ≫ τ.app (K.homology i) ≫ (s.mapHomologyIso G i).inv := by
    exact ShortComplex.homologyMap_mapNatTrans (S := K.sc i) (F := F) (G := G) τ
  rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **The original homology projection has its coefficient-transformation square.**
For actual \(K,s\), additive \(F,G\) between abelian categories, and any
\(\tau:F\to G\), the native map \(\tau_K:FK\to GK\) and its native
homology-zero-complex map commute with the two original projections.

Source: derived here. -/
@[reassoc]
theorem nativeHomologyProjection_coefficient_naturality (s : Splitting K)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) :
    (s.map F).homologyProjection ≫
        homologyZeroComplexMap ((NatTrans.mapHomologicalComplex τ c).app K) =
      (NatTrans.mapHomologicalComplex τ c).app K ≫ (s.map G).homologyProjection := by
  rw [← nativeHomologyCoefficientComplexIso_projection s F,
    ← nativeHomologyCoefficientComplexIso_projection s G, Category.assoc,
    ← nativeHomologyCoefficientComplexIso_coefficient_naturality,
    ← Category.assoc, NatTrans.mapHomologicalComplex_naturality, Category.assoc]

/-- **The reverse native homology inclusions have the coefficient-transformation square.**
For abelian \(C,D\), arbitrary \(K,s\), additive \(F,G\), and any
\(\tau:F\to G\), the native homology-zero-complex map and \(\tau_K\)
commute with the two original inclusions.

Source: derived here. -/
@[reassoc]
theorem nativeHomologyInclusion_coefficient_naturality (s : Splitting K)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) :
    homologyZeroComplexMap ((NatTrans.mapHomologicalComplex τ c).app K) ≫
        (s.map G).homologyInclusion =
      (s.map F).homologyInclusion ≫ (NatTrans.mapHomologicalComplex τ c).app K := by
  apply (cancel_epi (s.nativeHomologyCoefficientComplexIso F).hom).mp
  rw [← Category.assoc, ← nativeHomologyCoefficientComplexIso_coefficient_naturality,
    Category.assoc, nativeHomologyCoefficientComplexIso_inclusion,
    ← NatTrans.mapHomologicalComplex_naturality, ← Category.assoc,
    nativeHomologyCoefficientComplexIso_inclusion]

end HomologicalComplex.Splitting
