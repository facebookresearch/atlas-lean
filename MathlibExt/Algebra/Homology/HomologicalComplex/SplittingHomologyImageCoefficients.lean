/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingHomologyImageNaturality

/-!
# Additive transport of the actual split homology image

Let \(K\) have a splitting \(s\) in an abelian category \(C\). Write
\(I_s=\operatorname{im}p_s\) for its existing native homology image, with
projection \(e_s\) and inclusion \(m_s\). For additive \(F:C\to D\)
between abelian categories, the original retract identities give actual maps
\(u_F=e_{F(s)}F(m_s)\) and \(v_F=F(e_s)m_{F(s)}\).

These are inverse maps \(F(I_s)\cong I_{F(s)}\). Their inclusion and
projection equations characterize them. They commute with arbitrary
coefficient transformations and original splitting-compatible complex maps.
The construction preserves the native image objects, including their zero
differentials, and assumes no preservation of all images or exactness of \(F\).

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex.Splitting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I} {K L : HomologicalComplex C c}

/-- **The original inclusion gives the coefficient image comparison.** For
abelian \(C,D\), an arbitrary-shape complex \(K\), a splitting \(s\), and
additive \(F:C\to D\), define
\(u_F=e_{F(s)}\circ F(m_s):F(I_s)\to I_{F(s)}\), using the existing
native image inclusion and projection.

Source: derived here. -/
def homologyImageCoefficientHom (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).obj (homologyImageModel s) ⟶
      homologyImageModel (s.map F) :=
  (F.mapHomologicalComplex c).map (image.ι (homologyProjector s)) ≫
    factorThruImage (homologyProjector (s.map F))

/-- **The original projection gives the reverse coefficient image comparison.**
For abelian \(C,D\), arbitrary shape \(c\), original \(K,s\), and additive
\(F:C\to D\), define
\(v_F=F(e_s)\circ m_{F(s)}:I_{F(s)}\to F(I_s)\) on those same images.

Source: derived here. -/
def homologyImageCoefficientInv (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    homologyImageModel (s.map F) ⟶
      (F.mapHomologicalComplex c).obj (homologyImageModel s) :=
  image.ι (homologyProjector (s.map F)) ≫
    (F.mapHomologicalComplex c).map (factorThruImage (homologyProjector s))

/-- **The forward comparison preserves the original inclusion.** For a split
shape-\(c\) complex \(K\) in abelian \(C\) and additive \(F:C\to D\),
the original maps satisfy \(m_{F(s)}u_F=F(m_s)\).

Source: derived here. -/
@[reassoc]
theorem homologyImageCoefficientHom_ι (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    homologyImageCoefficientHom s F ≫ image.ι (homologyProjector (s.map F)) =
      (F.mapHomologicalComplex c).map (image.ι (homologyProjector s)) := by
  rw [homologyImageCoefficientHom, Category.assoc, image.fac, ← map_homologyProjector s F,
    ← Functor.map_comp, homologyImageModel_ι_projector]

/-- **The forward comparison preserves the original epic projection.** For
abelian \(C,D\), arbitrary-shape \(K\), splitting \(s\), and additive
\(F:C\to D\), one has \(u_FF(e_s)=e_{F(s)}\) on the native images.

Source: derived here. -/
@[reassoc]
theorem homologyImageCoefficientHom_factor (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).map (factorThruImage (homologyProjector s)) ≫
        homologyImageCoefficientHom s F =
      factorThruImage (homologyProjector (s.map F)) := by
  rw [homologyImageCoefficientHom, ← Category.assoc, ← Functor.map_comp,
    image.fac, map_homologyProjector, homologyImageModel_projector_factor]

/-- **The reverse comparison preserves the original epic projection.** For
the actual \(K,s,F\) in abelian \(C,D\), the native projection satisfies
\(v_Fe_{F(s)}=F(e_s)\). No epic-image preservation hypothesis is used.

Source: derived here. -/
@[reassoc]
theorem homologyImageCoefficientInv_factor (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    factorThruImage (homologyProjector (s.map F)) ≫ homologyImageCoefficientInv s F =
      (F.mapHomologicalComplex c).map (factorThruImage (homologyProjector s)) := by
  rw [homologyImageCoefficientInv, ← Category.assoc, image.fac,
    ← map_homologyProjector s F, ← Functor.map_comp, homologyImageModel_projector_factor]

/-- **The reverse comparison preserves the original inclusion.** For the
split arbitrary-shape \(K\) and additive \(F\) between abelian categories,
\(F(m_s)v_F=m_{F(s)}\) on the original native image objects.

Source: derived here. -/
@[reassoc]
theorem homologyImageCoefficientInv_ι (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    homologyImageCoefficientInv s F ≫
        (F.mapHomologicalComplex c).map (image.ι (homologyProjector s)) =
      image.ι (homologyProjector (s.map F)) := by
  rw [homologyImageCoefficientInv, Category.assoc, ← Functor.map_comp,
    image.fac, map_homologyProjector, homologyImageModel_ι_projector]

/-- **The two actual coefficient comparisons are inverse.** For abelian
\(C,D\), arbitrary shape \(c\), original \(K,s\), and additive \(F\),
\(v_Fu_F=1_{F(I_s)}\) and \(u_Fv_F=1_{I_{F(s)}}\). Both identities
follow from the original retract and its native image projection.

Source: derived here. -/
theorem homologyImageCoefficient_inverse_laws (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    homologyImageCoefficientHom s F ≫ homologyImageCoefficientInv s F = 𝟙 _ ∧
      homologyImageCoefficientInv s F ≫ homologyImageCoefficientHom s F = 𝟙 _ := by
  constructor
  · calc
      _ = (homologyImageCoefficientHom s F ≫ image.ι (homologyProjector (s.map F))) ≫
          (F.mapHomologicalComplex c).map (factorThruImage (homologyProjector s)) := by
        rw [homologyImageCoefficientInv, Category.assoc]
      _ = (F.mapHomologicalComplex c).map (image.ι (homologyProjector s)) ≫
          (F.mapHomologicalComplex c).map (factorThruImage (homologyProjector s)) := by
        rw [homologyImageCoefficientHom_ι]
      _ = 𝟙 _ := by
        rw [← Functor.map_comp, homologyImageModel_ι_factor, Functor.map_id]
  · rw [homologyImageCoefficientInv, Category.assoc, homologyImageCoefficientHom_factor,
      homologyImageModel_ι_factor]

/-- **The additive coefficient isomorphism of the actual homology image.**
For abelian \(C,D\), arbitrary shape \(c\), a splitting \(s\) of \(K\),
and additive \(F:C\to D\), the original retract constructs
\(F(I_s)\cong I_{F(s)}\). Its maps are the displayed \(u_F,v_F\), not
a chosen replacement model or a supplied comparison isomorphism.

Source: derived here. -/
def homologyImageCoefficientIso (s : Splitting K) (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).obj (homologyImageModel s) ≅
      homologyImageModel (s.map F) where
  hom := homologyImageCoefficientHom s F
  inv := homologyImageCoefficientInv s F
  hom_inv_id := (homologyImageCoefficient_inverse_laws s F).1
  inv_hom_id := (homologyImageCoefficient_inverse_laws s F).2

/-- **Arbitrary coefficient transformations preserve the forward comparison.**
Let \(C,D\) be abelian, \(K\) have shape \(c\) and splitting \(s\), and
let \(F,G:C\to D\) be additive with any \(\tau:F\to G\). The native
coefficient map on \(I_s\) and the actual image map on \(F(K)\to G(K)\)
commute with \(u_F,u_G\).

Source: derived here. -/
theorem homologyImageCoefficientIso_hom_coefficient_naturality (s : Splitting K)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) :
    (homologyImageCoefficientIso s F).hom ≫
        homologyImageMap (compatible_coefficient s F G τ) =
      (NatTrans.mapHomologicalComplex τ c).app (homologyImageModel s) ≫
        (homologyImageCoefficientIso s G).hom := by
  apply (cancel_mono (image.ι (homologyProjector (s.map G)))).mp
  change (homologyImageCoefficientHom s F ≫
      homologyImageMap (compatible_coefficient s F G τ)) ≫ image.ι _ =
    ((NatTrans.mapHomologicalComplex τ c).app (homologyImageModel s) ≫
      homologyImageCoefficientHom s G) ≫ image.ι _
  rw [Category.assoc, homologyImageMap_ι, ← Category.assoc,
    homologyImageCoefficientHom_ι, Category.assoc, homologyImageCoefficientHom_ι]
  exact NatTrans.mapHomologicalComplex_naturality τ (image.ι (homologyProjector s))

/-- **The reverse coefficient comparisons have the same native square.**
With abelian \(C,D\), arbitrary \(K,s\), additive \(F,G\), and any
\(\tau:F\to G\), the inverse coefficient comparisons commute with the
original native coefficient map and the actual image map of that square.

Source: derived here. -/
theorem homologyImageCoefficientIso_inv_coefficient_naturality (s : Splitting K)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) :
    homologyImageMap (compatible_coefficient s F G τ) ≫
        (homologyImageCoefficientIso s G).inv =
      (homologyImageCoefficientIso s F).inv ≫
        (NatTrans.mapHomologicalComplex τ c).app (homologyImageModel s) := by
  apply (cancel_epi (homologyImageCoefficientIso s F).hom).mp
  rw [← Category.assoc, homologyImageCoefficientIso_hom_coefficient_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- **Compatible original complex maps preserve the coefficient isomorphism.**
For same-shape \(K,L\) in abelian \(C\), splittings \(s,t\), compatible
\(\phi:K\to L\), and additive \(F:C\to D\) into abelian \(D\), the
native image maps of \(\phi,F(\phi)\) commute with \(u_{F,s},u_{F,t}\).

Source: derived here. -/
theorem homologyImageCoefficientIso_hom_source_naturality
    {s : Splitting K} {t : Splitting L} {φ : K ⟶ L} (h : Compatible s t φ)
    (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).map (homologyImageMap h) ≫
        (homologyImageCoefficientIso t F).hom =
      (homologyImageCoefficientIso s F).hom ≫ homologyImageMap (h.map F) := by
  apply (cancel_mono (image.ι (homologyProjector (t.map F)))).mp
  change ((F.mapHomologicalComplex c).map (homologyImageMap h) ≫
      homologyImageCoefficientHom t F) ≫ image.ι _ =
    (homologyImageCoefficientHom s F ≫ homologyImageMap (h.map F)) ≫ image.ι _
  rw [Category.assoc, homologyImageCoefficientHom_ι, ← Functor.map_comp,
    homologyImageMap_ι, Functor.map_comp, Category.assoc, homologyImageMap_ι,
    ← Category.assoc, homologyImageCoefficientHom_ι]

/-- **Compatible original complex maps preserve the reverse coefficient map.**
Under the same abelian-category, shape, splitting and compatible-\(\phi\)
hypotheses, the inverse maps \(v_{F,s},v_{F,t}\) commute with
\(I(F(\phi))\) and \(F(I(\phi))\).

Source: derived here. -/
theorem homologyImageCoefficientIso_inv_source_naturality
    {s : Splitting K} {t : Splitting L} {φ : K ⟶ L} (h : Compatible s t φ)
    (F : C ⥤ D) [F.Additive] :
    homologyImageMap (h.map F) ≫ (homologyImageCoefficientIso t F).inv =
      (homologyImageCoefficientIso s F).inv ≫
        (F.mapHomologicalComplex c).map (homologyImageMap h) := by
  apply (cancel_epi (homologyImageCoefficientIso s F).hom).mp
  rw [← Category.assoc, ← homologyImageCoefficientIso_hom_source_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- **The actual coefficient comparison preserves the zero-differential model.**
For abelian \(C,D\), arbitrary \(K,s\), and additive \(F:C\to D\), both
\(F(I_s)\) and \(I_{F(s)}\) have zero differentials. Thus the constructed
coefficient isomorphism is an isomorphism of the original native complexes.

Source: derived here. -/
theorem homologyImageCoefficient_zero_differentials (s : Splitting K) (F : C ⥤ D)
    [F.Additive] (i j : I) :
    ((F.mapHomologicalComplex c).obj (homologyImageModel s)).d i j = 0 ∧
      (homologyImageModel (s.map F)).d i j = 0 := by
  constructor
  · change F.map ((homologyImageModel s).d i j) = 0
    rw [homologyImageModel_d, Functor.map_zero]
  · exact homologyImageModel_d _ _ _

end HomologicalComplex.Splitting
