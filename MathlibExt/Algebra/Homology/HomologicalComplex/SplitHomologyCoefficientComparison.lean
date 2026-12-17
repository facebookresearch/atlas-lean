/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingHomologyImageCoefficients
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Additive coefficients on the ordinary homology of a split complex

Let \(K\) have an actual splitting \(s\) in abelian \(C\). Its existing
native homotopy equivalence to the zero-differential image \(I_s\) gives
\(H_i(K)\cong (I_s)_i\). For additive \(F:C\to D\) between abelian
categories, the actual image comparison then gives
\(F(H_i(K))\cong H_i(F(K))\).

The comparison is constructed from the original homotopy equivalence, its
zero-differential homology chart, and the native retract comparison. It is
natural in arbitrary coefficient transformations and original complex maps
compatible with the given splittings. The hypotheses include neither global
homology preservation by \(F\) nor a proposed homology isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w

namespace HomologicalComplex.Splitting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I} {K L : HomologicalComplex C c}

private def zeroDifferentialHomologyChart (A : HomologicalComplex C c)
    (hA : ∀ i j, A.d i j = 0) (i : I) : A.homology i ≅ A.X i :=
  (A.isoHomologyπ (c.prev i) i rfl (hA _ _)).symm ≪≫
    A.iCyclesIso i (c.next i) rfl (hA _ _)

private theorem zeroDifferentialHomologyChart_projection (A : HomologicalComplex C c)
    (hA : ∀ i j, A.d i j = 0) (i : I) :
    A.homologyπ i ≫ (zeroDifferentialHomologyChart A hA i).hom = A.iCycles i := by
  change A.homologyπ i ≫
      ((A.isoHomologyπ (c.prev i) i rfl (hA _ _)).inv ≫
        (A.iCyclesIso i (c.next i) rfl (hA _ _)).hom) = A.iCycles i
  rw [← Category.assoc, A.isoHomologyπ_hom_inv_id, Category.id_comp]
  rfl

private theorem zeroDifferentialHomologyChart_naturality
    {A B : HomologicalComplex C c} (hA : ∀ i j, A.d i j = 0)
    (hB : ∀ i j, B.d i j = 0) (φ : A ⟶ B) (i : I) :
    homologyMap φ i ≫ (zeroDifferentialHomologyChart B hB i).hom =
      (zeroDifferentialHomologyChart A hA i).hom ≫ φ.f i := by
  apply (cancel_epi (A.homologyπ i)).mp
  calc
    _ = cyclesMap φ i ≫
        (B.homologyπ i ≫ (zeroDifferentialHomologyChart B hB i).hom) := by
      rw [← Category.assoc, homologyπ_naturality, Category.assoc]
    _ = A.iCycles i ≫ φ.f i := by
      rw [zeroDifferentialHomologyChart_projection, cyclesMap_i]
    _ = A.homologyπ i ≫
        ((zeroDifferentialHomologyChart A hA i).hom ≫ φ.f i) := by
      rw [← Category.assoc, zeroDifferentialHomologyChart_projection]

/-- **The actual split homology is the term of its native image model.** For
abelian \(C\), a shape-\(c\) complex \(K\), splitting \(s\), and degree
\(i\), the existing native homotopy equivalence gives
\(a_s:H_i(K)\cong(I_s)_i\), followed by the original zero-differential
homology chart. The model is the categorical image of the existing projector.

Source: derived here. -/
def homologyImageIso (s : Splitting K) (i : I) :
    K.homology i ≅ (homologyImageModel s).X i :=
  (homologyImageEquiv s).toHomologyIso i ≪≫
    zeroDifferentialHomologyChart (homologyImageModel s) (homologyImageModel_d s) i

/-- **Compatible original maps preserve the actual split homology chart.**
Let \(K,L\) have shape \(c\) in abelian \(C\), with splittings \(s,t\)
and compatible \(\phi:K\to L\). For every \(i\),
\(a_tH_i(\phi)=I(\phi)_ia_s\), using the native homology and image maps.

Source: derived here. -/
theorem homologyImageIso_naturality {s : Splitting K} {t : Splitting L}
    {φ : K ⟶ L} (h : Compatible s t φ) (i : I) :
    homologyMap φ i ≫ (homologyImageIso t i).hom =
      (homologyImageIso s i).hom ≫ (homologyImageMap h).f i := by
  change homologyMap φ i ≫
      (homologyMap (factorThruImage (homologyProjector t)) i ≫
        (zeroDifferentialHomologyChart _ (homologyImageModel_d t) i).hom) =
    (homologyMap (factorThruImage (homologyProjector s)) i ≫
      (zeroDifferentialHomologyChart _ (homologyImageModel_d s) i).hom) ≫
        (homologyImageMap h).f i
  calc
    _ = homologyMap (φ ≫ factorThruImage (homologyProjector t)) i ≫
        (zeroDifferentialHomologyChart _ (homologyImageModel_d t) i).hom := by
      rw [homologyMap_comp, Category.assoc]
    _ = homologyMap (factorThruImage (homologyProjector s) ≫ homologyImageMap h) i ≫
        (zeroDifferentialHomologyChart _ (homologyImageModel_d t) i).hom := by
      rw [homologyImageMap_factor]
    _ = homologyMap (factorThruImage (homologyProjector s)) i ≫
        ((zeroDifferentialHomologyChart _ (homologyImageModel_d s) i).hom ≫
          (homologyImageMap h).f i) := by
      rw [homologyMap_comp, Category.assoc, zeroDifferentialHomologyChart_naturality]
    _ = _ := by rw [Category.assoc]

/-- **Additive coefficients preserve the actual ordinary homology of a split complex.**
For abelian \(C,D\), arbitrary-shape \(K\), splitting \(s\), degree \(i\),
and additive \(F:C\to D\), define
\(\chi_{F,s}=a_{F(s)}^{-1}(u_F)_iF(a_s):F(H_i(K))\cong H_i(F(K))\).
Every factor is constructed from the original splitting and native image maps.

Source: derived here. -/
def splitHomologyCoefficientIso (s : Splitting K) (F : C ⥤ D) [F.Additive] (i : I) :
    F.obj (K.homology i) ≅ ((F.mapHomologicalComplex c).obj K).homology i :=
  F.mapIso (homologyImageIso s i) ≪≫
    ((HomologicalComplex.eval D c i).mapIso (homologyImageCoefficientIso s F) ≪≫
      (homologyImageIso (s.map F) i).symm)

/-- **The split homology comparison retains its original image chart.** With
abelian \(C,D\), arbitrary \(K,s,i\), and additive \(F\),
\(a_{F(s)}\chi_{F,s}=(u_F)_iF(a_s)\). This equality characterizes the actual
comparison by the native image model rather than a replacement homology object.

Source: derived here. -/
@[reassoc]
theorem splitHomologyCoefficientIso_image (s : Splitting K) (F : C ⥤ D)
    [F.Additive] (i : I) :
    (splitHomologyCoefficientIso s F i).hom ≫ (homologyImageIso (s.map F) i).hom =
      F.map (homologyImageIso s i).hom ≫ (homologyImageCoefficientIso s F).hom.f i := by
  change (F.map (homologyImageIso s i).hom ≫
      ((homologyImageCoefficientIso s F).hom.f i ≫
        (homologyImageIso (s.map F) i).inv)) ≫ (homologyImageIso (s.map F) i).hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Compatible source maps preserve the actual split homology comparison.**
For same-shape \(K,L\) in abelian \(C\), compatible splittings \(s,t\)
and \(\phi:K\to L\), and additive \(F:C\to D\) into abelian \(D\),
\(\chi_{F,t}F(H_i(\phi))=H_i(F(\phi))\chi_{F,s}\) for every \(i\).

Source: derived here. -/
theorem splitHomologyCoefficientIso_source_naturality
    {s : Splitting K} {t : Splitting L} {φ : K ⟶ L} (h : Compatible s t φ)
    (F : C ⥤ D) [F.Additive] (i : I) :
    F.map (homologyMap φ i) ≫ (splitHomologyCoefficientIso t F i).hom =
      (splitHomologyCoefficientIso s F i).hom ≫
        homologyMap ((F.mapHomologicalComplex c).map φ) i := by
  have hu : F.map ((homologyImageMap h).f i) ≫ (homologyImageCoefficientIso t F).hom.f i =
      (homologyImageCoefficientIso s F).hom.f i ≫ (homologyImageMap (h.map F)).f i := by
    have h' := congrArg
      (fun f : (F.mapHomologicalComplex c).obj (homologyImageModel s) ⟶
        homologyImageModel (t.map F) => f.f i)
      (homologyImageCoefficientIso_hom_source_naturality h F)
    simpa only [HomologicalComplex.comp_f] using h'
  apply (cancel_mono (homologyImageIso (t.map F) i).hom).mp
  calc
    _ = F.map (homologyMap φ i) ≫
        (F.map (homologyImageIso t i).hom ≫ (homologyImageCoefficientIso t F).hom.f i) := by
      rw [Category.assoc, splitHomologyCoefficientIso_image]
    _ = F.map (homologyImageIso s i).hom ≫
        (F.map ((homologyImageMap h).f i) ≫ (homologyImageCoefficientIso t F).hom.f i) := by
      rw [← Category.assoc, ← F.map_comp, homologyImageIso_naturality,
        F.map_comp, Category.assoc]
    _ = (F.map (homologyImageIso s i).hom ≫
        (homologyImageCoefficientIso s F).hom.f i) ≫
          (homologyImageMap (h.map F)).f i := by rw [hu, Category.assoc]
    _ = ((splitHomologyCoefficientIso s F i).hom ≫
        (homologyImageIso (s.map F) i).hom) ≫ (homologyImageMap (h.map F)).f i := by
      rw [splitHomologyCoefficientIso_image]
    _ = ((splitHomologyCoefficientIso s F i).hom ≫
        homologyMap ((F.mapHomologicalComplex c).map φ) i) ≫
          (homologyImageIso (t.map F) i).hom := by
      rw [Category.assoc, ← homologyImageIso_naturality (h.map F) i, ← Category.assoc]

/-- **Compatible source maps preserve the reverse ordinary homology comparison.**
Let \(K,L\) have shape \(c\) in abelian \(C\), with splittings \(s,t\)
and compatible \(\phi\), and let \(F:C\to D\) be additive with abelian
\(D\). Then \(F(H_i\phi)\chi_{F,s}^{-1}
=\chi_{F,t}^{-1}H_i(F\phi)\) on the original homology objects.

Source: derived here. -/
theorem splitHomologyCoefficientIso_source_inv_naturality
    {s : Splitting K} {t : Splitting L} {φ : K ⟶ L} (h : Compatible s t φ)
    (F : C ⥤ D) [F.Additive] (i : I) :
    (splitHomologyCoefficientIso s F i).inv ≫ F.map (homologyMap φ i) =
      homologyMap ((F.mapHomologicalComplex c).map φ) i ≫
        (splitHomologyCoefficientIso t F i).inv := by
  apply (cancel_mono (splitHomologyCoefficientIso t F i).hom).mp
  rw [Category.assoc, splitHomologyCoefficientIso_source_naturality,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **Arbitrary coefficient maps preserve the actual split homology comparison.**
Let \(C,D\) be abelian, \(K\) have arbitrary shape with splitting \(s\),
and \(F,G:C\to D\) be additive with any \(\tau:F\to G\). For every \(i\),
\(\chi_{G,s}\tau_{H_iK}=H_i(\tau_K)\chi_{F,s}\), where \(\tau_K\)
is the native coefficient map on the original complex.

Source: derived here. -/
theorem splitHomologyCoefficientIso_coefficient_naturality (s : Splitting K)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I) :
    τ.app (K.homology i) ≫ (splitHomologyCoefficientIso s G i).hom =
      (splitHomologyCoefficientIso s F i).hom ≫
        homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i := by
  have hu : (homologyImageCoefficientIso s F).hom.f i ≫
        (homologyImageMap (compatible_coefficient s F G τ)).f i =
      τ.app ((homologyImageModel s).X i) ≫ (homologyImageCoefficientIso s G).hom.f i := by
    have h' := congrArg
      (fun f : (F.mapHomologicalComplex c).obj (homologyImageModel s) ⟶
        homologyImageModel (s.map G) => f.f i)
      (homologyImageCoefficientIso_hom_coefficient_naturality s F G τ)
    simpa only [HomologicalComplex.comp_f] using h'
  apply (cancel_mono (homologyImageIso (s.map G) i).hom).mp
  calc
    _ = τ.app (K.homology i) ≫
        (G.map (homologyImageIso s i).hom ≫ (homologyImageCoefficientIso s G).hom.f i) := by
      rw [Category.assoc, splitHomologyCoefficientIso_image]
    _ = F.map (homologyImageIso s i).hom ≫
        (τ.app ((homologyImageModel s).X i) ≫
          (homologyImageCoefficientIso s G).hom.f i) := by
      rw [← Category.assoc, ← τ.naturality (homologyImageIso s i).hom, Category.assoc]
    _ = (F.map (homologyImageIso s i).hom ≫
        (homologyImageCoefficientIso s F).hom.f i) ≫
          (homologyImageMap (compatible_coefficient s F G τ)).f i := by
      rw [← hu, Category.assoc]
    _ = ((splitHomologyCoefficientIso s F i).hom ≫
        (homologyImageIso (s.map F) i).hom) ≫
          (homologyImageMap (compatible_coefficient s F G τ)).f i := by
      rw [splitHomologyCoefficientIso_image]
    _ = ((splitHomologyCoefficientIso s F i).hom ≫
        homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i) ≫
          (homologyImageIso (s.map G) i).hom := by
      rw [Category.assoc,
        ← homologyImageIso_naturality (compatible_coefficient s F G τ) i,
        ← Category.assoc]

/-- **Inverse naturality on the actual ordinary homology objects.** For
abelian \(C,D\), arbitrary \(K,s,i\), additive \(F,G\), and any
\(\tau:F\to G\), the reverse split homology comparisons satisfy
\(\chi_{G,s}^{-1}H_i(\tau_K)=\tau_{H_iK}\chi_{F,s}^{-1}\).

Source: derived here. -/
theorem splitHomologyCoefficientIso_coefficient_inv_naturality (s : Splitting K)
    (F G : C ⥤ D) [F.Additive] [G.Additive] (τ : F ⟶ G) (i : I) :
    homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i ≫
        (splitHomologyCoefficientIso s G i).inv =
      (splitHomologyCoefficientIso s F i).inv ≫ τ.app (K.homology i) := by
  apply (cancel_epi (splitHomologyCoefficientIso s F i).hom).mp
  rw [← Category.assoc, ← splitHomologyCoefficientIso_coefficient_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

end HomologicalComplex.Splitting
