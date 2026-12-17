/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.ImageBoundaryJointCokernel
public import MathlibExt.CategoryTheory.Abelian.LeadingImageFiltrationGradeNaturality
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.ImageQuotient

/-!
# The actual boundary quotient of a leading image is the filtration grade

Let \(X\xrightarrow{f}Y\xrightarrow{\alpha}Z\) be exact in an abelian
category. Let \(b:W\to Y\) and \(j:Y\to H\) be the actual incoming boundary
and full-object map, with \((b,j)\) exact. The leading image maps epically to
the image-filtration grade. Its boundary cokernel is isomorphic to that grade.

The first comparison, from the boundary cokernel to the joint cokernel
\(\operatorname{coker}[f,b]\), uses the native image cokernel property.
The second is the existing public imageQuotientBiprodIso. Thus no new
image-quotient factory or assumed associated-grade isomorphism is introduced.
The original leading-image map is exactly the projection to this cokernel
followed by the constructed isomorphism.

The abelian-image variants retain the actual image functor used by leading
image cones, through its native canonical categorical-image isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **The public ordered image map is the native image precomposition map.**
For actual \(f:X\to Y,j:Y\to H\) in abelian \(C\), both maps
\(\operatorname{im}(j\circ f)\to\operatorname{im}(j)\) have the same composite
with the monic image inclusion. Hence the maps agree.

Source: derived here. -/
theorem imageCompMap_eq_nativePreComp {X Y H : C} (f : X ⟶ Y) (j : Y ⟶ H) :
    imageCompMap f j = image.preComp f j := by
  apply (cancel_mono (image.ι j)).1
  rw [imageCompMap_ι, image.preComp_ι]

/-- **The existing public image quotient is the same associated grade.**
For the same \(C,f,j\), the equality of the two actual image-step maps
induces the native cokernel isomorphism
\(\operatorname{coker}(\mathrm{imageCompMap}(f,j))\cong G(f,j)\).

Source: derived here. -/
def imageCompMapFiltrationGradeIso {X Y H : C} (f : X ⟶ Y) (j : Y ⟶ H) :
    cokernel (imageCompMap f j) ≅ imageFiltrationGrade f j :=
  cokernelIsoOfEq (imageCompMap_eq_nativePreComp f j)

/-- **The image-map identification retains the quotient projection.**
For the same \(C,f,j\), its forward map sends the actual public
cokernel projection to the native image-precomposition cokernel projection.

Source: derived here. -/
@[reassoc]
theorem imageCompMapFiltrationGradeIso_projection {X Y H : C}
    (f : X ⟶ Y) (j : Y ⟶ H) :
    cokernel.π (imageCompMap f j) ≫ (imageCompMapFiltrationGradeIso f j).hom =
      cokernel.π (image.preComp f j) :=
  π_comp_cokernelIsoOfEq_hom (imageCompMap_eq_nativePreComp f j)

private lemma imageQuotientBiprodIso_projection {X Y W H : C}
    (f : X ⟶ Y) (b : W ⟶ Y) (j : Y ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    cokernel.π (biprod.desc f b) ≫ (imageQuotientBiprodIso f b j hb hB).hom =
      factorThruImage j ≫ cokernel.π (imageCompMap f j) := by
  change cokernel.π (biprod.desc f b) ≫ imageQuotientForward f b j hb = _
  exact cokernel_π_imageQuotientForward f b j hb

variable (S : ShortComplex C) (hS : S.Exact) {W H : C}
  (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
  (hB : (ShortComplex.mk b j hb).Exact)

/-- **The actual leading-boundary cokernel is the image-filtration grade.**
Let \(C\) be abelian, \(S=(f,\alpha)\) exact, and \((b,j)\) an exact pair
on the same middle object \(Y=S.X_2\). Writing
\(e_\alpha:Y\twoheadrightarrow\operatorname{im}(\alpha)\),
\[
\operatorname{coker}(e_\alpha\circ b)\cong
\operatorname{coker}(\operatorname{im}(j\circ f)\to\operatorname{im}(j)).
\]
The maps are native cokernel descents composed with the existing public
image-quotient isomorphism. No resulting map or isomorphism is a hypothesis.

Source: derived here. -/
def leadingBoundaryFiltrationGradeIso :
    cokernel (b ≫ factorThruImage S.g) ≅ imageFiltrationGrade S.f j :=
  imageBoundaryJointCokernelIso S hS b ≪≫
    imageQuotientBiprodIso S.f b j hb hB ≪≫ imageCompMapFiltrationGradeIso S.f j

/-- **The constructed isomorphism retains the original full-object quotient map.**
For the same \(C,S,h_S,b,j,h_b,h_B\), if \(\theta\) is the displayed
isomorphism then \(\theta\circ\pi_{e_\alpha\circ b}\circ e_\alpha=\pi\circ e_j\).
The two image codomains are compared by this actual projection equation.

Source: derived here. -/
theorem leadingBoundaryFiltrationGradeIso_factor_projection :
    (factorThruImage S.g ≫ cokernel.π (b ≫ factorThruImage S.g)) ≫
        (leadingBoundaryFiltrationGradeIso S hS b j hb hB).hom =
      imageFiltrationGradeProjection S.f j := by
  change (factorThruImage S.g ≫ cokernel.π (b ≫ factorThruImage S.g)) ≫
      ((imageBoundaryJointCokernelIso S hS b).hom ≫
        (imageQuotientBiprodIso S.f b j hb hB).hom ≫
        (imageCompMapFiltrationGradeIso S.f j).hom) =
    factorThruImage j ≫ cokernel.π (image.preComp S.f j)
  rw [← Category.assoc, ← Category.assoc,
    imageBoundaryJointCokernelIso_hom_projection, imageQuotientBiprodIso_projection,
    Category.assoc, imageCompMapFiltrationGradeIso_projection]

/-- **The original leading-image comparison is the boundary quotient projection.**
For the same actual \(C,S,h_S,b,j,h_b,h_B\),
\[
\theta\circ\pi_{e_\alpha\circ b}=\lambda,
\]
where \(\lambda:\operatorname{im}(\alpha)\to G(S.f,j)\) is the
constructed epic comparison. This identifies its exact cokernel map.

Source: derived here. -/
@[reassoc]
theorem leadingBoundaryFiltrationGradeIso_projection :
    cokernel.π (b ≫ factorThruImage S.g) ≫
        (leadingBoundaryFiltrationGradeIso S hS b j hb hB).hom =
      leadingImageToFiltrationGrade S hS j := by
  apply (cancel_epi (factorThruImage S.g)).1
  simpa only [← Category.assoc, leadingImageToFiltrationGrade_projection] using
    leadingBoundaryFiltrationGradeIso_factor_projection S hS b j hb hB

/-- **The boundary quotient is the previously constructed leading-image descent.**
For the same \(C,S,h_S,b,j,h_b,h_B\), the isomorphism's forward map is
exactly the native descent of \(\lambda\) through the cokernel of \(be_\alpha\).
It is not a separate choice of comparison.

Source: derived here. -/
theorem leadingBoundaryFiltrationGradeIso_hom_eq_descent :
    (leadingBoundaryFiltrationGradeIso S hS b j hb hB).hom =
      boundaryImageCokernelToFiltrationGrade S hS j b hb :=
  boundaryImageCokernelToFiltrationGrade_unique S hS j b hb _
    (leadingBoundaryFiltrationGradeIso_projection S hS b j hb hB)

/-- **The actual boundary-image descent is invertible under the full exact pair.**
For the same abelian \(C\), exact \(S=(f,\alpha)\), and exact \((b,j)\),
the native descent from \(\operatorname{coker}(e_\alpha\circ b)\) to the
associated grade is the forward map of the constructed isomorphism.

Source: derived here. -/
theorem boundaryImageCokernelToFiltrationGrade_isIso
    (hB' : (ShortComplex.mk b j hb).Exact) :
    IsIso (boundaryImageCokernelToFiltrationGrade S hS j b hb) := by
  rw [← leadingBoundaryFiltrationGradeIso_hom_eq_descent S hS b j hb hB']
  infer_instance

/-- **The actual boundary and comparison form a short complex.**
For abelian \(C\), exact \(S=(f,\alpha)\), and \(b:W\to S.X_2\)
with \(jb=0\), the sequence
\[
W\xrightarrow{e_\alpha\circ b}\operatorname{im}(\alpha)
 \xrightarrow{\lambda}G(S.f,j)
\]
has zero composite by the constructed leading-image projection equation.

Source: derived here. -/
def leadingImageBoundarySequence : ShortComplex C :=
  ShortComplex.mk (b ≫ factorThruImage S.g) (leadingImageToFiltrationGrade S hS j)
    (boundary_comp_leadingImageToFiltrationGrade_zero S hS j b hb)

/-- **The actual leading-image comparison is a cokernel of its actual boundary arrow.**
For the same \(C,S,h_S,b,j,h_b\), assume the full pair \((b,j)\) is exact.
The native boundary quotient followed by the constructed grade isomorphism
is exactly \(\lambda\). Thus \(\lambda\) is the cokernel of \(e_\alpha\circ b\).
This is an earned universal property, not an output-map hypothesis.

Source: derived here. -/
def leadingImageBoundarySequence_isCokernel :
    IsColimit (CokernelCofork.ofπ (leadingImageToFiltrationGrade S hS j)
      (boundary_comp_leadingImageToFiltrationGrade_zero S hS j b hb)) :=
  IsCokernel.cokernelIso (b ≫ factorThruImage S.g)
    (leadingImageToFiltrationGrade S hS j) (cokernelIsCokernel _)
    (leadingBoundaryFiltrationGradeIso S hS b j hb hB)
    (leadingBoundaryFiltrationGradeIso_projection S hS b j hb hB)

/-- **The actual boundary image is exactly the kernel of the comparison.**
For abelian \(C\), exact \(S=(f,\alpha)\), and exact full pair \((b,j)\),
the displayed leading-image boundary sequence is exact:
\[
\operatorname{im}(e_\alpha\circ b)=\ker(\lambda).
\]
The proof uses the established native cokernel property of \(\lambda\).

Source: derived here. -/
theorem leadingImageBoundarySequence_exact
    (hB' : (ShortComplex.mk b j hb).Exact) :
    (leadingImageBoundarySequence S hS b j hb).Exact :=
  ShortComplex.exact_of_g_is_cokernel _
    (leadingImageBoundarySequence_isCokernel S hS b j hb hB')

/-- **The actual boundary image has the canonical kernel isomorphism.**
For the same \(C,S,h_S,b,j,h_b\) and exact \((b,j)\), exactness gives
\[
\operatorname{im}(e_\alpha\circ b)\cong\ker(\lambda).
\]
Its forward map is the native image-to-kernel morphism of the original
boundary/comparison pair; no kernel identification is an input.

Source: derived here. -/
def leadingImageBoundaryKernelIso :
    (imageSubobject (b ≫ factorThruImage S.g) : C) ≅
      (kernelSubobject (leadingImageToFiltrationGrade S hS j) : C) := by
  letI : IsIso (imageToKernel (b ≫ factorThruImage S.g)
      (leadingImageToFiltrationGrade S hS j)
      (boundary_comp_leadingImageToFiltrationGrade_zero S hS j b hb)) :=
    (leadingImageBoundarySequence_exact S hS b j hb hB).isIso_imageToKernel
  exact asIso (imageToKernel (b ≫ factorThruImage S.g)
    (leadingImageToFiltrationGrade S hS j)
    (boundary_comp_leadingImageToFiltrationGrade_zero S hS j b hb))

/-- **The actual boundary image and comparison kernel are the same native subobject.**
For the same abelian \(C\), exact \(S=(f,\alpha)\), and exact \((b,j)\),
the native image subobject of \(e_\alpha\circ b\) equals the native kernel
subobject of \(\lambda\), both in the original leading image.
This is the subobject characteristic of the constructed filtration quotient.

Source: derived here. -/
theorem leadingImageBoundarySubobjects_eq
    (hB' : (ShortComplex.mk b j hb).Exact) :
    imageSubobject (b ≫ factorThruImage S.g) =
      kernelSubobject (leadingImageToFiltrationGrade S hS j) :=
  (ShortComplex.exact_iff_image_eq_kernel _).1
    (leadingImageBoundarySequence_exact S hS b j hb hB')

section AbelianImage

/-- **The native abelian and categorical image projections agree under their canonical iso.**
For \(f:X\to Y\) in abelian \(C\), the native canonical isomorphism
\(\operatorname{im}_{\mathrm{Ab}}(f)\cong\operatorname{im}(f)\)
sends the original abelian image projection to the categorical one.

Source: derived here. -/
@[reassoc]
theorem abelianFactorThruImage_comp_categoricalImageIso {X Y : C} (f : X ⟶ Y) :
    Abelian.factorThruImage f ≫ (Abelian.imageIsoImage f).hom = factorThruImage f := by
  apply (cancel_mono (image.ι f)).1
  rw [Category.assoc, Abelian.imageIsoImage_hom_comp_image_ι]
  change Abelian.factorThruImage f ≫ Abelian.image.ι f =
    factorThruImage f ≫ image.ι f
  rw [Abelian.image.fac, image.fac]

/-- **The actual abelian leading image maps to the same associated grade.**
For abelian \(C\), exact \(S=(f,\alpha)\), and actual \(j:S.X_2\to H\),
the native canonical image isomorphism followed by \(\lambda\) defines
\(\operatorname{im}_{\mathrm{Ab}}(\alpha)\to G(S.f,j)\).
This is the image object used by the original leading-image cone.

Source: derived here. -/
def leadingAbelianImageToFiltrationGrade :
    Abelian.image S.g ⟶ imageFiltrationGrade S.f j :=
  (Abelian.imageIsoImage S.g).hom ≫ leadingImageToFiltrationGrade S hS j

/-- **The abelian leading-image comparison retains the actual original projection.**
For the same \(C,S,h_S,j\), its composite with
\(e_\alpha^{\mathrm{Ab}}\) is the original grade projection \(\pi\circ e_j\).

Source: derived here. -/
@[reassoc]
theorem leadingAbelianImageToFiltrationGrade_projection :
    Abelian.factorThruImage S.g ≫ leadingAbelianImageToFiltrationGrade S hS j =
      imageFiltrationGradeProjection S.f j := by
  dsimp only [leadingAbelianImageToFiltrationGrade]
  rw [← Category.assoc, abelianFactorThruImage_comp_categoricalImageIso,
    leadingImageToFiltrationGrade_projection]

/-- **The abelian leading-image comparison is epic.**
For the same \(C,S,h_S,j\), it is the canonical image isomorphism followed
by the already epic categorical leading-image comparison.

Source: derived here. -/
instance leadingAbelianImageToFiltrationGrade_epi :
    Epi (leadingAbelianImageToFiltrationGrade S hS j) := by
  dsimp only [leadingAbelianImageToFiltrationGrade]
  infer_instance

/-- **The two actual boundary-image cokernels are canonically isomorphic.**
For abelian \(C\), exact \(S\), and \(b:W\to S.X_2\), the native image
isomorphism sends \(be_\alpha^{\mathrm{Ab}}\) to \(be_\alpha\).
The native cokernel functor therefore gives their canonical isomorphism.

Source: derived here. -/
def abelianLeadingBoundaryCokernelIso :
    cokernel (b ≫ Abelian.factorThruImage S.g) ≅
      cokernel (b ≫ factorThruImage S.g) :=
  cokernel.mapIso _ _ (Iso.refl W) (Abelian.imageIsoImage S.g) (by
    simp only [Iso.refl_hom, Category.id_comp, Category.assoc,
      abelianFactorThruImage_comp_categoricalImageIso])

/-- **The boundary-cokernel image isomorphism retains both native projections.**
For the same \(C,S,b\), its forward map sends the abelian boundary projection
to the categorical boundary projection after the native image isomorphism.

Source: derived here. -/
@[reassoc]
theorem abelianLeadingBoundaryCokernelIso_projection :
    cokernel.π (b ≫ Abelian.factorThruImage S.g) ≫
        (abelianLeadingBoundaryCokernelIso S b).hom =
      (Abelian.imageIsoImage S.g).hom ≫ cokernel.π (b ≫ factorThruImage S.g) := by
  change cokernel.π _ ≫ cokernel.map _ _ (𝟙 W) (Abelian.imageIsoImage S.g).hom _ = _
  exact cokernel.π_map _ _ _ _ _

/-- **The original abelian leading-boundary quotient is the associated filtration grade.**
For the same abelian \(C\), exact \(S=(f,\alpha)\), and exact \((b,j)\),
\[
\operatorname{coker}(e_\alpha\circ b^{\mathrm{Ab}})\cong G(S.f,j).
\]
This uses the actual abelian image, both native boundary projections and
the existing image-quotient theorem, without an expected grade isomorphism.

Source: derived here. -/
def abelianLeadingBoundaryFiltrationGradeIso :
    cokernel (b ≫ Abelian.factorThruImage S.g) ≅ imageFiltrationGrade S.f j :=
  abelianLeadingBoundaryCokernelIso S b ≪≫
    leadingBoundaryFiltrationGradeIso S hS b j hb hB

/-- **The original abelian leading map is the projection to its actual boundary quotient.**
For the same \(C,S,h_S,b,j,h_b,h_B\), the displayed isomorphism satisfies
\(\theta_{\mathrm{Ab}}\pi_{e_\alpha^{\mathrm{Ab}}\circ b}=\lambda_{\mathrm{Ab}}\).
This is the characteristic comparison used by actual leading-image cones.

Source: derived here. -/
@[reassoc]
theorem abelianLeadingBoundaryFiltrationGradeIso_projection :
    cokernel.π (b ≫ Abelian.factorThruImage S.g) ≫
        (abelianLeadingBoundaryFiltrationGradeIso S hS b j hb hB).hom =
      leadingAbelianImageToFiltrationGrade S hS j := by
  change cokernel.π (b ≫ Abelian.factorThruImage S.g) ≫
      ((abelianLeadingBoundaryCokernelIso S b).hom ≫
        (leadingBoundaryFiltrationGradeIso S hS b j hb hB).hom) =
    (Abelian.imageIsoImage S.g).hom ≫ leadingImageToFiltrationGrade S hS j
  rw [← Category.assoc, abelianLeadingBoundaryCokernelIso_projection, Category.assoc,
    leadingBoundaryFiltrationGradeIso_projection]

end AbelianImage

end CategoryTheory
