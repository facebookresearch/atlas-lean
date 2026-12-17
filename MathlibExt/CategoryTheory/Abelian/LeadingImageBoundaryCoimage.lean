/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeadingImageBoundaryKernel

/-!
# Boundary quotients and the coimage of the leading comparison

Let \(S=(f,\alpha)\) be exact in an abelian category and let
\(\lambda:\operatorname{im}\alpha\to G\) be its actual image-filtration
comparison. This map is epic. Its native coimage
\(\operatorname{coker}(\iota_\lambda)\) is therefore canonically isomorphic
to the actual grade \(G\).

For a second exact pair \((b,j)\), the actual epic projection
\(p_\beta:W\to\ker\lambda\) induces a native cokernel-map isomorphism
\(\operatorname{coker}\beta\cong\operatorname{coker}\iota_\lambda\).
The original quotient projections characterize this comparison. Composing
it with the native coimage comparison recovers the published boundary-grade
isomorphism. All three maps commute with compatible original input squares.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- **The native coimage is the actual grade.** Let \(S=(f,\alpha)\) be exact
and \(j:S.X_2\to H\). The epic leading comparison \(\lambda\) gives the native
isomorphism \(\operatorname{coker}(\iota_\lambda)\cong G\), where
\(G=\operatorname{coker}(\operatorname{im}(j\circ f)\to\operatorname{im}j)\).
Its forward map is the original factor through the coimage.

Source: derived here. -/
def leadingKernelCokernelGradeIso (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) :
    cokernel (kernel.ι (leadingImageToFiltrationGrade S hS j)) ≅
      imageFiltrationGrade S.f j :=
  asIso (Abelian.factorThruCoimage (leadingImageToFiltrationGrade S hS j))

/-- **The coimage comparison preserves the actual projection.** For exact
\(S\) and \(j:S.X_2\to H\), the cokernel projection of the raw kernel inclusion
followed by the native grade isomorphism is \(\lambda\).

Source: derived here. -/
@[reassoc]
theorem leadingKernelCokernelGradeIso_projection (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) :
    cokernel.π (kernel.ι (leadingImageToFiltrationGrade S hS j)) ≫
        (leadingKernelCokernelGradeIso S hS j).hom =
      leadingImageToFiltrationGrade S hS j :=
  Abelian.coimage.fac _

/-- **The inverse coimage comparison preserves the same projection.** For
the epic leading comparison associated with exact \(S\) and \(j\),
\(d^{-1}\circ\lambda=\pi_{\iota_\lambda}\).

Source: derived here. -/
@[reassoc]
theorem leadingKernelCokernelGradeIso_inv_projection (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) :
    leadingImageToFiltrationGrade S hS j ≫ (leadingKernelCokernelGradeIso S hS j).inv =
      cokernel.π (kernel.ι (leadingImageToFiltrationGrade S hS j)) := by
  rw [← leadingKernelCokernelGradeIso_projection S hS j, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- **The actual kernel square induces its coimage map.** Let \(S,T\) be
exact, \(\phi:S\to T\), and \(j'\circ\phi_2=w\circ j\). The native cokernel map
of \((\kappa,L_\phi)\) gives
\(\operatorname{coker}\iota_{\lambda_S}\to
 \operatorname{coker}\iota_{\lambda_T}\).

Source: derived here. -/
def leadingKernelCokernelTransport {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) :
    cokernel (kernel.ι (leadingImageToFiltrationGrade S hS j)) ⟶
      cokernel (kernel.ι (leadingImageToFiltrationGrade T hT j')) :=
  cokernel.map _ _ (leadingFiltrationKernelTransport hS hT φ j j' w hj)
    (leadingImageTransport φ) (leadingFiltrationKernelTransport_ι hS hT φ j j' w hj).symm

/-- **Coimage transport preserves the original leading map.** Under the
compatible exact-pair hypotheses defining the coimage transport,
\(c\circ\pi_{\iota_S}=\pi_{\iota_T}\circ L_\phi\).

Source: derived here. -/
@[reassoc]
theorem leadingKernelCokernelTransport_projection {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) :
    cokernel.π (kernel.ι (leadingImageToFiltrationGrade S hS j)) ≫
        leadingKernelCokernelTransport hS hT φ j j' w hj =
      leadingImageTransport φ ≫ cokernel.π (kernel.ι (leadingImageToFiltrationGrade T hT j')) := by
  exact cokernel.π_desc _ _ _

/-- **The native coimage comparison commutes with actual input maps.** For
exact \(S,T\) and their compatible full-object square,
\(G_\phi\circ d_S=d_T\circ c_\phi\). Here \(G_\phi\) is the published grade map
and \(c_\phi\) is the native map of cokernels of raw kernel inclusions.

Source: derived here. -/
theorem leadingKernelCokernelGradeIso_hom_naturality {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) :
    (leadingKernelCokernelGradeIso S hS j).hom ≫
        imageFiltrationGradeTransport φ j j' w hj =
      leadingKernelCokernelTransport hS hT φ j j' w hj ≫
        (leadingKernelCokernelGradeIso T hT j').hom := by
  apply (cancel_epi (cokernel.π (kernel.ι (leadingImageToFiltrationGrade S hS j)))).mp
  rw [← Category.assoc, leadingKernelCokernelGradeIso_projection,
    leadingImageToFiltrationGrade_naturality φ j j' w hj hS hT,
    ← leadingKernelCokernelGradeIso_projection T hT j', ← Category.assoc,
    ← leadingKernelCokernelTransport_projection, Category.assoc]

/-- **The inverse coimage comparison commutes with the same input maps.**
Under the two exact-pair and full-square hypotheses,
\(d_T^{-1}\circ G_\phi=c_\phi\circ d_S^{-1}\). The inverse is the inverse
of the actual native coimage comparison.

Source: derived here. -/
theorem leadingKernelCokernelGradeIso_inv_naturality {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) :
    imageFiltrationGradeTransport φ j j' w hj ≫ (leadingKernelCokernelGradeIso T hT j').inv =
      (leadingKernelCokernelGradeIso S hS j).inv ≫
        leadingKernelCokernelTransport hS hT φ j j' w hj := by
  apply (cancel_mono (leadingKernelCokernelGradeIso T hT j').hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    ← leadingKernelCokernelGradeIso_hom_naturality hS hT φ j j' w hj,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **The boundary presentation gives the native coimage quotient.** Let
\(S=(f,\alpha)\) and \((b,j)\) be exact. The actual epic boundary projection
\(p_\beta:W\to\ker\lambda\), together with the identity of
\(\operatorname{im}\alpha\), induces an isomorphism
\(\operatorname{coker}\beta\cong\operatorname{coker}\iota_\lambda\).
This is the native cokernel map of that original square.

Source: derived here. -/
def leadingBoundaryKernelCokernelIso (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    cokernel (leadingImageBoundaryArrow S b) ≅
      cokernel (kernel.ι (leadingImageToFiltrationGrade S hS j)) := by
  letI := leadingBoundaryKernelProjection_epi S hS b j hb hB
  exact asIso (cokernel.map (leadingImageBoundaryArrow S b)
    (kernel.ι (leadingImageToFiltrationGrade S hS j))
    (leadingBoundaryKernelProjection S hS b j hb) (𝟙 _)
    (by rw [Category.comp_id, leadingBoundaryKernelProjection_ι]))

/-- **The boundary-to-coimage isomorphism preserves both quotient projections.**
For exact \(S,(b,j)\), its forward map sends \(\pi_\beta\) to
\(\pi_{\iota_\lambda}\). Both projections start at the original leading image.

Source: derived here. -/
@[reassoc]
theorem leadingBoundaryKernelCokernelIso_projection (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    cokernel.π (leadingImageBoundaryArrow S b) ≫
        (leadingBoundaryKernelCokernelIso S hS b j hb hB).hom =
      cokernel.π (kernel.ι (leadingImageToFiltrationGrade S hS j)) := by
  simp only [leadingBoundaryKernelCokernelIso, asIso_hom, cokernel.map,
    cokernel.π_desc, Category.id_comp]

/-- **The inverse boundary presentation preserves the same original projections.**
With exact \(S,(b,j)\), the inverse map sends
\(\pi_{\iota_\lambda}\) back to \(\pi_\beta\).

Source: derived here. -/
@[reassoc]
theorem leadingBoundaryKernelCokernelIso_inv_projection (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    cokernel.π (kernel.ι (leadingImageToFiltrationGrade S hS j)) ≫
        (leadingBoundaryKernelCokernelIso S hS b j hb hB).inv =
      cokernel.π (leadingImageBoundaryArrow S b) := by
  rw [← leadingBoundaryKernelCokernelIso_projection S hS b j hb hB,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The kernel presentation recovers the published boundary-grade comparison.**
For the two actual exact pairs, the boundary-to-coimage isomorphism followed by
the native coimage-to-grade isomorphism equals the existing boundary-grade iso.
Its original quotient projection determines the equality.

Source: derived here. -/
theorem leadingBoundaryKernelCokernelIso_trans_grade (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    leadingBoundaryKernelCokernelIso S hS b j hb hB ≪≫ leadingKernelCokernelGradeIso S hS j =
      leadingBoundaryFiltrationGradeIso S hS b j hb hB := by
  apply Iso.ext
  apply (cancel_epi (cokernel.π (leadingImageBoundaryArrow S b))).mp
  rw [Iso.trans_hom, ← Category.assoc, leadingBoundaryKernelCokernelIso_projection,
    leadingKernelCokernelGradeIso_projection, leadingBoundaryFiltrationGradeIso_projection]

/-- **The actual boundary-to-coimage comparison is natural.** Let
\(S,T,(b,j),(b',j')\) be exact, and let \(\phi,u,w\) satisfy the original
boundary and full-object squares. Then the boundary-cokernel map and the raw
kernel-cokernel map commute with the two presentation isomorphisms.

Source: derived here. -/
theorem leadingBoundaryKernelCokernelIso_hom_naturality {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {W W' H H' : C}
    (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hb : b ≫ φ.τ₂ = u ≫ b') (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H')
    (w : H ⟶ H') (hj : φ.τ₂ ≫ j' = j ≫ w)
    (hBJ : b ≫ j = 0) (hB'J' : b' ≫ j' = 0)
    (hB : (ShortComplex.mk b j hBJ).Exact) (hB' : (ShortComplex.mk b' j' hB'J').Exact) :
    (leadingBoundaryKernelCokernelIso S hS b j hBJ hB).hom ≫
        leadingKernelCokernelTransport hS hT φ j j' w hj =
      leadingBoundaryCokernelTransport φ b b' u hb ≫
        (leadingBoundaryKernelCokernelIso T hT b' j' hB'J' hB').hom := by
  apply (cancel_epi (cokernel.π (leadingImageBoundaryArrow S b))).mp
  rw [← Category.assoc, leadingBoundaryKernelCokernelIso_projection,
    leadingKernelCokernelTransport_projection, ← Category.assoc,
    leadingBoundaryCokernelTransport_projection, Category.assoc,
    leadingBoundaryKernelCokernelIso_projection]

/-- **Inverse naturality of the actual boundary presentation.** Under the
same exact-pair and commuting-square data, the inverse maps from the raw
coimages to the original boundary cokernels form the inverse naturality square.

Source: derived here. -/
theorem leadingBoundaryKernelCokernelIso_inv_naturality {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {W W' H H' : C}
    (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hb : b ≫ φ.τ₂ = u ≫ b') (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H')
    (w : H ⟶ H') (hj : φ.τ₂ ≫ j' = j ≫ w)
    (hBJ : b ≫ j = 0) (hB'J' : b' ≫ j' = 0)
    (hB : (ShortComplex.mk b j hBJ).Exact) (hB' : (ShortComplex.mk b' j' hB'J').Exact) :
    leadingKernelCokernelTransport hS hT φ j j' w hj ≫
        (leadingBoundaryKernelCokernelIso T hT b' j' hB'J' hB').inv =
      (leadingBoundaryKernelCokernelIso S hS b j hBJ hB).inv ≫
        leadingBoundaryCokernelTransport φ b b' u hb := by
  apply (cancel_mono (leadingBoundaryKernelCokernelIso T hT b' j' hB'J' hB').hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    ← leadingBoundaryKernelCokernelIso_hom_naturality hS hT φ b b' u hb j j' w hj
      hBJ hB'J' hB hB', ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end CategoryTheory
