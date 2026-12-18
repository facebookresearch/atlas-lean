/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeBoundaryInvisibleCoefficient

/-!
# Every actual boundary-invisible coefficient has a unique original middle factor

Native kernel.lift and cokernel.desc factor the original coefficient
through the source coimage and target image. The native epimorphism
and monomorphism make this actual factor unique and recover the coefficient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryInvisible

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]
variable {X Y : C}

/-- **The original quotient-zero coefficient lifts to the actual target image.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For original \(f:X\to Y\) with \(f\pi_{\mathrm{coker}\,e}=0\), native
kernel.lift gives \(\widehat f:X\to\mathrm{im}\,e\).
Its target is the original native kernel of the cokernel projection.

Source: derived here.
-/
def coefficientImageLift (e : Y ⟶ Y) (f : X ⟶ Y) (hq : f ≫ cokernel.π e = 0) :
    X ⟶ Abelian.image e := kernel.lift (cokernel.π e) f hq

/-- **The image lift retains the original ambient coefficient.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

The actual maps satisfy \(\widehat f\iota_e=f\), by the native kernel
inclusion equation. Every original coefficient value is retained.

Source: derived here.
-/
theorem coefficientImageLift_ι (e : Y ⟶ Y) (f : X ⟶ Y)
    (hq : f ≫ cokernel.π e = 0) : coefficientImageLift e f hq ≫ Abelian.image.ι e = f :=
  kernel.lift_ι _ _ _

/-- **The original inclusion-zero coefficient descends to its actual source coimage.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For original \(f\) with \(\iota_{\ker d}f=0\) and
\(f\pi_{\mathrm{coker}\,e}=0\), native descent gives
\(m_f:\mathrm{coim}\,d\to\mathrm{im}\,e\), without an isomorphism premise.

Source: derived here.
-/
def invisibleMiddle (d : X ⟶ X) (e : Y ⟶ Y) (f : X ⟶ Y)
    (hk : kernel.ι d ≫ f = 0) (hq : f ≫ cokernel.π e = 0) :
    Abelian.coimage d ⟶ Abelian.image e :=
  cokernel.desc (kernel.ι d) (coefficientImageLift e f hq) (by
    apply (cancel_mono (Abelian.image.ι e)).mp
    simpa [coefficientImageLift, Category.assoc] using hk)

/-- **The actual middle factor retains its original descent lift.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

The original source projection satisfies \(\pi_dm_f=\widehat f\),
where \(\widehat f\iota_e=f\). Both native universal-property maps are actual maps of \(C\).

Source: derived here.
-/
theorem invisibleMiddle_π (d : X ⟶ X) (e : Y ⟶ Y) (f : X ⟶ Y)
    (hk : kernel.ι d ≫ f = 0) (hq : f ≫ cokernel.π e = 0) :
    Abelian.coimage.π d ≫ invisibleMiddle d e f hk hq = coefficientImageLift e f hq :=
  cokernel.π_desc _ _ _

/-- **The actual source coimage and target image recover the original coefficient.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

The native factorization is \(\pi_dm_f\iota_e=f\).
No original coefficient, module world, action or quotient representative is replaced.

Source: derived here.
-/
theorem invisibleMiddle_fac (d : X ⟶ X) (e : Y ⟶ Y) (f : X ⟶ Y)
    (hk : kernel.ι d ≫ f = 0) (hq : f ≫ cokernel.π e = 0) :
    Abelian.coimage.π d ≫ invisibleMiddle d e f hk hq ≫ Abelian.image.ι e = f := by
  rw [← Category.assoc, invisibleMiddle_π, coefficientImageLift_ι]

/-- **The original factorization makes the middle coefficient unique.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

If an actual \(a:\mathrm{coim}\,d\to\mathrm{im}\,e\) satisfies
\(\pi_da\iota_e=f\), then \(a=m_f\), by original epimorphic and monomorphic cancellation.

Source: derived here.
-/
theorem invisibleMiddle_unique (d : X ⟶ X) (e : Y ⟶ Y) (f : X ⟶ Y)
    (hk : kernel.ι d ≫ f = 0) (hq : f ≫ cokernel.π e = 0)
    (a : Abelian.coimage d ⟶ Abelian.image e)
    (ha : Abelian.coimage.π d ≫ a ≫ Abelian.image.ι e = f) :
    a = invisibleMiddle d e f hk hq := by
  apply (cancel_epi (Abelian.coimage.π d)).mp
  apply (cancel_mono (Abelian.image.ι e)).mp
  simpa only [Category.assoc, invisibleMiddle_fac] using ha

/-- **The original operator coefficient uses the existing native coimage-image comparison.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For \(f=d\), the original boundary equations are native kernel and quotient
conditions. The middle factor is exactly \(\mathrm{coimageImageComparison}(d)\),
so the existing canonical native factory is reused.

Source: derived here.
-/
theorem invisibleMiddle_defect (d : X ⟶ X) :
    invisibleMiddle d d d (kernel.condition d) (cokernel.condition d) =
      Abelian.coimageImageComparison d := by
  exact (invisibleMiddle_unique d d d (kernel.condition d) (cokernel.condition d)
    (Abelian.coimageImageComparison d) (Abelian.coimage_image_factorisation d)).symm

end MathlibExt.BoundaryInvisible
