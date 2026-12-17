/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeadingImageFiltrationBoundaryNaturality

/-!
# Raw kernels of leading-image filtration comparisons

Let \(S=(X\xrightarrow fY\xrightarrow\alpha Z)\) be exact in an abelian
category, and let \(b:W\to Y\), \(j:Y\to H\) satisfy \(j\circ b=0\).
The actual leading-image comparison
\(\lambda:\operatorname{im}\alpha\to
 \operatorname{coker}(\operatorname{im}(j\circ f)\to\operatorname{im}j)\)
receives the boundary arrow \(\beta=q_\alpha\circ b\).

The boundary factors through the chosen kernel of \(\lambda\). If \((b,j)\)
is exact, that factor is epic and the categorical image of \(\beta\) is
canonically isomorphic to this raw kernel. Compatible input maps induce the
native kernel map. Its vanishing is detected on the original boundary arrow.
These statements use the actual kernel inclusion and image projection.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- **The actual boundary into the leading image.** For a short complex
\(S=(f,\alpha)\) and \(b:W\to S.X_2\), this is
\(\beta=q_\alpha\circ b:W\to\operatorname{im}\alpha\).
Its definition requires no exactness or property of a full-object map.

Source: derived here. -/
abbrev leadingImageBoundaryArrow (S : ShortComplex C) {W : C}
    (b : W ⟶ S.X₂) : W ⟶ image S.g :=
  b ≫ factorThruImage S.g

/-- **The boundary projection to the raw kernel.** Let \(S=(f,\alpha)\) be
exact and let \(b:W\to S.X_2\), \(j:S.X_2\to H\) have \(j\circ b=0\).
The actual boundary \(\beta\) factors through the chosen kernel of the
leading-image comparison \(\lambda\).

Source: derived here. -/
def leadingBoundaryKernelProjection (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0) :
    W ⟶ kernel (leadingImageToFiltrationGrade S hS j) :=
  kernel.lift _ (leadingImageBoundaryArrow S b)
    (boundary_comp_leadingImageToFiltrationGrade_zero S hS j b hb)

/-- **The kernel inclusion recovers the original boundary.** Under the exact
pair and zero-composite hypotheses defining the projection,
\(\iota_\lambda\circ p_\beta=\beta\). The equality is an equality of the
original morphisms from \(W\) to the categorical leading image.

Source: derived here. -/
@[reassoc]
theorem leadingBoundaryKernelProjection_ι (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0) :
    leadingBoundaryKernelProjection S hS b j hb ≫
        kernel.ι (leadingImageToFiltrationGrade S hS j) =
      leadingImageBoundaryArrow S b := by
  exact kernel.lift_ι _ _ _

/-- **Exact full-object data makes the boundary projection epic.** Let
\(S=(f,\alpha)\) and \((b,j)\) be exact in abelian \(C\).
Then \(p_\beta:W\to\ker\lambda\) is epic. Thus every kernel map is determined
after composition with an actual morphism from the original boundary object.

Source: derived here. -/
theorem leadingBoundaryKernelProjection_epi (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    Epi (leadingBoundaryKernelProjection S hS b j hb) := by
  exact (leadingImageBoundarySequence_exact S hS b j hb hB).epi_kernelLift

/-- **The boundary image is the chosen kernel.** Let \(S=(f,\alpha)\) and
\((b,j)\) be exact. The native limiting image fork gives an actual isomorphism
\(\operatorname{im}(q_\alpha\circ b)\cong\ker\lambda\).
The objects here are the categorical image and the chosen limit object.

Source: derived here. -/
def leadingBoundaryImageKernelIso (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    image (leadingImageBoundaryArrow S b) ≅
      kernel (leadingImageToFiltrationGrade S hS j) :=
  (leadingImageBoundarySequence_exact S hS b j hb hB).isLimitImage'.conePointUniqueUpToIso
    (kernelIsKernel (leadingImageToFiltrationGrade S hS j))

/-- **The raw kernel isomorphism preserves its inclusion.** For the two exact
pairs \(S,(b,j)\), the forward map of
\(\operatorname{im}\beta\cong\ker\lambda\) composes with
\(\iota_\lambda\) to the original image inclusion \(\iota_\beta\).

Source: derived here. -/
@[reassoc]
theorem leadingBoundaryImageKernelIso_hom_ι (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    (leadingBoundaryImageKernelIso S hS b j hb hB).hom ≫
        kernel.ι (leadingImageToFiltrationGrade S hS j) =
      image.ι (leadingImageBoundaryArrow S b) := by
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- **The inverse preserves the original image inclusion.** With the same
exact input pairs, the inverse kernel isomorphism sends the chosen kernel
inclusion to \(\iota_\beta:\operatorname{im}\beta\to\operatorname{im}\alpha\).

Source: derived here. -/
@[reassoc]
theorem leadingBoundaryImageKernelIso_inv_ι (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    (leadingBoundaryImageKernelIso S hS b j hb hB).inv ≫
        image.ι (leadingImageBoundaryArrow S b) =
      kernel.ι (leadingImageToFiltrationGrade S hS j) := by
  exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

/-- **The image projection recovers the epic boundary projection.** When
\(S,(b,j)\) are exact, composing \(q_\beta\) with the raw kernel isomorphism
gives \(p_\beta:W\to\ker\lambda\). This binds the chosen limit to the original
boundary object and its actual map.

Source: derived here. -/
theorem leadingBoundaryImageKernelIso_factor (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    factorThruImage (leadingImageBoundaryArrow S b) ≫
        (leadingBoundaryImageKernelIso S hS b j hb hB).hom =
      leadingBoundaryKernelProjection S hS b j hb := by
  apply (cancel_mono (kernel.ι (leadingImageToFiltrationGrade S hS j))).mp
  rw [Category.assoc, leadingBoundaryImageKernelIso_hom_ι,
    image.fac, leadingBoundaryKernelProjection_ι]

/-- **A zero boundary is precisely an injective leading comparison.** For
exact \(S,(b,j)\), the actual leading comparison \(\lambda\) is monic exactly
when \(q_\alpha\circ b=0\). The statement retains the original boundary arrow.

Source: derived here. -/
theorem leadingImageToFiltrationGrade_mono_iff (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    Mono (leadingImageToFiltrationGrade S hS j) ↔
      leadingImageBoundaryArrow S b = 0 :=
  (leadingImageBoundarySequence_exact S hS b j hb hB).mono_g_iff

/-- **An epic boundary is precisely a zero leading comparison.** Under the
two exact-pair hypotheses, \(\lambda=0\) exactly when
\(\beta:W\to\operatorname{im}\alpha\) is epic. This tests the actual
comparison through the original boundary morphism.

Source: derived here. -/
theorem leadingImageToFiltrationGrade_zero_iff (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    leadingImageToFiltrationGrade S hS j = 0 ↔ Epi (leadingImageBoundaryArrow S b) :=
  (leadingImageBoundarySequence_exact S hS b j hb hB).epi_f_iff.symm

/-- **The original right side of a leading-image square.** For any morphism
\(\phi:S\to T\) of short complexes, its induced leading-image map composes
with \(\iota_{T.g}\) to \(\phi_3\circ\iota_{S.g}\).
No exactness hypothesis is needed.

Source: derived here. -/
@[reassoc]
theorem leadingImageTransport_ι {S T : ShortComplex C} (φ : S ⟶ T) :
    leadingImageTransport φ ≫ image.ι T.g = image.ι S.g ≫ φ.τ₃ := by
  apply (cancel_epi (factorThruImage S.g)).mp
  rw [← Category.assoc, leadingImageTransport_factor, Category.assoc, image.fac,
    ← Category.assoc, image.fac]
  exact φ.comm₂₃

/-- **Identity on the actual leading image.** For any short complex \(S\),
the map induced by its identity morphism is the identity on
\(\operatorname{im}(S.g)\). The original epic image projection determines it.

Source: derived here. -/
theorem leadingImageTransport_id (S : ShortComplex C) :
    leadingImageTransport (𝟙 S) = 𝟙 (image S.g) := by
  apply (cancel_epi (factorThruImage S.g)).mp
  rw [leadingImageTransport_factor, Category.comp_id]
  change (𝟙 S.X₂) ≫ factorThruImage S.g = factorThruImage S.g
  exact Category.id_comp _

/-- **Composition on the actual leading image.** For composable short-complex
maps \(\phi:S\to T\), \(\psi:T\to U\), the induced image map of
\(\psi\circ\phi\) is \(L_\psi\circ L_\phi\). No exactness is required.

Source: derived here. -/
theorem leadingImageTransport_comp {S T U : ShortComplex C}
    (φ : S ⟶ T) (ψ : T ⟶ U) :
    leadingImageTransport φ ≫ leadingImageTransport ψ = leadingImageTransport (φ ≫ ψ) := by
  apply (cancel_epi (factorThruImage S.g)).mp
  calc
    factorThruImage S.g ≫ (leadingImageTransport φ ≫ leadingImageTransport ψ) =
        (φ.τ₂ ≫ factorThruImage T.g) ≫ leadingImageTransport ψ := by
      rw [← Category.assoc, leadingImageTransport_factor]
    _ = φ.τ₂ ≫ ψ.τ₂ ≫ factorThruImage U.g := by
      rw [Category.assoc, leadingImageTransport_factor]
    _ = factorThruImage S.g ≫ leadingImageTransport (φ ≫ ψ) := by
      rw [leadingImageTransport_factor, ← Category.assoc]
      rfl

/-- **The original boundary square induces its leading-image square.** For
short complexes \(S,T\), \(\phi:S\to T\), \(b:W\to S.X_2\),
\(b':W'\to T.X_2\), and \(u:W\to W'\) with
\(\phi_2\circ b=b'\circ u\), one has \(L_\phi\circ\beta=\beta'\circ u\).
Exactness is not needed for this equality.

Source: derived here. -/
theorem leadingImageBoundaryArrow_transport {S T : ShortComplex C} (φ : S ⟶ T)
    {W W' : C} (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hb : b ≫ φ.τ₂ = u ≫ b') :
    leadingImageBoundaryArrow S b ≫ leadingImageTransport φ =
      u ≫ leadingImageBoundaryArrow T b' := by
  change (b ≫ factorThruImage S.g) ≫ leadingImageTransport φ =
    u ≫ (b' ≫ factorThruImage T.g)
  rw [Category.assoc, leadingImageTransport_factor, ← Category.assoc, hb, Category.assoc]

/-- **The induced map on the raw leading kernel.** Let \(S,T\) be exact,
\(\phi:S\to T\), and let \(w:H\to H'\) satisfy
\(j'\circ\phi_2=w\circ j\). The actual leading and grade squares induce the
native map \(\ker\lambda_S\to\ker\lambda_T\).

Source: derived here. -/
def leadingFiltrationKernelTransport {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) :
    kernel (leadingImageToFiltrationGrade S hS j) ⟶
      kernel (leadingImageToFiltrationGrade T hT j') :=
  kernel.map _ _ (leadingImageTransport φ) (imageFiltrationGradeTransport φ j j' w hj)
    (leadingImageToFiltrationGrade_naturality φ j j' w hj hS hT)

/-- **The induced kernel map has its original inclusion square.** For the
compatible exact-pair data defining \(\kappa:\ker\lambda_S\to\ker\lambda_T\),
\(\iota_T\circ\kappa=L_\phi\circ\iota_S\), where \(L_\phi\) is the original
leading-image map.

Source: derived here. -/
@[reassoc]
theorem leadingFiltrationKernelTransport_ι {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) :
    leadingFiltrationKernelTransport hS hT φ j j' w hj ≫
        kernel.ι (leadingImageToFiltrationGrade T hT j') =
      kernel.ι (leadingImageToFiltrationGrade S hS j) ≫ leadingImageTransport φ := by
  exact kernel.lift_ι _ _ _

/-- **Identity transport on the raw kernel.** For exact \(S\) and
\(j:S.X_2\to H\), the identity input square induces the identity on
\(\ker\lambda_S\). Its monic kernel inclusion determines the map.

Source: derived here. -/
theorem leadingFiltrationKernelTransport_id (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) :
    leadingFiltrationKernelTransport hS hS (𝟙 S) j j (𝟙 H) (by simp) =
      𝟙 (kernel (leadingImageToFiltrationGrade S hS j)) := by
  apply (cancel_mono (kernel.ι (leadingImageToFiltrationGrade S hS j))).mp
  rw [leadingFiltrationKernelTransport_ι, leadingImageTransport_id,
    Category.comp_id, Category.id_comp]

/-- **Composition transport on raw kernels.** Let \(S,T,U\) be exact and
let \(\phi,\psi\) have compatible full-object squares with maps \(w,w'\).
The kernel transport for their composite equals the composite of the two
actual kernel transports, with full-object map \(w'\circ w\).

Source: derived here. -/
theorem leadingFiltrationKernelTransport_comp {S T U : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (hU : U.Exact) (φ : S ⟶ T) (ψ : T ⟶ U)
    {H H' H'' : C} (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (j'' : U.X₂ ⟶ H'')
    (w : H ⟶ H') (w' : H' ⟶ H'')
    (hj : φ.τ₂ ≫ j' = j ≫ w) (hj' : ψ.τ₂ ≫ j'' = j' ≫ w') :
    leadingFiltrationKernelTransport hS hT φ j j' w hj ≫
        leadingFiltrationKernelTransport hT hU ψ j' j'' w' hj' =
      leadingFiltrationKernelTransport hS hU (φ ≫ ψ) j j'' (w ≫ w')
        (imageFiltrationTransport_comp_square φ j j' w hj ψ j'' w' hj') := by
  apply (cancel_mono (kernel.ι (leadingImageToFiltrationGrade U hU j''))).mp
  rw [Category.assoc, leadingFiltrationKernelTransport_ι, ← Category.assoc,
    leadingFiltrationKernelTransport_ι, Category.assoc, leadingImageTransport_comp,
    leadingFiltrationKernelTransport_ι]

/-- **The boundary square supplies the kernel-projection square.** Assume
\(b:W\to S.X_2\), \(b':W'\to T.X_2\), \(u:W\to W'\), with
\(\phi_2\circ b=b'\circ u\), and zero full-object composites. The native
kernel map satisfies \(\kappa\circ p_\beta=p_{\beta'}\circ u\).

Source: derived here. -/
theorem leadingBoundaryKernelProjection_transport {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {W W' H H' : C}
    (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hb : b ≫ φ.τ₂ = u ≫ b')
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) (hBJ : b ≫ j = 0) (hB'J' : b' ≫ j' = 0) :
    leadingBoundaryKernelProjection S hS b j hBJ ≫
        leadingFiltrationKernelTransport hS hT φ j j' w hj =
      u ≫ leadingBoundaryKernelProjection T hT b' j' hB'J' := by
  apply (cancel_mono (kernel.ι (leadingImageToFiltrationGrade T hT j'))).mp
  rw [Category.assoc, leadingFiltrationKernelTransport_ι, ← Category.assoc,
    leadingBoundaryKernelProjection_ι, Category.assoc, leadingBoundaryKernelProjection_ι]
  change (b ≫ factorThruImage S.g) ≫ leadingImageTransport φ =
    u ≫ b' ≫ factorThruImage T.g
  rw [Category.assoc, leadingImageTransport_factor, ← Category.assoc, hb, Category.assoc]

/-- **Kernel-map vanishing is detected by the actual boundary.** Let
\(S,T\) be exact with a compatible full-object square, and assume \((b,j)\)
is exact at the source. Then \(\kappa=0\) exactly when
\(L_\phi\circ(q_\alpha\circ b)=0\). No target boundary presentation is required.

Source: derived here. -/
theorem leadingFiltrationKernelTransport_zero_iff {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {W H H' : C}
    (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) (j' : T.X₂ ⟶ H')
    (w : H ⟶ H') (hj : φ.τ₂ ≫ j' = j ≫ w) :
    leadingFiltrationKernelTransport hS hT φ j j' w hj = 0 ↔
      leadingImageBoundaryArrow S b ≫ leadingImageTransport φ = 0 := by
  let p := leadingBoundaryKernelProjection S hS b j hb
  letI : Epi p := leadingBoundaryKernelProjection_epi S hS b j hb hB
  constructor
  · intro h
    calc
      leadingImageBoundaryArrow S b ≫ leadingImageTransport φ =
          p ≫ kernel.ι (leadingImageToFiltrationGrade S hS j) ≫
            leadingImageTransport φ := by rw [← Category.assoc, leadingBoundaryKernelProjection_ι]
      _ = p ≫ leadingFiltrationKernelTransport hS hT φ j j' w hj ≫
          kernel.ι (leadingImageToFiltrationGrade T hT j') := by
        rw [leadingFiltrationKernelTransport_ι]
      _ = 0 := by rw [h, zero_comp, comp_zero]
  · intro h
    apply (cancel_epi p).mp
    apply (cancel_mono (kernel.ι (leadingImageToFiltrationGrade T hT j'))).mp
    calc
      (p ≫ leadingFiltrationKernelTransport hS hT φ j j' w hj) ≫
          kernel.ι (leadingImageToFiltrationGrade T hT j') =
          leadingImageBoundaryArrow S b ≫ leadingImageTransport φ := by
        rw [Category.assoc, leadingFiltrationKernelTransport_ι, ← Category.assoc,
          leadingBoundaryKernelProjection_ι]
      _ = 0 := h
      _ = (p ≫ 0) ≫ kernel.ι (leadingImageToFiltrationGrade T hT j') := by simp

end CategoryTheory
