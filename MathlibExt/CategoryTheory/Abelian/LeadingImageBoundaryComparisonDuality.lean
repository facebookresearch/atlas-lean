/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeadingImageBoundaryCoimage
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels

/-!
# Opposite kernel and cokernel comparisons for actual leading maps

Let \(\lambda:\operatorname{im}\alpha\to G\) be the actual leading comparison
of exact \(S=(f,\alpha)\). The native opposite-kernel construction gives
\(\operatorname{coker}(\lambda^{\mathrm{op}})\cong(\ker\lambda)^{\mathrm{op}}\).
For a second exact pair \((b,j)\), the actual cokernel presentation
\(\beta=q_\alpha\circ b\), \(\lambda\) also gives
\(G^{\mathrm{op}}\cong\ker(\beta^{\mathrm{op}})\).

Compatible original input maps induce the native opposite cokernel and kernel
maps. The two limiting and colimiting constructions commute with those maps,
including the inverse comparisons. Their projection and inclusion equations
retain the original arrows after passage to the opposite category.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- **The opposite leading cokernel is the opposite raw kernel.** For exact
\(S\) and \(j:S.X_2\to H\), the native opposite of the chosen kernel fork of
\(\lambda\) is colimiting. It gives
\(\operatorname{coker}(\lambda^{\mathrm{op}})\cong(\ker\lambda)^{\mathrm{op}}\).

Source: derived here. -/
def leadingOppositeKernelCokernelIso (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) :
    cokernel (leadingImageToFiltrationGrade S hS j).op ≅
      Opposite.op (kernel (leadingImageToFiltrationGrade S hS j)) :=
  (cokernelIsCokernel (leadingImageToFiltrationGrade S hS j).op).coconePointUniqueUpToIso
    (KernelFork.IsLimit.ofιOp (kernel.ι (leadingImageToFiltrationGrade S hS j))
      (kernel.condition _) (kernelIsKernel _))

/-- **The opposite comparison preserves the original kernel inclusion.**
For exact \(S\) and \(j\), the forward map sends the chosen projection
\(\pi_{\lambda^{\mathrm{op}}}\) to \(\iota_\lambda^{\mathrm{op}}\).

Source: derived here. -/
@[reassoc]
theorem leadingOppositeKernelCokernelIso_projection (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) :
    cokernel.π (leadingImageToFiltrationGrade S hS j).op ≫
        (leadingOppositeKernelCokernelIso S hS j).hom =
      (kernel.ι (leadingImageToFiltrationGrade S hS j)).op := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

/-- **The inverse opposite comparison preserves the same projection.**
Under the exact \(S,j\) hypotheses, its inverse sends
\(\iota_\lambda^{\mathrm{op}}\) back to \(\pi_{\lambda^{\mathrm{op}}}\).

Source: derived here. -/
@[reassoc]
theorem leadingOppositeKernelCokernelIso_inv_projection (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) :
    (kernel.ι (leadingImageToFiltrationGrade S hS j)).op ≫
        (leadingOppositeKernelCokernelIso S hS j).inv =
      cokernel.π (leadingImageToFiltrationGrade S hS j).op := by
  rw [← leadingOppositeKernelCokernelIso_projection S hS j, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem leadingOppositeComparison_square {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) :
    (leadingImageToFiltrationGrade T hT j').op ≫ (leadingImageTransport φ).op =
      (imageFiltrationGradeTransport φ j j' w hj).op ≫
        (leadingImageToFiltrationGrade S hS j).op := by
  rw [← op_comp, ← op_comp,
    ← leadingImageToFiltrationGrade_naturality φ j j' w hj hS hT]

/-- **Original input maps induce the opposite leading-cokernel map.**
For exact \(S,T\) and a compatible original full-object square \(\phi,w\),
the reversed square gives
\(\operatorname{coker}(\lambda_T^{\mathrm{op}})\to
 \operatorname{coker}(\lambda_S^{\mathrm{op}})\).

Source: derived here. -/
def leadingOppositeCokernelTransport {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) :
    cokernel (leadingImageToFiltrationGrade T hT j').op ⟶
      cokernel (leadingImageToFiltrationGrade S hS j).op :=
  cokernel.map _ _ (imageFiltrationGradeTransport φ j j' w hj).op (leadingImageTransport φ).op
    (leadingOppositeComparison_square hS hT φ j j' w hj)

/-- **Opposite cokernel transport preserves the reversed leading arrow.**
Under the compatible exact-pair hypotheses, the original
\(\pi_{\lambda_T^{\mathrm{op}}}\) followed by the induced map equals
\(\pi_{\lambda_S^{\mathrm{op}}}\circ L_\phi^{\mathrm{op}}\).

Source: derived here. -/
@[reassoc]
theorem leadingOppositeCokernelTransport_projection {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) :
    cokernel.π (leadingImageToFiltrationGrade T hT j').op ≫
        leadingOppositeCokernelTransport hS hT φ j j' w hj =
      (leadingImageTransport φ).op ≫ cokernel.π (leadingImageToFiltrationGrade S hS j).op :=
  cokernel.π_desc _ _ _

/-- **The opposite-kernel comparison is natural in original input maps.**
For exact \(S,T\) and the compatible full-object square,
the opposite cokernel transport and \(\kappa_\phi^{\mathrm{op}}\) commute
with the two native opposite-kernel comparison isomorphisms.

Source: derived here. -/
theorem leadingOppositeKernelCokernelIso_hom_naturality {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) :
    leadingOppositeCokernelTransport hS hT φ j j' w hj ≫
        (leadingOppositeKernelCokernelIso S hS j).hom =
      (leadingOppositeKernelCokernelIso T hT j').hom ≫
        (leadingFiltrationKernelTransport hS hT φ j j' w hj).op := by
  apply (cancel_epi (cokernel.π (leadingImageToFiltrationGrade T hT j').op)).mp
  rw [← Category.assoc, leadingOppositeCokernelTransport_projection, Category.assoc,
    leadingOppositeKernelCokernelIso_projection, ← Category.assoc,
    leadingOppositeKernelCokernelIso_projection, ← op_comp, ← op_comp,
    leadingFiltrationKernelTransport_ι]

/-- **Inverse naturality of the opposite-kernel comparison.** With the same
exact pairs and full-object square, the inverse maps identify
\(\kappa_\phi^{\mathrm{op}}\) with the opposite cokernel transport.

Source: derived here. -/
theorem leadingOppositeKernelCokernelIso_inv_naturality {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) :
    (leadingFiltrationKernelTransport hS hT φ j j' w hj).op ≫
        (leadingOppositeKernelCokernelIso S hS j).inv =
      (leadingOppositeKernelCokernelIso T hT j').inv ≫
        leadingOppositeCokernelTransport hS hT φ j j' w hj := by
  apply (cancel_epi (leadingOppositeKernelCokernelIso T hT j').hom).mp
  rw [← Category.assoc,
    ← leadingOppositeKernelCokernelIso_hom_naturality hS hT φ j j' w hj,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- **The opposite grade is the kernel of the reversed actual boundary.**
Let \(S,(b,j)\) be exact. The opposite of the actual cokernel presentation
\((\beta,\lambda)\) is a limiting fork. It gives
\(G^{\mathrm{op}}\cong\ker(\beta^{\mathrm{op}})\).

Source: derived here. -/
def leadingOppositeBoundaryKernelIso (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    Opposite.op (imageFiltrationGrade S.f j) ≅ kernel (leadingImageBoundaryArrow S b).op :=
  (CokernelCofork.IsColimit.ofπOp (leadingImageToFiltrationGrade S hS j)
      (boundary_comp_leadingImageToFiltrationGrade_zero S hS j b hb)
      (leadingImageBoundarySequence_isCokernel S hS b j hb hB)).conePointUniqueUpToIso
    (kernelIsKernel (leadingImageBoundaryArrow S b).op)

/-- **The opposite boundary kernel retains the original leading comparison.**
For exact \(S,(b,j)\), the forward map of
\(G^{\mathrm{op}}\cong\ker(\beta^{\mathrm{op}})\) followed by the chosen kernel
inclusion is \(\lambda^{\mathrm{op}}\).

Source: derived here. -/
@[reassoc]
theorem leadingOppositeBoundaryKernelIso_hom_ι (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    (leadingOppositeBoundaryKernelIso S hS b j hb hB).hom ≫
        kernel.ι (leadingImageBoundaryArrow S b).op =
      (leadingImageToFiltrationGrade S hS j).op := by
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- **The inverse opposite boundary kernel retains the same comparison.**
Under the two exact-pair hypotheses,
\(\lambda^{\mathrm{op}}\) followed by the inverse is the original chosen
kernel inclusion of \(\beta^{\mathrm{op}}\).

Source: derived here. -/
@[reassoc]
theorem leadingOppositeBoundaryKernelIso_inv_ι (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) :
    (leadingImageToFiltrationGrade S hS j).op ≫
        (leadingOppositeBoundaryKernelIso S hS b j hb hB).inv =
      kernel.ι (leadingImageBoundaryArrow S b).op := by
  rw [← leadingOppositeBoundaryKernelIso_hom_ι S hS b j hb hB, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem leadingOppositeBoundary_square {S T : ShortComplex C} (φ : S ⟶ T)
    {W W' : C} (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hb : b ≫ φ.τ₂ = u ≫ b') :
    (leadingImageBoundaryArrow T b').op ≫ u.op =
      (leadingImageTransport φ).op ≫ (leadingImageBoundaryArrow S b).op := by
  rw [← op_comp, ← op_comp, leadingImageBoundaryArrow_transport φ b b' u hb]

/-- **The original boundary square induces the reversed boundary-kernel map.**
For \(\phi:S\to T\) and \(\phi_2\circ b=b'\circ u\), the reversed
\((L_\phi,u)\) square gives
\(\ker(\beta'^{\mathrm{op}})\to\ker(\beta^{\mathrm{op}})\).
No exactness hypothesis is needed to define this map.

Source: derived here. -/
def leadingOppositeBoundaryKernelTransport {S T : ShortComplex C} (φ : S ⟶ T)
    {W W' : C} (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hb : b ≫ φ.τ₂ = u ≫ b') :
    kernel (leadingImageBoundaryArrow T b').op ⟶
      kernel (leadingImageBoundaryArrow S b).op :=
  kernel.map _ _ (leadingImageTransport φ).op u.op
    (leadingOppositeBoundary_square φ b b' u hb)

/-- **The reversed boundary-kernel map preserves the original inclusion square.**
Under the original boundary square, its composite with
\(\iota_{\beta^{\mathrm{op}}}\) equals
\(L_\phi^{\mathrm{op}}\circ\iota_{\beta'^{\mathrm{op}}}\).

Source: derived here. -/
@[reassoc]
theorem leadingOppositeBoundaryKernelTransport_ι {S T : ShortComplex C} (φ : S ⟶ T)
    {W W' : C} (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hb : b ≫ φ.τ₂ = u ≫ b') :
    leadingOppositeBoundaryKernelTransport φ b b' u hb ≫
        kernel.ι (leadingImageBoundaryArrow S b).op =
      kernel.ι (leadingImageBoundaryArrow T b').op ≫ (leadingImageTransport φ).op :=
  kernel.lift_ι _ _ _

/-- **The opposite actual grade identification is natural in original input maps.**
Let \(S,T,(b,j),(b',j')\) be exact and let \(\phi,u,w\) have the original
boundary and full-object squares. The reversed grade map and the native
reversed boundary-kernel map commute with
\(G^{\mathrm{op}}\cong\ker(\beta^{\mathrm{op}})\).

Source: derived here. -/
theorem leadingOppositeBoundaryKernelIso_hom_naturality {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {W W' H H' : C}
    (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hb : b ≫ φ.τ₂ = u ≫ b') (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H')
    (w : H ⟶ H') (hj : φ.τ₂ ≫ j' = j ≫ w)
    (hBJ : b ≫ j = 0) (hB'J' : b' ≫ j' = 0)
    (hB : (ShortComplex.mk b j hBJ).Exact) (hB' : (ShortComplex.mk b' j' hB'J').Exact) :
    (leadingOppositeBoundaryKernelIso T hT b' j' hB'J' hB').hom ≫
        leadingOppositeBoundaryKernelTransport φ b b' u hb =
      (imageFiltrationGradeTransport φ j j' w hj).op ≫
        (leadingOppositeBoundaryKernelIso S hS b j hBJ hB).hom := by
  apply (cancel_mono (kernel.ι (leadingImageBoundaryArrow S b).op)).mp
  rw [Category.assoc, leadingOppositeBoundaryKernelTransport_ι, ← Category.assoc,
    leadingOppositeBoundaryKernelIso_hom_ι, Category.assoc,
    leadingOppositeBoundaryKernelIso_hom_ι, ← op_comp, ← op_comp,
    leadingImageToFiltrationGrade_naturality φ j j' w hj hS hT]

/-- **Inverse naturality of the opposite actual grade identification.**
Under the same exact-pair and original input-square hypotheses, the inverse
maps from the raw boundary kernels recover the reversed actual grade map.
The two sides use the same original \(\phi,u,w\).

Source: derived here. -/
theorem leadingOppositeBoundaryKernelIso_inv_naturality {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {W W' H H' : C}
    (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hb : b ≫ φ.τ₂ = u ≫ b') (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H')
    (w : H ⟶ H') (hj : φ.τ₂ ≫ j' = j ≫ w)
    (hBJ : b ≫ j = 0) (hB'J' : b' ≫ j' = 0)
    (hB : (ShortComplex.mk b j hBJ).Exact) (hB' : (ShortComplex.mk b' j' hB'J').Exact) :
    leadingOppositeBoundaryKernelTransport φ b b' u hb ≫
        (leadingOppositeBoundaryKernelIso S hS b j hBJ hB).inv =
      (leadingOppositeBoundaryKernelIso T hT b' j' hB'J' hB').inv ≫
        (imageFiltrationGradeTransport φ j j' w hj).op := by
  apply (cancel_epi (leadingOppositeBoundaryKernelIso T hT b' j' hB'J' hB').hom).mp
  rw [← Category.assoc,
    leadingOppositeBoundaryKernelIso_hom_naturality hS hT φ b b' u hb j j' w hj
      hBJ hB'J' hB hB', Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end CategoryTheory
