/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordFunctorImageLimits

/-!
# The actual residual quotient under a finite-exact coefficient functor

For an additive coefficient functor preserving finite limits and finite
colimits, the actual positive mapped boundary has the native cokernel obtained
from the functor image of the original residual quotient. The comparison is
constructed from native cokernel preservation and the proved boundary square.

The original residual inclusion and last quotient map give a genuine short
exact row with first object \(\operatorname{coker}\partial_F\) and the other two
objects \(F(\operatorname{coker}\rho_2)\), \(F(\operatorname{coker}\rho_3)\).
No countable-limit preservation or expected quotient comparison is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ShortComplex.SnakeInput

universe uR vM uE vE

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

variable {R : Type uR} [Ring R] {d : ℕ}
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (D : CoefficientSequence.{uR, vM} R d) (hd : 0 < d)
  (F : ModuleCat.{vM} R ⥤ E) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (h : MapsSelectedRows (D.coefficientSnake hd) F)

/-- **The actual mapped residual quotient comparison.** For \(D\), an
additive finite-exact \(F\), and selected data \(h\), use
\[
R_F:F(\operatorname{coker}\partial)\cong\operatorname{coker}\partial_F.
\]
Native cokernel preservation is followed by the cokernel isomorphism of the
proved original-to-mapped boundary square. No quotient model is a hypothesis.

Source: derived here. -/
def mappedResidualIso : F.obj (cokernel (D.boundary hd)) ≅
    cokernel (D.mappedCoefficientBoundary hd F h) := by
  letI := h.kernel₃
  letI := h.cokernel₁
  exact PreservesCokernel.iso F (D.boundary hd) ≪≫
    cokernel.mapIso (F.map (D.boundary hd)) (D.mappedCoefficientBoundary hd F h)
      (PreservesKernel.iso F D.relation₃) (PreservesCokernel.iso F D.relation₁)
      (D.mappedCoefficientBoundary_comparison hd F h).symm

/-- **The actual residual comparison retains quotient representatives.**
For \(D,F,h\),
\[
F(\pi_\partial)R_F.\mathrm{hom}=C_F.\mathrm{hom}\,\pi_{\partial_F}.
\]
The target quotient projection is the native projection of the constructed
mapped positive boundary.

Source: derived here. -/
theorem mappedResidualIso_π_hom :
    letI := h.cokernel₁
    F.map (cokernel.π (D.boundary hd)) ≫ (D.mappedResidualIso hd F h).hom =
      (PreservesCokernel.iso F D.relation₁).hom ≫
        cokernel.π (D.mappedCoefficientBoundary hd F h) := by
  letI := h.kernel₃
  letI := h.cokernel₁
  change F.map (cokernel.π (D.boundary hd)) ≫
    ((PreservesCokernel.iso F (D.boundary hd)).hom ≫
      cokernel.map (F.map (D.boundary hd)) (D.mappedCoefficientBoundary hd F h)
        (PreservesKernel.iso F D.relation₃).hom (PreservesCokernel.iso F D.relation₁).hom
          (D.mappedCoefficientBoundary_comparison hd F h).symm) = _
  rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]

/-- **The actual mapped residual inclusion.** For \(D,F,h\), transport the
original residual inclusion through \(R_F\):
\[
j_F:\operatorname{coker}\partial_F\to F(\operatorname{coker}\rho_2),
\qquad j_F=R_F^{-1}F(j).
\]

Source: derived here. -/
def mappedResidualInclusion : cokernel (D.mappedCoefficientBoundary hd F h) ⟶
    F.obj (cokernel D.relation₂) :=
  (D.mappedResidualIso hd F h).inv ≫ F.map (D.residualInclusion hd)

/-- **The actual mapped residual inclusion is killed by the last map.**
For \(D,F,h\),
\[
j_FF(q_{23})=0.
\]

Source: derived here. -/
theorem mappedResidualInclusion_zero :
    D.mappedResidualInclusion hd F h ≫ F.map (D.cokernelMap₂₃ hd) = 0 := by
  rw [mappedResidualInclusion, Category.assoc, ← F.map_comp,
    D.residualInclusion_cokernelMap hd, F.map_zero, comp_zero]

/-- **The actual mapped residual coefficient row.** For \(D,F,h\), use
\[
\operatorname{coker}\partial_F\xrightarrow{j_F}F(\operatorname{coker}\rho_2)
\xrightarrow{F(q_{23})}F(\operatorname{coker}\rho_3).
\]

Source: derived here. -/
def mappedResidualRow := ShortComplex.mk (D.mappedResidualInclusion hd F h)
  (F.map (D.cokernelMap₂₃ hd)) (D.mappedResidualInclusion_zero hd F h)

/-- **The mapped residual row is the original functor image.** For \(D,F,h\),
\[
F(Q_\bullet)\cong Q_{F,\bullet}.
\]
Only the first endpoint changes by the actual \(R_F\); the other two endpoint
isomorphisms are identities on the original functor-image quotient objects.

Source: derived here. -/
def mappedResidualRowIso : (D.residualRow hd).map F ≅ D.mappedResidualRow hd F h :=
  ShortComplex.isoMk (D.mappedResidualIso hd F h) (Iso.refl _) (Iso.refl _)
    (by simp [mappedResidualInclusion, Category.assoc]) (by simp)

/-- **The actual mapped residual row is short exact.** For \(D\), additive
finite-exact \(F\), and its selected data \(h\),
\[
0\to\operatorname{coker}\partial_F\xrightarrow{j_F}F(\operatorname{coker}\rho_2)
\xrightarrow{F(q_{23})}F(\operatorname{coker}\rho_3)\to0.
\]
The functor image of the earned original residual sequence proves this result.

Source: derived here. -/
theorem mappedResidualRow_shortExact : (D.mappedResidualRow hd F h).ShortExact :=
  ShortComplex.shortExact_of_iso (D.mappedResidualRowIso hd F h)
    ((D.residualRow_shortExact hd).map_of_exact F)

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact
