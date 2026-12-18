/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeSnakeFunctorTransformations
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordResidualQuotient

/-!
# Native finite-word coefficient charts under selected functor transport

Let \(D\) be actual short exact finite-word coefficient data over a ring \(R\),
and let \(F:\operatorname{ModuleCat}(R)\to E\) have the selected preservation
data for its native coefficient snake input. Compose the original projection
charts with the native kernel and cokernel preservation comparisons for \(F\).

The resulting positive boundary between \(\ker F(\rho_3)\) and
\(\operatorname{coker}F(\rho_1)\) is compared with the actual functor image of
the original coefficient boundary. The relation is the literal \(F(\rho_i)\),
with domain \(F(M_i\times N_i)\). No product or infinite-limit model is assumed.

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
  (F : ModuleCat.{vM} R ⥤ E) [F.PreservesZeroMorphisms]
  (h : MapsSelectedRows (D.coefficientSnake hd) F)

/-- **The actual last-kernel chart after coefficient functor transport.**
For \(D,F,h\), compose the original last chart with native kernel preservation:
\[
J_3:F((\ker\rho).X_3)\cong\ker F(\rho_3).
\]
The source is the literal last outer vertex of the actual mapped snake input.

Source: derived here. -/
def mappedKernelChart₃ :
    ((D.coefficientSnake hd).mapSelected F h).L₀.X₃ ≅ kernel (F.map D.relation₃) := by
  letI := h.kernel₃
  exact F.mapIso (D.kernelChart₃ hd) ≪≫ PreservesKernel.iso F D.relation₃

/-- **The actual first-quotient chart after coefficient functor transport.**
For \(D,F,h\), compose the original quotient chart with native preservation:
\[
Q_1:F((\operatorname{coker}\rho).X_1)\cong\operatorname{coker}F(\rho_1).
\]

Source: derived here. -/
def mappedCokernelChart₁ :
    ((D.coefficientSnake hd).mapSelected F h).L₃.X₁ ≅ cokernel (F.map D.relation₁) := by
  letI := h.cokernel₁
  exact F.mapIso (D.cokernelChart₁ hd) ≪≫ PreservesCokernel.iso F D.relation₁

/-- **The transported kernel chart keeps the original inclusion.**
For \(D,F,h\),
\[
J_3\iota_{F\rho_3}=F(\kappa_3),
\]
where \(\kappa_3\) is the original native outer-row inclusion component.

Source: derived here. -/
theorem mappedKernelChart₃_hom_ι :
    (D.mappedKernelChart₃ hd F h).hom ≫ kernel.ι (F.map D.relation₃) =
      F.map (D.coefficientSnake hd).v₀₁.τ₃ := by
  letI := h.kernel₃
  change (F.map (D.kernelChart₃ hd).hom ≫
    (PreservesKernel.iso F D.relation₃).hom) ≫ kernel.ι (F.map D.relation₃) = _
  rw [Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι,
    ← F.map_comp, D.kernelChart₃_hom_ι hd]

/-- **The transported quotient chart keeps the original projection.**
For \(D,F,h\),
\[
F(p_1)Q_1=\pi_{F\rho_1},
\]
with the original first native outer-row quotient component \(p_1\).

Source: derived here. -/
theorem mappedCokernelChart₁_π_hom :
    F.map (D.coefficientSnake hd).v₂₃.τ₁ ≫
      (D.mappedCokernelChart₁ hd F h).hom = cokernel.π (F.map D.relation₁) := by
  letI := h.cokernel₁
  change F.map (D.coefficientSnake hd).v₂₃.τ₁ ≫
    (F.map (D.cokernelChart₁ hd).hom ≫ (PreservesCokernel.iso F D.relation₁).hom) = _
  rw [← Category.assoc, ← F.map_comp, D.cokernelChart₁_π_hom hd,
    PreservesCokernel.π_iso_hom]

/-- **The actual positive boundary between transported finite relations.**
For \(D,F,h\), define through the actual mapped native input:
\[
\partial_F=J_3^{-1}(FS).\delta Q_1:
\ker F(\rho_3)\to\operatorname{coker}F(\rho_1).
\]
The relation domains remain \(F(M_i\times N_i)\); no target product model is
inserted. The native positive boundary is constructed from mapped input rows.

Source: derived here. -/
def mappedCoefficientBoundary : kernel (F.map D.relation₃) ⟶
    cokernel (F.map D.relation₁) :=
  (D.mappedKernelChart₃ hd F h).inv ≫
    ((D.coefficientSnake hd).mapSelected F h).δ ≫ (D.mappedCokernelChart₁ hd F h).hom

/-- **The transported boundary is the original functor image in native charts.**
For \(D,F,h\), let \(K_F:F(\ker\rho_3)\cong\ker F(\rho_3)\) and
\(C_F:F(\operatorname{coker}\rho_1)\cong\operatorname{coker}F(\rho_1)\) be the
native preservation charts. Then
\[
K_F.\mathrm{hom}\,\partial_F=F(\partial)C_F.\mathrm{hom}.
\]
This is proved from actual native boundary functor compatibility, not assumed.

Source: derived here. -/
theorem mappedCoefficientBoundary_comparison :
    letI := h.kernel₃
    letI := h.cokernel₁
    (PreservesKernel.iso F D.relation₃).hom ≫ D.mappedCoefficientBoundary hd F h =
      F.map (D.boundary hd) ≫ (PreservesCokernel.iso F D.relation₁).hom := by
  letI := h.kernel₃
  letI := h.cokernel₁
  calc
    (PreservesKernel.iso F D.relation₃).hom ≫ D.mappedCoefficientBoundary hd F h =
        ((F.map (D.kernelChart₃ hd).inv ≫ F.map (D.coefficientSnake hd).δ) ≫
          F.map (D.cokernelChart₁ hd).hom) ≫
            (PreservesCokernel.iso F D.relation₁).hom := by
      simp [mappedCoefficientBoundary, mappedKernelChart₃, mappedCokernelChart₁,
        Category.assoc, ← (D.coefficientSnake hd).map_δ F h]
    _ = F.map (((D.kernelChart₃ hd).inv ≫ (D.coefficientSnake hd).δ) ≫
        (D.cokernelChart₁ hd).hom) ≫ (PreservesCokernel.iso F D.relation₁).hom := by
      rw [← F.map_comp, ← F.map_comp]
    _ = F.map (D.boundary hd) ≫ (PreservesCokernel.iso F D.relation₁).hom := by
      rw [Category.assoc (D.kernelChart₃ hd).inv (D.coefficientSnake hd).δ
        (D.cokernelChart₁ hd).hom]
      rfl

/-- **Original coefficient primitives give actual transported boundary values.**
For \(D,F,h\), let \(x_3:U\to\ker\rho_3\), \(x_2:U\to P_2\),
\(x_1:U\to M_1\) satisfy the original coefficient primitive squares. Then
\[
F(x_3)K_F.\mathrm{hom}\,\partial_F=F(x_1)\pi_{F\rho_1}.
\]
These are values of the constructed native mapped boundary.

Source: derived here. -/
theorem mappedCoefficientBoundary_eq {U : ModuleCat.{vM} R}
    (x₃ : U ⟶ kernel D.relation₃) (x₂ : U ⟶ D.pairRow.X₂) (x₁ : U ⟶ D.M.X₁)
    (h₂ : x₂ ≫ D.pairRow.g = x₃ ≫ kernel.ι D.relation₃)
    (h₁ : x₁ ≫ D.M.f = x₂ ≫ D.relation₂) :
    letI := h.kernel₃
    F.map x₃ ≫ (PreservesKernel.iso F D.relation₃).hom ≫
      D.mappedCoefficientBoundary hd F h = F.map x₁ ≫ cokernel.π (F.map D.relation₁) := by
  letI := h.kernel₃
  letI := h.cokernel₁
  rw [D.mappedCoefficientBoundary_comparison hd F h]
  rw [← Category.assoc, ← F.map_comp, D.boundary_eq hd x₃ x₂ x₁ h₂ h₁,
    F.map_comp, Category.assoc, PreservesCokernel.π_iso_hom]

/-- **Faithful coefficient functors detect the original boundary.**
For \(D,F,h\) with \(F\) faithful,
\[
\partial=0\quad\Longleftrightarrow\quad\partial_F=0.
\]
The native preservation charts are actual isomorphisms; no vanishing premise
or expected relation model was used in their construction.

Source: derived here. -/
theorem mappedCoefficientBoundary_eq_zero_iff [F.Faithful] :
    D.boundary hd = 0 ↔ D.mappedCoefficientBoundary hd F h = 0 := by
  letI := h.kernel₃
  letI := h.cokernel₁
  constructor
  · intro hz
    apply (cancel_epi (PreservesKernel.iso F D.relation₃).hom).1
    rw [D.mappedCoefficientBoundary_comparison hd F h, hz, F.map_zero, zero_comp, comp_zero]
  · intro hz
    apply F.map_injective
    apply (cancel_mono (PreservesCokernel.iso F D.relation₁).hom).1
    rw [← D.mappedCoefficientBoundary_comparison hd F h, hz, comp_zero,
      F.map_zero, zero_comp]

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact
