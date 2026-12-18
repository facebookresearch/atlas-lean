/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordCoefficientData

/-!
# Native snake input for the finite-word coefficient relation

For actual short exact coefficient rows \(M_\bullet,N_\bullet\), their pair row
and the original finite relation form a morphism of short complexes. Take its
native kernel and cokernel in the category of short complexes. These are the
actual zeroth and third rows of the native snake input.

The native projection functors identify their vertices with the chosen kernels
and cokernels of the original three relation maps. The comparison formulas
retain the actual pair inclusions and quotient projections. No connecting map,
exactness conclusion or zero-limit model is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

variable {R : Type uR} [Ring R] {d : ℕ}
  (D : CoefficientSequence.{uR, vM} R d) (hd : 0 < d)

/-- **The actual native coefficient snake input.** Let \(R\) be a ring and
\(D\) the displayed two short exact rows with a length-\(d>0\) finite word.
Use the actual row morphism \(\rho:P_\bullet\to M_\bullet\):
\[
L_0=\ker\rho,\quad L_1=P_\bullet,\quad L_2=M_\bullet,\quad L_3=\operatorname{coker}\rho.
\]
The outer rows are native chosen limits and colimits. The two middle exactness
hypotheses come from the original coefficient short exact sequences.

Source: derived here. -/
def coefficientSnake : ShortComplex.SnakeInput (ModuleCat.{vM} R) where
  L₀ := kernel (D.relationMap hd)
  L₁ := D.pairRow
  L₂ := D.M
  L₃ := cokernel (D.relationMap hd)
  v₀₁ := kernel.ι (D.relationMap hd)
  v₁₂ := D.relationMap hd
  v₂₃ := cokernel.π (D.relationMap hd)
  w₀₂ := by simp
  w₁₃ := by simp
  h₀ := kernelIsKernel (D.relationMap hd)
  h₃ := cokernelIsCokernel (D.relationMap hd)
  L₁_exact := D.pairRow_shortExact.exact
  epi_L₁_g := D.pairRow_shortExact.epi_g
  L₂_exact := D.hM.exact
  mono_L₂_f := D.hM.mono_f

/-- **First native kernel chart.** For the coefficient data \(D\) and \(d>0\),
the first projection functor preserves the actual row kernel:
\[
H_1:(\ker\rho).X_1\cong\ker\rho_1.
\]
This is the native preservation isomorphism, with no replacement kernel model.

Source: derived here. -/
abbrev kernelChart₁ : (D.coefficientSnake hd).L₀.X₁ ≅ kernel D.relation₁ :=
  PreservesKernel.iso ShortComplex.π₁ (D.relationMap hd)

/-- **Middle native kernel chart.** For \(D\) and its positive finite word,
the middle projection identifies the native row-kernel vertex with the chosen
kernel of the actual middle relation:
\[
H_2:(\ker\rho).X_2\cong\ker\rho_2.
\]

Source: derived here. -/
abbrev kernelChart₂ : (D.coefficientSnake hd).L₀.X₂ ≅ kernel D.relation₂ :=
  PreservesKernel.iso ShortComplex.π₂ (D.relationMap hd)

/-- **Last native kernel chart.** For \(D\) and \(d>0\), the last projection
identifies the actual last row-kernel vertex:
\[
H_3:(\ker\rho).X_3\cong\ker\rho_3.
\]
The native last kernel is the source of the resulting connecting obstruction.

Source: derived here. -/
abbrev kernelChart₃ : (D.coefficientSnake hd).L₀.X₃ ≅ kernel D.relation₃ :=
  PreservesKernel.iso ShortComplex.π₃ (D.relationMap hd)

/-- **First native quotient chart.** For the coefficient data \(D\),
projection of the actual row cokernel gives
\[
Q_1:(\operatorname{coker}\rho).X_1\cong\operatorname{coker}\rho_1.
\]
The original first relation supplies the quotient, without a derived-functor
identification or an assumed obstruction formula.

Source: derived here. -/
abbrev cokernelChart₁ : (D.coefficientSnake hd).L₃.X₁ ≅ cokernel D.relation₁ :=
  PreservesCokernel.iso ShortComplex.π₁ (D.relationMap hd)

/-- **Middle native quotient chart.** For \(D\) and \(d>0\), the middle
projection preserves the actual row cokernel:
\[
Q_2:(\operatorname{coker}\rho).X_2\cong\operatorname{coker}\rho_2.
\]

Source: derived here. -/
abbrev cokernelChart₂ : (D.coefficientSnake hd).L₃.X₂ ≅ cokernel D.relation₂ :=
  PreservesCokernel.iso ShortComplex.π₂ (D.relationMap hd)

/-- **Last native quotient chart.** For \(D\) and its positive word,
the last projection preserves the actual row cokernel:
\[
Q_3:(\operatorname{coker}\rho).X_3\cong\operatorname{coker}\rho_3.
\]

Source: derived here. -/
abbrev cokernelChart₃ : (D.coefficientSnake hd).L₃.X₃ ≅ cokernel D.relation₃ :=
  PreservesCokernel.iso ShortComplex.π₃ (D.relationMap hd)

/-- **The first kernel chart retains the actual inclusion.** For \(D\),
write \(\kappa_1:(\ker\rho).X_1\to P_1\) for the first component of the native
row inclusion. Then
\[
H_1\,\iota_1=\kappa_1.
\]

Source: derived here. -/
@[reassoc]
theorem kernelChart₁_hom_ι :
    (D.kernelChart₁ hd).hom ≫ kernel.ι D.relation₁ =
      (D.coefficientSnake hd).v₀₁.τ₁ := by
  exact kernelComparison_comp_ι (D.relationMap hd) ShortComplex.π₁

/-- **The middle kernel chart retains the actual inclusion.** For \(D\),
the middle component \(\kappa_2\) of the native row inclusion satisfies
\[
H_2\,\iota_2=\kappa_2.
\]

Source: derived here. -/
@[reassoc]
theorem kernelChart₂_hom_ι :
    (D.kernelChart₂ hd).hom ≫ kernel.ι D.relation₂ =
      (D.coefficientSnake hd).v₀₁.τ₂ := by
  exact kernelComparison_comp_ι (D.relationMap hd) ShortComplex.π₂

/-- **The last kernel chart retains the actual inclusion.** For \(D\),
the last component \(\kappa_3\) of the native row inclusion satisfies
\[
H_3\,\iota_3=\kappa_3.
\]

Source: derived here. -/
@[reassoc]
theorem kernelChart₃_hom_ι :
    (D.kernelChart₃ hd).hom ≫ kernel.ι D.relation₃ =
      (D.coefficientSnake hd).v₀₁.τ₃ := by
  exact kernelComparison_comp_ι (D.relationMap hd) ShortComplex.π₃

/-- **The first quotient chart retains the original projection.** For \(D\),
write \(p_1:M_1\to(\operatorname{coker}\rho).X_1\) for the first component of
the native row quotient. Its comparison with the actual relation quotient is
\[
p_1Q_1=\pi_1.
\]

Source: derived here. -/
@[reassoc]
theorem cokernelChart₁_π_hom :
    (D.coefficientSnake hd).v₂₃.τ₁ ≫ (D.cokernelChart₁ hd).hom =
      cokernel.π D.relation₁ := by
  exact PreservesCokernel.π_iso_hom ShortComplex.π₁ (D.relationMap hd)

/-- **The middle quotient chart retains the original projection.**
For the coefficient data \(D\), the native middle quotient component satisfies
\[
p_2Q_2=\pi_2.
\]

Source: derived here. -/
@[reassoc]
theorem cokernelChart₂_π_hom :
    (D.coefficientSnake hd).v₂₃.τ₂ ≫ (D.cokernelChart₂ hd).hom =
      cokernel.π D.relation₂ := by
  exact PreservesCokernel.π_iso_hom ShortComplex.π₂ (D.relationMap hd)

/-- **The last quotient chart retains the original projection.** For \(D\),
the native last quotient component satisfies
\[
p_3Q_3=\pi_3.
\]

Source: derived here. -/
@[reassoc]
theorem cokernelChart₃_π_hom :
    (D.coefficientSnake hd).v₂₃.τ₃ ≫ (D.cokernelChart₃ hd).hom =
      cokernel.π D.relation₃ := by
  exact PreservesCokernel.π_iso_hom ShortComplex.π₃ (D.relationMap hd)

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact
