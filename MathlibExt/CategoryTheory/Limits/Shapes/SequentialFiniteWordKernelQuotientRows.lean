/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordCoefficientSnake

/-!
# Exact kernel and quotient rows of finite-word coefficient maps

Let \(D\) be actual short exact coefficient data over a ring \(R\), with
positive word length \(d\). The existing finite-word coefficient maps are the
maps of the three native relation kernels. The corresponding native quotient
maps use the original coefficient squares. Their two rows are isomorphic to
the outer rows of the constructed native snake input.

Thus the kernel row is exact and begins with a monomorphism; the quotient row
is exact and ends with an epimorphism. Surjectivity of the last kernel map is
not asserted here. Its failure is measured by the connecting obstruction.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

variable {R : Type uR} [Ring R] {d : ℕ}
  (D : CoefficientSequence.{uR, vM} R d) (hd : 0 < d)

/-- **The first coefficient kernel map.** For \(D\) and \(d>0\), the original
finite-word construction induces
\[
k_{12}:\ker\rho_1\to\ker\rho_2.
\]
Its source-pair action is \((M.f,N.f)\), with the given word and endomorphism
intertwining squares.

Source: derived here. -/
abbrev kernelMap₁₂ := finiteKernelMap D.t.τ₁ D.t.τ₂ d hd
  (fun i => (D.w i).τ₁) (fun i => (D.w i).τ₂)
  D.M.f D.N.f D.t.comm₁₂ (fun i => (D.w i).comm₁₂)

/-- **The last coefficient kernel map.** For the same coefficient data \(D\),
the original finite-word construction gives
\[
k_{23}:\ker\rho_2\to\ker\rho_3
\]
with source-pair action \((M.g,N.g)\). No epimorphism conclusion is assumed.

Source: derived here. -/
abbrev kernelMap₂₃ := finiteKernelMap D.t.τ₂ D.t.τ₃ d hd
  (fun i => (D.w i).τ₂) (fun i => (D.w i).τ₃)
  D.M.g D.N.g D.t.comm₂₃ (fun i => (D.w i).comm₂₃)

/-- **The first coefficient quotient map.** For \(D\), the actual relation
square induces a native quotient map
\[
q_{12}:\operatorname{coker}\rho_1\to\operatorname{coker}\rho_2,
\qquad \pi_1q_{12}=M.f\pi_2.
\]

Source: derived here. -/
abbrev cokernelMap₁₂ := cokernel.map D.relation₁ D.relation₂
  D.pairRow.f D.M.f (D.relationMap hd).comm₁₂

/-- **The last coefficient quotient map.** For \(D\), the last original
relation square gives
\[
q_{23}:\operatorname{coker}\rho_2\to\operatorname{coker}\rho_3,
\qquad \pi_2q_{23}=M.g\pi_3.
\]

Source: derived here. -/
abbrev cokernelMap₂₃ := cokernel.map D.relation₂ D.relation₃
  D.pairRow.g D.M.g (D.relationMap hd).comm₂₃

/-- **The first kernel map acts on the original pair.** For \(D\),
\[
k_{12}\iota_2=\iota_1P.f.
\]
The inclusion is the native inclusion of the original finite relation kernel.

Source: derived here. -/
@[reassoc]
theorem kernelMap₁₂_ι :
    D.kernelMap₁₂ hd ≫ kernel.ι D.relation₂ = kernel.ι D.relation₁ ≫ D.pairRow.f := by
  exact finiteKernelMap_ι _ _ _ _ _ _ _ _ _ _

/-- **The last kernel map acts on the original pair.** For \(D\),
\[
k_{23}\iota_3=\iota_2P.g.
\]

Source: derived here. -/
@[reassoc]
theorem kernelMap₂₃_ι :
    D.kernelMap₂₃ hd ≫ kernel.ι D.relation₃ = kernel.ι D.relation₂ ≫ D.pairRow.g := by
  exact finiteKernelMap_ι _ _ _ _ _ _ _ _ _ _

/-- **The first quotient map acts on actual representatives.** For \(D\),
\[
\pi_1q_{12}=M.f\pi_2.
\]

Source: derived here. -/
@[reassoc]
theorem π_cokernelMap₁₂ :
    cokernel.π D.relation₁ ≫ D.cokernelMap₁₂ hd = D.M.f ≫ cokernel.π D.relation₂ := by
  exact cokernel.π_desc _ _ _

/-- **The last quotient map acts on actual representatives.** For \(D\),
\[
\pi_2q_{23}=M.g\pi_3.
\]

Source: derived here. -/
@[reassoc]
theorem π_cokernelMap₂₃ :
    cokernel.π D.relation₂ ≫ D.cokernelMap₂₃ hd = D.M.g ≫ cokernel.π D.relation₃ := by
  exact cokernel.π_desc _ _ _

/-- **The actual kernel maps form a complex.** For \(D\), their composite
vanishes through the original pair row:
\[
k_{12}k_{23}=0.
\]

Source: derived here. -/
theorem kernelMap_comp_zero : D.kernelMap₁₂ hd ≫ D.kernelMap₂₃ hd = 0 := by
  apply (cancel_mono (kernel.ι D.relation₃)).1
  rw [Category.assoc, D.kernelMap₂₃_ι hd, ← Category.assoc,
    D.kernelMap₁₂_ι hd, Category.assoc, D.pairRow.zero, comp_zero, zero_comp]

/-- **The actual quotient maps form a complex.** For \(D\), the original
coefficient complex gives
\[
q_{12}q_{23}=0.
\]

Source: derived here. -/
theorem cokernelMap_comp_zero : D.cokernelMap₁₂ hd ≫ D.cokernelMap₂₃ hd = 0 := by
  apply (cancel_epi (cokernel.π D.relation₁)).1
  rw [← Category.assoc, D.π_cokernelMap₁₂ hd, Category.assoc,
    D.π_cokernelMap₂₃ hd, ← Category.assoc, D.M.zero, zero_comp, comp_zero]

/-- **The original three-kernel coefficient row.** For \(D\), retain the
existing finite-word maps in the native short complex
\[
K_\bullet=(\ker\rho_1\xrightarrow{k_{12}}\ker\rho_2
\xrightarrow{k_{23}}\ker\rho_3).
\]

Source: derived here. -/
def kernelRow := ShortComplex.mk (D.kernelMap₁₂ hd) (D.kernelMap₂₃ hd)
  (D.kernelMap_comp_zero hd)

/-- **The original three-quotient coefficient row.** For \(D\), use
\[
C_\bullet=(\operatorname{coker}\rho_1\xrightarrow{q_{12}}
\operatorname{coker}\rho_2\xrightarrow{q_{23}}\operatorname{coker}\rho_3).
\]

Source: derived here. -/
def cokernelRow := ShortComplex.mk (D.cokernelMap₁₂ hd) (D.cokernelMap₂₃ hd)
  (D.cokernelMap_comp_zero hd)

/-- **Kernel comparison for the first coefficient square.** For \(D\),
the native row-kernel map agrees with the original finite-word map:
\[
L_0.f\,H_2=H_1k_{12}.
\]

Source: derived here. -/
theorem kernelChart_f :
    (D.coefficientSnake hd).L₀.f ≫ (D.kernelChart₂ hd).hom =
      (D.kernelChart₁ hd).hom ≫ D.kernelMap₁₂ hd := by
  apply (cancel_mono (kernel.ι D.relation₂)).1
  rw [Category.assoc, D.kernelChart₂_hom_ι hd, Category.assoc,
    D.kernelMap₁₂_ι hd, ← Category.assoc, D.kernelChart₁_hom_ι hd]
  exact (D.coefficientSnake hd).v₀₁.comm₁₂.symm

/-- **Kernel comparison for the last coefficient square.** For \(D\),
\[
L_0.g\,H_3=H_2k_{23}.
\]

Source: derived here. -/
theorem kernelChart_g :
    (D.coefficientSnake hd).L₀.g ≫ (D.kernelChart₃ hd).hom =
      (D.kernelChart₂ hd).hom ≫ D.kernelMap₂₃ hd := by
  apply (cancel_mono (kernel.ι D.relation₃)).1
  rw [Category.assoc, D.kernelChart₃_hom_ι hd, Category.assoc,
    D.kernelMap₂₃_ι hd, ← Category.assoc, D.kernelChart₂_hom_ι hd]
  exact (D.coefficientSnake hd).v₀₁.comm₂₃.symm

/-- **Quotient comparison for the first coefficient square.** For \(D\),
\[
L_3.f\,Q_2=Q_1q_{12}.
\]

Source: derived here. -/
theorem cokernelChart_f :
    (D.coefficientSnake hd).L₃.f ≫ (D.cokernelChart₂ hd).hom =
      (D.cokernelChart₁ hd).hom ≫ D.cokernelMap₁₂ hd := by
  apply (cancel_epi (D.coefficientSnake hd).v₂₃.τ₁).1
  rw [← Category.assoc, (D.coefficientSnake hd).v₂₃.comm₁₂,
    Category.assoc, D.cokernelChart₂_π_hom hd, ← Category.assoc,
    D.cokernelChart₁_π_hom hd, D.π_cokernelMap₁₂ hd]

/-- **Quotient comparison for the last coefficient square.** For \(D\),
\[
L_3.g\,Q_3=Q_2q_{23}.
\]

Source: derived here. -/
theorem cokernelChart_g :
    (D.coefficientSnake hd).L₃.g ≫ (D.cokernelChart₃ hd).hom =
      (D.cokernelChart₂ hd).hom ≫ D.cokernelMap₂₃ hd := by
  apply (cancel_epi (D.coefficientSnake hd).v₂₃.τ₂).1
  rw [← Category.assoc, (D.coefficientSnake hd).v₂₃.comm₂₃,
    Category.assoc, D.cokernelChart₃_π_hom hd, ← Category.assoc,
    D.cokernelChart₂_π_hom hd, D.π_cokernelMap₂₃ hd]

/-- **The constructed native kernel row is the original finite-word row.**
For \(D\), the three native projection charts assemble to
\[
H:L_0\cong K_\bullet.
\]

Source: derived here. -/
def kernelRowIso : (D.coefficientSnake hd).L₀ ≅ D.kernelRow hd :=
  ShortComplex.isoMk (D.kernelChart₁ hd) (D.kernelChart₂ hd) (D.kernelChart₃ hd)
    (D.kernelChart_f hd).symm (D.kernelChart_g hd).symm

/-- **The constructed native quotient row is the original finite-word row.**
For \(D\), the three quotient charts assemble to
\[
Q:L_3\cong C_\bullet.
\]

Source: derived here. -/
def cokernelRowIso : (D.coefficientSnake hd).L₃ ≅ D.cokernelRow hd :=
  ShortComplex.isoMk (D.cokernelChart₁ hd) (D.cokernelChart₂ hd) (D.cokernelChart₃ hd)
    (D.cokernelChart_f hd).symm (D.cokernelChart_g hd).symm

/-- **Exactness of the original finite-word kernel row.** For actual short
exact coefficient data \(D\), native snake exactness gives
\[
\operatorname{im}k_{12}=\ker k_{23}.
\]
No surjectivity of \(k_{23}\) is claimed.

Source: derived here. -/
theorem kernelRow_exact : (D.kernelRow hd).Exact :=
  ShortComplex.exact_of_iso (D.kernelRowIso hd) (D.coefficientSnake hd).L₀_exact

/-- **Exactness of the original finite-word quotient row.** For \(D\),
\[
\operatorname{im}q_{12}=\ker q_{23}.
\]

Source: derived here. -/
theorem cokernelRow_exact : (D.cokernelRow hd).Exact :=
  ShortComplex.exact_of_iso (D.cokernelRowIso hd) (D.coefficientSnake hd).L₃_exact

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact
