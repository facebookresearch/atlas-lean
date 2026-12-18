/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordKernelQuotientRows

/-!
# The positive connecting obstruction for finite-word coefficients

For actual short exact coefficient rows and a positive finite word, the native
snake lemma gives the positive boundary
\[
\partial:\ker\rho_3\longrightarrow\operatorname{coker}\rho_1.
\]
Its primitive rule is expressed using actual coefficient lifts, so it records
which last-kernel elements fail to lift to the middle relation kernel.

The two boundary short complexes are exact. Consequently the kernel row is
short exact precisely when this actual boundary is zero. Element lifting needs
no projectivity; lifting morphisms from a test module uses its genuine native
projectivity hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

variable {R : Type uR} [Ring R] {d : ℕ}
  (D : CoefficientSequence.{uR, vM} R d) (hd : 0 < d)

/-- **The actual positive finite-word coefficient boundary.** Let \(R\) be a
ring and \(D\) the two actual short exact coefficient rows with \(d>0\). Define
\[
\partial=H_3^{-1}\delta Q_1:\ker\rho_3\to\operatorname{coker}\rho_1,
\]
where \(\delta\) is the native snake boundary and the two charts preserve the
original pair inclusion and quotient projection. No native derived-boundary
identification is used.

Source: derived here. -/
def boundary : kernel D.relation₃ ⟶ cokernel D.relation₁ :=
  (D.kernelChart₃ hd).inv ≫ (D.coefficientSnake hd).δ ≫ (D.cokernelChart₁ hd).hom

/-- **The last coefficient kernel map kills the boundary.** For \(D\),
\[
k_{23}\partial=0.
\]
This is the actual native snake relation transported through the kernel chart.

Source: derived here. -/
@[reassoc]
theorem kernelMap_boundary : D.kernelMap₂₃ hd ≫ D.boundary hd = 0 := by
  calc
    D.kernelMap₂₃ hd ≫ D.boundary hd =
        (D.kernelChart₂ hd).inv ≫
          ((D.coefficientSnake hd).L₀.g ≫ (D.coefficientSnake hd).δ) ≫
            (D.cokernelChart₁ hd).hom := by
      dsimp only [boundary]
      rw [← Category.assoc, ← (D.kernelRowIso hd).inv.comm₂₃]
      simp only [Category.assoc]
    _ = 0 := by rw [(D.coefficientSnake hd).L₀_g_δ, comp_zero, zero_comp]

/-- **The boundary is killed by the first quotient coefficient map.** For \(D\),
\[
\partial q_{12}=0.
\]

Source: derived here. -/
@[reassoc]
theorem boundary_cokernelMap : D.boundary hd ≫ D.cokernelMap₁₂ hd = 0 := by
  dsimp only [boundary]
  simp only [Category.assoc]
  rw [(D.cokernelRowIso hd).hom.comm₁₂,
    ← Category.assoc (D.coefficientSnake hd).δ (D.coefficientSnake hd).L₃.f
      (D.cokernelChart₂ hd).hom, (D.coefficientSnake hd).δ_L₃_f]
  simp

/-- **The kernel-to-boundary short complex.** For the coefficient data \(D\),
retain the actual last kernel map and the constructed positive boundary:
\[
\ker\rho_2\xrightarrow{k_{23}}\ker\rho_3
\xrightarrow{\partial}\operatorname{coker}\rho_1.
\]

Source: derived here. -/
def boundaryLeftRow := ShortComplex.mk (D.kernelMap₂₃ hd) (D.boundary hd)
  (D.kernelMap_boundary hd)

/-- **The boundary-to-quotient short complex.** For \(D\), use
\[
\ker\rho_3\xrightarrow{\partial}\operatorname{coker}\rho_1
\xrightarrow{q_{12}}\operatorname{coker}\rho_2.
\]

Source: derived here. -/
def boundaryRightRow := ShortComplex.mk (D.boundary hd) (D.cokernelMap₁₂ hd)
  (D.boundary_cokernelMap hd)

/-- **The original kernel-to-boundary row is the native snake row.** For \(D\),
the actual three endpoint charts give
\[
L_1'\cong(\ker\rho_2\xrightarrow{k_{23}}\ker\rho_3\xrightarrow{\partial}
\operatorname{coker}\rho_1).
\]

Source: derived here. -/
def boundaryLeftRowIso : (D.coefficientSnake hd).L₁' ≅ D.boundaryLeftRow hd :=
  ShortComplex.isoMk (D.kernelChart₂ hd) (D.kernelChart₃ hd) (D.cokernelChart₁ hd)
    (D.kernelChart_g hd).symm (by simp [boundary, Category.assoc])

/-- **The original boundary-to-quotient row is the native snake row.** For \(D\),
\[
L_2'\cong(\ker\rho_3\xrightarrow{\partial}\operatorname{coker}\rho_1
\xrightarrow{q_{12}}\operatorname{coker}\rho_2).
\]

Source: derived here. -/
def boundaryRightRowIso : (D.coefficientSnake hd).L₂' ≅ D.boundaryRightRow hd :=
  ShortComplex.isoMk (D.kernelChart₃ hd) (D.cokernelChart₁ hd) (D.cokernelChart₂ hd)
    (by simp [boundary, Category.assoc]) (D.cokernelChart_f hd).symm

/-- **Exactness at the last relation kernel.** For \(D\),
\[
\operatorname{im}k_{23}=\ker\partial.
\]
The equality follows from the actual native snake row, without a proposed
limit exactness premise.

Source: derived here. -/
theorem boundaryLeftRow_exact : (D.boundaryLeftRow hd).Exact :=
  ShortComplex.exact_of_iso (D.boundaryLeftRowIso hd)
    (D.coefficientSnake hd).L₁'_exact

/-- **Exactness at the first relation quotient.** For \(D\),
\[
\operatorname{im}\partial=\ker q_{12}.
\]

Source: derived here. -/
theorem boundaryRightRow_exact : (D.boundaryRightRow hd).Exact :=
  ShortComplex.exact_of_iso (D.boundaryRightRowIso hd)
    (D.coefficientSnake hd).L₂'_exact

/-- **Positive primitive rule for the actual coefficient boundary.** Let
\(U\) be an \(R\)-module, \(x_3:U\to\ker\rho_3\), \(x_2:U\to P_2\), and
\(x_1:U\to M_1\). If the actual coefficient lifts satisfy
\[
x_2P.g=x_3\iota_3,\qquad x_1M.f=x_2\rho_2,
\]
then
\[
x_3\partial=x_1\pi_1.
\]
These are primitive square hypotheses, not a prescribed boundary value.

Source: derived here. -/
theorem boundary_eq {U : ModuleCat.{vM} R}
    (x₃ : U ⟶ kernel D.relation₃) (x₂ : U ⟶ D.pairRow.X₂) (x₁ : U ⟶ D.M.X₁)
    (h₂ : x₂ ≫ D.pairRow.g = x₃ ≫ kernel.ι D.relation₃)
    (h₁ : x₁ ≫ D.M.f = x₂ ≫ D.relation₂) :
    x₃ ≫ D.boundary hd = x₁ ≫ cokernel.π D.relation₁ := by
  have hκ : (D.kernelChart₃ hd).inv ≫ (D.coefficientSnake hd).v₀₁.τ₃ =
      kernel.ι D.relation₃ :=
    PreservesKernel.iso_inv_ι ShortComplex.π₃ (D.relationMap hd)
  have hh₂ : x₂ ≫ (D.coefficientSnake hd).L₁.g =
      (x₃ ≫ (D.kernelChart₃ hd).inv) ≫ (D.coefficientSnake hd).v₀₁.τ₃ := by
    rw [Category.assoc, hκ]
    exact h₂
  have hh₁ : x₁ ≫ (D.coefficientSnake hd).L₂.f =
      x₂ ≫ (D.coefficientSnake hd).v₁₂.τ₂ := h₁
  calc
    x₃ ≫ D.boundary hd =
        ((x₃ ≫ (D.kernelChart₃ hd).inv) ≫ (D.coefficientSnake hd).δ) ≫
          (D.cokernelChart₁ hd).hom := by simp only [boundary, Category.assoc]
    _ = (x₁ ≫ (D.coefficientSnake hd).v₂₃.τ₁) ≫ (D.cokernelChart₁ hd).hom := by
      rw [(D.coefficientSnake hd).δ_eq _ x₂ x₁ hh₂ hh₁]
    _ = x₁ ≫ cokernel.π D.relation₁ := by
      rw [Category.assoc, D.cokernelChart₁_π_hom hd]

/-- **Elementwise lifting criterion.** For \(D\) and an actual element
\(z\in\ker\rho_3\),
\[
\partial(z)=0\quad\Longleftrightarrow\quad
\exists y\in\ker\rho_2,\ k_{23}(y)=z.
\]
No projectivity hypothesis is needed for individual elements.

Source: derived here. -/
theorem boundary_apply_eq_zero_iff (z : kernel D.relation₃) :
    (D.boundary hd).hom z = 0 ↔
      ∃ y : kernel D.relation₂, (D.kernelMap₂₃ hd).hom y = z := by
  constructor
  · exact (ShortComplex.moduleCat_exact_iff (D.boundaryLeftRow hd)).1
      (D.boundaryLeftRow_exact hd) z
  · rintro ⟨y, rfl⟩
    have h := congrArg (fun f => f.hom y) (D.kernelMap_boundary hd)
    exact h

/-- **The first coefficient kernel map is monic.** For \(D\),
\[
\operatorname{Mono}(k_{12}).
\]
The original pair injection is monic, and the native outer row preserves it.

Source: derived here. -/
theorem kernelMap₁₂_mono : Mono (D.kernelMap₁₂ hd) := by
  letI : Mono D.pairRow.f := D.pairRow_shortExact.mono_f
  have h : D.kernelMap₁₂ hd = (D.kernelChart₁ hd).inv ≫
      (D.coefficientSnake hd).L₀.f ≫ (D.kernelChart₂ hd).hom := by
    rw [Category.assoc, D.kernelChart_f hd]
    simp
  rw [h]
  infer_instance

/-- **The last coefficient quotient map is epic.** For \(D\),
\[
\operatorname{Epi}(q_{23}).
\]
The original last coefficient projection is epic, and the native outer quotient
row preserves it.

Source: derived here. -/
theorem cokernelMap₂₃_epi : Epi (D.cokernelMap₂₃ hd) := by
  letI : Epi D.M.g := D.hM.epi_g
  have h : D.cokernelMap₂₃ hd = (D.cokernelChart₂ hd).inv ≫
      (D.coefficientSnake hd).L₃.g ≫ (D.cokernelChart₃ hd).hom := by
    rw [Category.assoc, D.cokernelChart_g hd]
    simp
  rw [h]
  infer_instance

/-- **Short exactness is precisely vanishing of the actual obstruction.**
For the original short exact coefficient data \(D\),
\[
0\to\ker\rho_1\to\ker\rho_2\to\ker\rho_3\to0
\quad\Longleftrightarrow\quad \partial=0.
\]
The boundary is the constructed positive native boundary, so this criterion
does not hide an assumed exactness conclusion.

Source: derived here. -/
theorem kernelRow_shortExact_iff_boundary_zero :
    (D.kernelRow hd).ShortExact ↔ D.boundary hd = 0 := by
  constructor
  · intro h
    letI : Epi (D.kernelMap₂₃ hd) := h.epi_g
    apply (cancel_epi (D.kernelMap₂₃ hd)).1
    rw [D.kernelMap_boundary hd, comp_zero]
  · intro h
    have hsurj : Function.Surjective (D.kernelMap₂₃ hd) := by
      intro z
      apply (D.boundary_apply_eq_zero_iff hd z).1
      rw [h]
      rfl
    exact ShortComplex.ShortExact.mk' (D.kernelRow_exact hd)
      (D.kernelMap₁₂_mono hd) ((ModuleCat.epi_iff_surjective _).2 hsurj)

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact
