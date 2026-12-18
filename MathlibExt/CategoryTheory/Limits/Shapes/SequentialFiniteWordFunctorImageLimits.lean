/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordMappedFunctorCharts

/-!
# The functor image of the actual finite-word limit obstruction

For actual short exact coefficient data \(D\), the original homogeneous left
limits give the published original finite-word limit/kernel isomorphisms.
A selected coefficient functor \(F\) maps these isomorphisms and then uses its
native preservation of the actual relation kernels.

The resulting object is \(F(\lim B_i)\). It is not identified with
\(\lim(FB_i)\) without preservation of that actual countable limit. Exactness
of the three functor-image limit maps and the last obstruction row follows
instead from the mapped native snake input and the constructed finite charts.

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

/-- **The original last-limit functor-image model.** For \(D,F,h\), assume
only that the original last homogeneous left limit is zero. Then
\[
F(\lim B_3)\cong\ker F(\rho_3).
\]
Compose the functor image of the constructed original finite-word chart with
native selected-kernel preservation. No countable-limit preservation is used.

Source: derived here. -/
def mappedOriginalLimitKernelIso
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    F.obj (limit (finiteTower D.M.X₃ D.N.X₃ D.t.τ₃ d hd (fun i => (D.w i).τ₃))) ≅
      kernel (F.map D.relation₃) := by
  letI := h.kernel₃
  exact F.mapIso (finiteLimitNativeKernelIso D.M.X₃ D.N.X₃ D.t.τ₃ d hd
    (fun i => (D.w i).τ₃) h₃) ≪≫ PreservesKernel.iso F D.relation₃

/-- **The functor-image last-limit positive obstruction.** For \(D,F,h\)
and the proved original last homogeneous left-limit vanishing, define
\[
\partial_{F,L}:F(\lim B_3)\to\operatorname{coker}F(\rho_1)
\]
through the actual finite-model chart and the constructed mapped native
coefficient boundary.

Source: derived here. -/
def mappedOriginalLimitBoundary
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :=
  (D.mappedOriginalLimitKernelIso hd F h h₃).hom ≫
    D.mappedCoefficientBoundary hd F h

/-- **The functor-image limit obstruction is the original boundary image.**
For \(D,F,h\) and the original last left-limit vanishing,
\[
\partial_{F,L}=F(\partial_L)C_F.\mathrm{hom}.
\]
Here \(C_F\) is the native preservation chart of the original first relation
quotient. This equation is earned without comparing two countable limits.

Source: derived here. -/
theorem mappedOriginalLimitBoundary_eq
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    letI := h.cokernel₁
    D.mappedOriginalLimitBoundary hd F h h₃ =
      F.map (D.limitBoundary hd h₃) ≫ (PreservesCokernel.iso F D.relation₁).hom := by
  letI := h.kernel₃
  letI := h.cokernel₁
  change (F.map (finiteLimitNativeKernelIso D.M.X₃ D.N.X₃ D.t.τ₃ d hd
    (fun i => (D.w i).τ₃) h₃).hom ≫ (PreservesKernel.iso F D.relation₃).hom) ≫
      D.mappedCoefficientBoundary hd F h = _
  rw [Category.assoc, D.mappedCoefficientBoundary_comparison hd F h,
    ← Category.assoc, ← F.map_comp]
  rfl

/-- **The actual original last-limit coefficient image kills the obstruction.**
For \(D,F,h\), assume the original last two homogeneous left limits zero.
Then
\[
F(\ell_{23})\partial_{F,L}=0.
\]
The map is the functor image of the original chosen-limit coefficient map.

Source: derived here. -/
theorem map_limitMap_mappedBoundary
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    F.map (D.limitMap₂₃ hd) ≫ D.mappedOriginalLimitBoundary hd F h h₃ = 0 := by
  letI := h.cokernel₁
  rw [D.mappedOriginalLimitBoundary_eq hd F h h₃, ← Category.assoc,
    ← F.map_comp, D.limitMap_limitBoundary hd h₂ h₃, F.map_zero, zero_comp]

/-- **The functor image of the original three-limit row is exact.**
For \(D,F,h\), assume all three original homogeneous left limits zero. Then
\[
\operatorname{im}F(\ell_{12})=\ker F(\ell_{23}).
\]
The proof uses the mapped native outer kernel row and the functor image of the
original constructed limit-row isomorphism.

Source: derived here. -/
theorem mappedOriginalLimitRow_exact
    (h₁ : IsZero (limit (PeriodTwo.leftTower D.M.X₁ D.t.τ₁)))
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    ((D.limitRow hd h₁ h₂ h₃).map F).Exact := by
  have hk : ((D.kernelRow hd).map F).Exact :=
    ShortComplex.exact_of_iso (F.mapShortComplex.mapIso (D.kernelRowIso hd))
      ((D.coefficientSnake hd).mappedKernelRow_exact F h)
  exact ShortComplex.exact_of_iso
    (F.mapShortComplex.mapIso (D.limitRowIso hd h₁ h₂ h₃)).symm hk

/-- **The functor-image last-limit obstruction row.** For \(D,F,h\),
with the last two original homogeneous left limits zero, use
\[
F(\lim B_2)\xrightarrow{F(\ell_{23})}F(\lim B_3)
\xrightarrow{\partial_{F,L}}\operatorname{coker}F(\rho_1).
\]

Source: derived here. -/
def mappedOriginalLimitBoundaryRow
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :=
  ShortComplex.mk (F.map (D.limitMap₂₃ hd)) (D.mappedOriginalLimitBoundary hd F h h₃)
    (D.map_limitMap_mappedBoundary hd F h h₂ h₃)

/-- **The original limit-to-native-row chart at the last two vertices.**
For \(D\), with the original last two homogeneous left limits zero, let
\(J_i:\lim B_i\cong\ker\rho_i\) be the constructed charts and
\(H_i:S.L_0.X_i\cong\ker\rho_i\) the original native row charts. Then
\[
(J_2H_2^{-1})S.L_0.g=\ell_{23}(J_3H_3^{-1}).
\]
This is a consequence of the original coefficient-map naturality.

Source: derived here. -/
theorem originalLimitNativeRow_square
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    (finiteLimitNativeKernelIso D.M.X₂ D.N.X₂ D.t.τ₂ d hd
      (fun i => (D.w i).τ₂) h₂).hom ≫ (D.kernelChart₂ hd).inv ≫
        (D.coefficientSnake hd).L₀.g =
    D.limitMap₂₃ hd ≫ (finiteLimitNativeKernelIso D.M.X₃ D.N.X₃ D.t.τ₃ d hd
      (fun i => (D.w i).τ₃) h₃).hom ≫ (D.kernelChart₃ hd).inv := by
  rw [(D.kernelRowIso hd).inv.comm₂₃, ← Category.assoc,
    ← D.limitMap₂₃_chart hd h₂ h₃, Category.assoc]

/-- **The functor-image last-limit row is the actual mapped native connecting row.**
For \(D,F,h\), with the last two original homogeneous left limits zero, the
actual endpoint charts give
\[
(F(\lim B_2)\to F(\lim B_3)\to\operatorname{coker}F\rho_1)
\cong(FS).L_1'.
\]
No countable-limit comparison or connecting-square hypothesis is assumed.

Source: derived here. -/
def mappedOriginalLimitBoundaryRowIso
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    D.mappedOriginalLimitBoundaryRow hd F h h₂ h₃ ≅
      ((D.coefficientSnake hd).mapSelected F h).L₁' :=
  ShortComplex.isoMk
    (F.mapIso (finiteLimitNativeKernelIso D.M.X₂ D.N.X₂ D.t.τ₂ d hd
      (fun i => (D.w i).τ₂) h₂ ≪≫ (D.kernelChart₂ hd).symm))
    (F.mapIso (finiteLimitNativeKernelIso D.M.X₃ D.N.X₃ D.t.τ₃ d hd
      (fun i => (D.w i).τ₃) h₃ ≪≫ (D.kernelChart₃ hd).symm))
    (D.mappedCokernelChart₁ hd F h).symm
    (by
      change F.map (_ ≫ _) ≫ F.map (D.coefficientSnake hd).L₀.g =
        F.map (D.limitMap₂₃ hd) ≫ F.map (_ ≫ _)
      simpa only [F.map_comp, Category.assoc] using
        congrArg F.map (D.originalLimitNativeRow_square hd h₂ h₃))
    (by
      simp [mappedOriginalLimitBoundary, mappedOriginalLimitKernelIso,
        mappedCoefficientBoundary, mappedKernelChart₃, Category.assoc])

/-- **Exactness of the functor-image last-limit obstruction row.**
For \(D,F,h\), with the last two original homogeneous left limits zero,
\[
\operatorname{im}F(\ell_{23})=\ker\partial_{F,L}.
\]
This is the actual native mapped connecting-row exactness under selected data.

Source: derived here. -/
theorem mappedOriginalLimitBoundaryRow_exact
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    (D.mappedOriginalLimitBoundaryRow hd F h h₂ h₃).Exact :=
  ShortComplex.exact_of_iso (D.mappedOriginalLimitBoundaryRowIso hd F h h₂ h₃).symm
    ((D.coefficientSnake hd).mapSelected F h).L₁'_exact

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact
