/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordFunctorResidualSequence
public import MathlibExt.Algebra.Homology.ShortComplex.NativeSnakeExactFunctorComposition
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Actual finite-word coefficient obstructions under scalar restriction

For a ring homomorphism \(f:S\to R\), the native scalar-restriction functor
\(\operatorname{ModuleCat}(R)\to\operatorname{ModuleCat}(S)\) is additive,
faithful and finite exact. It therefore maps the actual positive finite-word
coefficient boundary, its original-limit image, and its residual quotient short
exact sequence through the selected native comparison charts.

Vanishing of the actual coefficient obstruction is reflected under scalar
restriction without injectivity of \(f\) or flatness of \(R\) over \(S\).
Composition of scalar restrictions uses the existing native natural isomorphism
and the proved coherence of native snake functor transport.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ShortComplex.SnakeInput

universe uR uS uT vM

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]
  {d : ℕ} (D : CoefficientSequence.{uR, vM} R d) (hd : 0 < d) (f : S →+* R)

/-- **The actual scalar-restricted finite-word coefficient boundary.**
For \(D\), \(d>0\), and any ring homomorphism \(f:S\to R\), native scalar
restriction \(U_f\) gives the actual positive boundary
\[
\partial_f:\ker U_f(\rho_3)\to\operatorname{coker}U_f(\rho_1).
\]
Its selected data follow from native finite exactness; no injectivity or
flatness hypothesis on \(f\) is imposed.

Source: derived here. -/
def restrictedCoefficientBoundary :
    kernel ((ModuleCat.restrictScalars.{vM} f).map D.relation₃) ⟶
      cokernel ((ModuleCat.restrictScalars.{vM} f).map D.relation₁) :=
  D.mappedCoefficientBoundary hd (ModuleCat.restrictScalars f)
    (MapsSelectedRows.of_finiteExact (D.coefficientSnake hd) (ModuleCat.restrictScalars f))

/-- **Scalar restriction reflects the actual coefficient obstruction.**
For \(D\), \(d>0\), and \(f:S\to R\),
\[
\partial=0\quad\Longleftrightarrow\quad\partial_f=0.
\]
The faithful native restriction functor and actual kernel/quotient charts
prove the equivalence; the ring homomorphism may have a nontrivial kernel.

Source: derived here. -/
theorem restrictedCoefficientBoundary_eq_zero_iff :
    D.boundary hd = 0 ↔ D.restrictedCoefficientBoundary hd f = 0 :=
  D.mappedCoefficientBoundary_eq_zero_iff hd (ModuleCat.restrictScalars f)
    (MapsSelectedRows.of_finiteExact (D.coefficientSnake hd) (ModuleCat.restrictScalars f))

/-- **Nonzero actual scalar-restricted coefficient obstruction.**
For \(D\), \(d>0\), and \(f:S\to R\), if the original actual boundary is
nonzero, then
\[
\partial_f\ne0.
\]

Source: derived here. -/
theorem restrictedCoefficientBoundary_ne_zero (hδ : D.boundary hd ≠ 0) :
    D.restrictedCoefficientBoundary hd f ≠ 0 :=
  fun hz => hδ ((D.restrictedCoefficientBoundary_eq_zero_iff hd f).2 hz)

/-- **The actual original-limit image under scalar restriction.**
For \(D\) and \(f:S\to R\), assume the original last homogeneous left limit
is zero. The constructed native finite chart gives
\[
U_f(\lim B_3)\cong\ker U_f(\rho_3).
\]
Only the original chosen limit is used in this statement.

Source: derived here. -/
def restrictedOriginalLimitKernelIso
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    (ModuleCat.restrictScalars.{vM} f).obj
        (limit (finiteTower D.M.X₃ D.N.X₃ D.t.τ₃ d hd (fun i => (D.w i).τ₃))) ≅
      kernel ((ModuleCat.restrictScalars.{vM} f).map D.relation₃) :=
  D.mappedOriginalLimitKernelIso hd (ModuleCat.restrictScalars f)
    (MapsSelectedRows.of_finiteExact (D.coefficientSnake hd) (ModuleCat.restrictScalars f)) h₃

/-- **The actual scalar-restricted original-limit obstruction row is exact.**
For \(D,f\), assume the last two original homogeneous left limits zero. Then
\[
\operatorname{im}U_f(\ell_{23})=\ker\partial_{f,L}.
\]
The row uses the literal scalar-restriction image of the original chosen limits.

Source: derived here. -/
theorem restrictedOriginalLimitBoundaryRow_exact
    (h₂ : IsZero (limit (PeriodTwo.leftTower D.M.X₂ D.t.τ₂)))
    (h₃ : IsZero (limit (PeriodTwo.leftTower D.M.X₃ D.t.τ₃))) :
    (D.mappedOriginalLimitBoundaryRow hd (ModuleCat.restrictScalars f)
      (MapsSelectedRows.of_finiteExact (D.coefficientSnake hd)
        (ModuleCat.restrictScalars f)) h₂ h₃).Exact :=
  D.mappedOriginalLimitBoundaryRow_exact hd (ModuleCat.restrictScalars f)
    (MapsSelectedRows.of_finiteExact (D.coefficientSnake hd) (ModuleCat.restrictScalars f)) h₂ h₃

/-- **The actual scalar-restricted residual quotient sequence is short exact.**
For \(D,f\), native finite exactness gives
\[
0\to\operatorname{coker}\partial_f\to U_f(\operatorname{coker}\rho_2)
\to U_f(\operatorname{coker}\rho_3)\to0.
\]
The first endpoint is compared by the actual native residual isomorphism.

Source: derived here. -/
theorem restrictedResidualRow_shortExact :
    (D.mappedResidualRow hd (ModuleCat.restrictScalars f)
      (MapsSelectedRows.of_finiteExact (D.coefficientSnake hd)
        (ModuleCat.restrictScalars f))).ShortExact :=
  D.mappedResidualRow_shortExact hd (ModuleCat.restrictScalars f)
    (MapsSelectedRows.of_finiteExact (D.coefficientSnake hd) (ModuleCat.restrictScalars f))

/-- **Actual composition of scalar-restricted snake inputs.**
Let \(f:S\to R\), \(g:T\to S\), and let \(A\) be an actual native snake
input over \(R\). The native restriction-composition natural isomorphism and
finite-exact snake coherence give
\[
U_{f\circ g}(A)\cong U_g(U_f(A)).
\]
The four rows keep their original scalar-restriction maps and module carriers.

Source: derived here. -/
def restrictedSnakeCompIso (A : SnakeInput (ModuleCat.{vM} R)) (g : T →+* S) :
    A.mapFiniteExact (ModuleCat.restrictScalars (f.comp g)) ≅
      (A.mapFiniteExact (ModuleCat.restrictScalars f)).mapFiniteExact
        (ModuleCat.restrictScalars g) :=
  A.mapTransformationIso
    (MapsSelectedRows.of_finiteExact A (ModuleCat.restrictScalars (f.comp g)))
    (MapsSelectedRows.of_finiteExact A
      (ModuleCat.restrictScalars f ⋙ ModuleCat.restrictScalars g))
    (ModuleCat.restrictScalarsComp g f) ≪≫
      A.mapFiniteExactCompIso (ModuleCat.restrictScalars f) (ModuleCat.restrictScalars g)

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact
