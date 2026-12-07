/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UniformBoundedProjectiveKFlat
public import MathlibExt.Algebra.Homology.DerivedTensor.ModuleReplacement

/-!
# Earned uniform K-flatness of the native module replacements

The existing native module factory has actual bounded-above projective cochain
representatives. Uniform bounded-projective K-flatness now supplies their full two-sided
K-flat predicate, including all arbitrary unbounded coefficient quasi-isomorphisms. No
unbounded KFlatReplacement functor is supplied to these declarations.

The native projective replacement maps remain functorial in the homotopy category. This
result earns the pointwise K-flat property of those actual representatives while preserving
the full earlier unbounded replacement-data API and its separate existence problem.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- The actual native chosen module representatives are uniformly K-flat, independently of
any global unbounded K-flat replacement data. -/
theorem moduleProjectiveCochain_uniform_isKFlat (M : ModuleCat.{u} R) :
    IsKFlat (moduleProjectiveCochain M) :=
  boundedProjective_uniform_isKFlat _ 0

/-- An actual supplied native projective resolution has a uniformly K-flat cochain
representative, without a coefficient support condition or a global replacement functor. -/
theorem projectiveResolution_uniform_isKFlat {M : ModuleCat.{u} R}
    (Q : ProjectiveResolution M) : IsKFlat Q.cochainComplex :=
  extendProjective_uniform_isKFlat Q.complex

/-- The chosen module replacement preserves every actual unbounded coefficient QI on its
left tensor action; module projectivity is already earned by native enough-projectives. -/
theorem moduleProjectiveCochain_tensorLeft_quasiIso (M : ModuleCat.{u} R)
    {L L' : Complex R} (f : L ⟶ L') [QuasiIso f] :
    QuasiIso (moduleProjectiveCochain M ◁ f) := by
  letI := moduleProjectiveCochain_uniform_isKFlat M
  infer_instance

/-- The same actual representative preserves every coefficient QI on its right tensor action. -/
theorem moduleProjectiveCochain_tensorRight_quasiIso (M : ModuleCat.{u} R)
    {L L' : Complex R} (f : L ⟶ L') [QuasiIso f] :
    QuasiIso (f ▷ moduleProjectiveCochain M) := by
  letI := moduleProjectiveCochain_uniform_isKFlat M
  infer_instance

end ModuleCat.DerivedTensor
