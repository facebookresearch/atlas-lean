/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeSnakeExactFunctorComposition
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Duality of actual finite-exact snake functor transport

Map an actual native snake input through a finite-exact additive functor and
then take its native opposite, or take the native opposite first and map through
the opposite functor. The four actual rows and vertical maps agree by their
original opposite maps. Identity row maps give a coherent isomorphism of inputs.

The positive native snake boundary has the existing native opposite formula.
Its functor-image equation therefore commutes with this dual transport, without
a sign convention or an assumed comparison for a right-derived boundary.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE

namespace CategoryTheory.ShortComplex.SnakeInput

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (S : SnakeInput C) (F : C ⥤ E) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Actual finite-exact snake transport commutes with the native opposite.**
For abelian \(C,E\), finite-exact additive \(F:C\to E\), and actual input \(S\),
\[
(FS)^{\mathrm{op}}\cong F^{\mathrm{op}}(S^{\mathrm{op}}).
\]
All four row isomorphisms are identities on the literal opposite-functor objects.
The native selected universal-property data remain part of their inputs.

Source: derived here. -/
def mapFiniteExactOpIso : (S.mapFiniteExact F).op ≅ S.op.mapFiniteExact F.op where
  hom :=
    { f₀ := 𝟙 _
      f₁ := 𝟙 _
      f₂ := 𝟙 _
      f₃ := 𝟙 _
      comm₀₁ := by simp
      comm₁₂ := by simp
      comm₂₃ := by simp }
  inv :=
    { f₀ := 𝟙 _
      f₁ := 𝟙 _
      f₂ := 𝟙 _
      f₃ := 𝟙 _
      comm₀₁ := by simp
      comm₁₂ := by simp
      comm₂₃ := by simp }
  hom_inv_id := by apply ShortComplex.SnakeInput.Hom.ext <;> simp
  inv_hom_id := by apply ShortComplex.SnakeInput.Hom.ext <;> simp

/-- **The actual positive boundary commutes with opposite-functor transport.**
Under the displayed \(S,F\) hypotheses,
\[
\delta_{F^{\mathrm{op}}(S^{\mathrm{op}})}=(\delta_{FS})^{\mathrm{op}}.
\]
The equation uses the actual native snake opposite formula and the proved
finite-exact functor compatibility, with no derived-boundary identification.

Source: derived here. -/
theorem mapFiniteExact_op_δ :
    (S.op.mapFiniteExact F.op).δ = ((S.mapFiniteExact F).δ).op := by
  rw [← S.op.mapFiniteExact_δ F.op, S.op_δ, ← S.mapFiniteExact_δ F]
  rfl

/-- **The actual dual transported boundary is the opposite original functor image.**
For \(S,F\),
\[
\delta_{F^{\mathrm{op}}(S^{\mathrm{op}})}=(F(S.\delta))^{\mathrm{op}}.
\]
No connecting-square premise is introduced.

Source: derived here. -/
theorem mapFiniteExact_op_original_δ :
    (S.op.mapFiniteExact F.op).δ = (F.map S.δ).op := by
  rw [S.mapFiniteExact_op_δ F, ← S.mapFiniteExact_δ F]

end CategoryTheory.ShortComplex.SnakeInput
