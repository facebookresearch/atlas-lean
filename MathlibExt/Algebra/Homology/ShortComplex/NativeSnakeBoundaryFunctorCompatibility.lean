/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeSnakeMappedFunctorInput

/-!
# Functor compatibility of the actual positive native snake boundary

For a native snake input \(S\) in an abelian category and selected preservation
data for \(F\), the positive boundary of the actual mapped input is exactly
\(F(S.\delta)\). The proof maps the original pullback primitive and cancels its
actual mapped epimorphic projection. It does not assume a boundary square.

The two connecting short complexes therefore map to the actual two native
connecting rows. Their exactness is earned under the selected input hypotheses,
without imposing global exactness on \(F\) or preserving countable limits.
Faithful selected functors reflect vanishing of this actual boundary.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE

namespace CategoryTheory.ShortComplex.SnakeInput

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (S : SnakeInput C) (F : C ⥤ E) [F.PreservesZeroMorphisms]
  (h : MapsSelectedRows S F)

/-- **The positive mapped native boundary is the original functor image.**
For abelian \(C,E\), the native input \(S\), zero-preserving \(F:C\to E\),
and its actual selected preservation data \(h\),
\[
F(S.\delta)=(FS).\delta.
\]
Map the original positive primitive from \(S.P\) and cancel the actual epic
map \(F(\operatorname{snd})\). No proposed boundary square is a hypothesis.

Source: derived here. -/
theorem map_δ : F.map S.δ = (S.mapSelected F h).δ := by
  letI := h.primitive_epi
  apply (cancel_epi (F.map (pullback.snd S.L₁.g S.v₀₁.τ₃ : S.P ⟶ S.L₀.X₃))).1
  have hp := S.mapped_primitive_equations F h
  calc
    F.map (pullback.snd S.L₁.g S.v₀₁.τ₃ : S.P ⟶ S.L₀.X₃) ≫ F.map S.δ =
        F.map ((pullback.snd S.L₁.g S.v₀₁.τ₃ : S.P ⟶ S.L₀.X₃) ≫ S.δ) :=
      (F.map_comp _ _).symm
    _ = F.map (S.φ₁ ≫ S.v₂₃.τ₁) := congrArg F.map S.snd_δ
    _ = F.map S.φ₁ ≫ F.map S.v₂₃.τ₁ := F.map_comp _ _
    _ = F.map (pullback.snd S.L₁.g S.v₀₁.τ₃ : S.P ⟶ S.L₀.X₃) ≫
        (S.mapSelected F h).δ :=
      ((S.mapSelected F h).δ_eq _ _ _ hp.1 hp.2).symm

/-- **Actual positive primitives map through the coefficient functor.**
For \(S,F,h\), let \(x_3:A\to S.L_0.X_3\), \(x_2:A\to S.L_1.X_2\),
\(x_1:A\to S.L_2.X_1\) satisfy the actual two primitive squares. Then
\[
F(x_3)(FS).\delta=F(x_1)F(S.v_{23}.\tau_1).
\]
The squares are hypotheses about original input maps, not the boundary value.

Source: derived here. -/
theorem mapped_δ_eq {A : C} (x₃ : A ⟶ S.L₀.X₃) (x₂ : A ⟶ S.L₁.X₂)
    (x₁ : A ⟶ S.L₂.X₁) (h₂ : x₂ ≫ S.L₁.g = x₃ ≫ S.v₀₁.τ₃)
    (h₁ : x₁ ≫ S.L₂.f = x₂ ≫ S.v₁₂.τ₂) :
    F.map x₃ ≫ (S.mapSelected F h).δ = F.map x₁ ≫ F.map S.v₂₃.τ₁ := by
  rw [← S.map_δ F h, ← F.map_comp, S.δ_eq x₃ x₂ x₁ h₂ h₁, F.map_comp]

/-- **The first connecting row has its actual functor-image comparison.**
For \(S,F,h\), the endpoints agree literally and the proved boundary equation
gives
\[
F(S.L_1')\cong(FS).L_1'.
\]
All three endpoint isomorphisms are identities; no new model is substituted.

Source: derived here. -/
def mappedLeftConnectingIso : S.L₁'.map F ≅ (S.mapSelected F h).L₁' :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simpa using (S.map_δ F h).symm)

/-- **The last connecting row has its actual functor-image comparison.**
For \(S,F,h\),
\[
F(S.L_2')\cong(FS).L_2'.
\]
The two boundaries agree by the earned positive primitive comparison.

Source: derived here. -/
def mappedRightConnectingIso : S.L₂'.map F ≅ (S.mapSelected F h).L₂' :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simpa using (S.map_δ F h).symm) (by simp)

/-- **The actual first connecting row remains exact.** For \(S,F,h\),
\[
\operatorname{im}F(S.L_0.g)=\ker F(S.\delta).
\]
This follows from the mapped native snake input under the selected hypotheses.

Source: derived here. -/
theorem mappedLeftConnecting_exact : (S.L₁'.map F).Exact :=
  ShortComplex.exact_of_iso (S.mappedLeftConnectingIso F h).symm
    (S.mapSelected F h).L₁'_exact

/-- **The actual last connecting row remains exact.** For \(S,F,h\),
\[
\operatorname{im}F(S.\delta)=\ker F(S.L_3.f).
\]

Source: derived here. -/
theorem mappedRightConnecting_exact : (S.L₂'.map F).Exact :=
  ShortComplex.exact_of_iso (S.mappedRightConnectingIso F h).symm
    (S.mapSelected F h).L₂'_exact

/-- **The actual outer kernel row remains exact.** For \(S,F,h\),
\[
\operatorname{im}F(S.L_0.f)=\ker F(S.L_0.g).
\]
The native mapped input proves this from selected vertical-kernel preservation.

Source: derived here. -/
theorem mappedKernelRow_exact : (S.L₀.map F).Exact :=
  (S.mapSelected F h).L₀_exact

/-- **The actual outer quotient row remains exact.** For \(S,F,h\),
\[
\operatorname{im}F(S.L_3.f)=\ker F(S.L_3.g).
\]

Source: derived here. -/
theorem mappedCokernelRow_exact : (S.L₃.map F).Exact :=
  (S.mapSelected F h).L₃_exact

/-- **A faithful selected functor reflects boundary vanishing.** If \(F\)
is faithful and has the actual selected data \(h\), then
\[
S.\delta=0\quad\Longleftrightarrow\quad(FS).\delta=0.
\]
This is a statement about the original and actual mapped native boundaries.

Source: derived here. -/
theorem map_δ_eq_zero_iff [F.Faithful] : S.δ = 0 ↔ (S.mapSelected F h).δ = 0 := by
  constructor
  · intro hz
    rw [← S.map_δ F h, hz, F.map_zero]
  · intro hz
    apply F.map_injective
    rw [S.map_δ F h, hz, F.map_zero]

/-- **Finite-exact functors map the positive native boundary.** For additive
\(F:C\to E\) preserving finite limits and finite colimits,
\[
F(S.\delta)=(\operatorname{mapFiniteExact}(S,F)).\delta.
\]
No infinite-limit preservation is part of this conclusion.

Source: derived here. -/
theorem mapFiniteExact_δ (S : SnakeInput C) (F : C ⥤ E)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.map S.δ = (S.mapFiniteExact F).δ :=
  S.map_δ F (MapsSelectedRows.of_finiteExact S F)

end CategoryTheory.ShortComplex.SnakeInput
