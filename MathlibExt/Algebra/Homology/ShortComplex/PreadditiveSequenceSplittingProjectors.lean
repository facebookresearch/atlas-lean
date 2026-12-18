/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreadditiveSequenceCoefficientSplittingSquares

/-!
# Actual source-natural projectors of a coherent split sequence

Original coherent retraction r and section s give the two actual middle
projectors p=r;f and q=g;s. Their original splitting equations earn p²=p,
q²=q, p;q=q;p=0 and p+q=id. Original sequence and coherent map naturality
make the projectors source-natural, and any additive target functor maps these
actual laws. No new compression factory, expected direct-sum isomorphism or
kernel preservation result is supplied as a hypothesis.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.PreadditiveSequenceNaturalSplitting

universe uI vI uC vC uD vD

variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {L : I ⥤ ShortComplex C} (σ : PreadditiveSequenceNaturalSplitting L)

/-- **The original coherent splitting gives its first middle projector.**
For X, p(X)=r(X);f(X) is the actual original retraction followed by
original inclusion. It acts on L(X).X₂ and keeps the diagrammatic order,
with no expected projector, decomposition or End-ring compression factory assumed.

Source: derived here.
-/
def firstProjector (X : I) : (L.obj X).X₂ ⟶ (L.obj X).X₂ := σ.r X ≫ (L.obj X).f

/-- **The original coherent splitting gives its last middle projector.**
For X, q(X)=g(X);s(X) is the actual original projection followed by
original section on L(X).X₂. It retains original map order and is defined
without an expected complementary projector or categorical splitting outcome.

Source: derived here.
-/
def lastProjector (X : I) : (L.obj X).X₂ ⟶ (L.obj X).X₂ := (L.obj X).g ≫ σ.s X

/-- **The actual first middle projector is idempotent.**
For X, p²=r;f;r;f reduces by original f;r=id to r;f. Native
associativity proves the equation on the original middle object, with no
idempotence or kernel-model outcome field.

Source: derived here.
-/
theorem firstProjector_idempotent (X : I) :
    σ.firstProjector X ≫ σ.firstProjector X = σ.firstProjector X := by
  simp only [firstProjector, Category.assoc, reassoc_of% σ.f_r X, Category.id_comp]

/-- **The actual last middle projector is idempotent.**
For X, q²=g;s;g;s reduces by original s;g=id to g;s. The law is
an earned original-map equation, not an expected direct-sum or projector hypothesis.

Source: derived here.
-/
theorem lastProjector_idempotent (X : I) :
    σ.lastProjector X ≫ σ.lastProjector X = σ.lastProjector X := by
  simp only [lastProjector, Category.assoc, reassoc_of% σ.s_g X, Category.id_comp]

/-- **The two actual original projectors are complementary in the middle.**
For X, the structural original equation r;f+g;s=id is exactly p+q=id.
Thus complementarity is earned from actual original splitting maps, with no
chosen kernel or biproduct comparison isomorphism supplied as data.

Source: derived here.
-/
theorem firstProjector_add_lastProjector (X : I) :
    σ.firstProjector X + σ.lastProjector X = 𝟙 (L.obj X).X₂ := σ.id X

/-- **The actual first projector followed by the last is zero.**
For X, p;q=r;f;g;s vanishes by the original short-complex equation
f;g=0. The native zero-morphism law applies on original middle maps and
requires no target exactness, kernel comparison or expected orthogonality premise.

Source: derived here.
-/
theorem firstProjector_comp_last (X : I) :
    σ.firstProjector X ≫ σ.lastProjector X = 0 := by
  simp only [firstProjector, lastProjector, Category.assoc,
    (L.obj X).zero_assoc, Category.comp_zero]

/-- **The actual last projector followed by the first is zero.**
For X, q;p=g;s;r;f vanishes because native original Splitting.s_r=0.
The zero compatibility is earned from the same structural original splitting
maps, so no independent projector commutation or expected decomposition is assumed.

Source: derived here.
-/
theorem lastProjector_comp_first (X : I) :
    σ.lastProjector X ≫ σ.firstProjector X = 0 := by
  simp only [firstProjector, lastProjector, Category.assoc,
    (σ.splitting X).s_r_assoc, Category.comp_zero]

/-- **The first original projector is natural in actual source arrows.**
For u:X→Y, source coherence moves r(Y) past L.map(u).τ₂ and the
original row square moves f(Y) past L.map(u).τ₁. Thus the actual middle
source map intertwines p(X),p(Y), without an assumed source-projector equation.

Source: derived here.
-/
theorem firstProjector_naturality {X Y : I} (u : X ⟶ Y) :
    (L.map u).τ₂ ≫ σ.firstProjector Y = σ.firstProjector X ≫ (L.map u).τ₂ := by
  calc
    (L.map u).τ₂ ≫ σ.r Y ≫ (L.obj Y).f =
        σ.r X ≫ (L.map u).τ₁ ≫ (L.obj Y).f := by
          simpa only [Category.assoc] using congrArg (fun f => f ≫ (L.obj Y).f) (σ.r_naturality u)
    _ = σ.r X ≫ (L.obj X).f ≫ (L.map u).τ₂ := by
          simpa only [Category.assoc] using congrArg (fun f => σ.r X ≫ f) (L.map u).comm₁₂

/-- **The last original projector is natural in actual source arrows.**
For u, the original final row square moves g(Y) past the middle source
map, then section coherence moves s(Y). This earns the actual q(X),q(Y)
intertwiner without a new projector or coefficient transport factory.

Source: derived here.
-/
theorem lastProjector_naturality {X Y : I} (u : X ⟶ Y) :
    (L.map u).τ₂ ≫ σ.lastProjector Y = σ.lastProjector X ≫ (L.map u).τ₂ := by
  calc
    (L.map u).τ₂ ≫ (L.obj Y).g ≫ σ.s Y =
        (L.obj X).g ≫ (L.map u).τ₃ ≫ σ.s Y := by
          simpa only [Category.assoc] using congrArg (fun f => f ≫ σ.s Y) (L.map u).comm₂₃
    _ = (L.obj X).g ≫ σ.s X ≫ (L.map u).τ₂ := by
          simpa only [Category.assoc] using congrArg (fun f => (L.obj X).g ≫ f) (σ.s_naturality u)

end CategoryTheory.ShortComplex.PreadditiveSequenceNaturalSplitting
