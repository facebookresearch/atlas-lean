/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Integer-linear Hom probes of actual coefficient transformations

Evaluation of a natural transformation is an additive homomorphism. Combining
it with the native integer-linear precomposition and postcomposition maps
gives probes of the actual coefficient components. A full Hom test detects a
component by using its identity as a witness. No scalar action over an
arbitrary noncommutative coefficient ring is introduced.

The coefficient and test-object universes are independent. These maps retain
the original natural transformations and native hom groups; they do not
replace a functor or assume an additive comparison result.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE

namespace MathlibExt.CoefficientHom

variable {C : Type uC} [Category.{vC} C]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {F G H : C ⥤ E}

/-- **Integer-linear evaluation of a coefficient transformation.**
For an object \(X\) of \(C\), the map sends \(\alpha:F\Rightarrow G\) to
\(\alpha_X:F(X)\to G(X)\).

**Context.** \(C\) is any category and \(E\) is preadditive. The scalar ring
is the canonical \(\mathbb Z\), and no additivity of \(F,G\) is required.

Source: derived here. -/
def evaluationLinear (F G : C ⥤ E) (X : C) :
    (F ⟶ G) →ₗ[ℤ] (F.obj X ⟶ G.obj X) where
  toFun α := α.app X
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- **Evaluation keeps the original component.**
For \(\alpha:F\Rightarrow G\), \(\operatorname{ev}_X(\alpha)=\alpha_X\)
in the native hom group of the preadditive category \(E\).

Source: derived here. -/
@[simp] theorem evaluationLinear_apply (X : C) (α : F ⟶ G) :
    evaluationLinear F G X α = α.app X := rfl

/-- **A source Hom probe of a coefficient component.**
Given \(f:U\to F(X)\), the integer-linear map sends \(\alpha\) to
\(f\gg\alpha_X:U\to G(X)\).

**Context.** \(U\) is an arbitrary object of the preadditive target;
the native linear precomposition map is used without any flatness condition.

Source: derived here. -/
def sourceProbeLinear (X : C) (U : E) (f : U ⟶ F.obj X) :
    (F ⟶ G) →ₗ[ℤ] (U ⟶ G.obj X) :=
  (CategoryTheory.Linear.leftComp ℤ (G.obj X) f).comp (evaluationLinear F G X)

/-- **The source probe has its stated ordered composite.**
For \(f:U\to F(X)\) and \(\alpha:F\Rightarrow G\), the value is
\(f\gg\alpha_X\); the order is retained in every preadditive category.

Source: derived here. -/
@[simp] theorem sourceProbeLinear_apply (X : C) (U : E)
    (f : U ⟶ F.obj X) (α : F ⟶ G) :
    sourceProbeLinear X U f α = f ≫ α.app X := rfl

/-- **A target Hom probe of a coefficient component.**
For \(g:G(X)\to V\), the map is \(\alpha\mapsto\alpha_X\gg g\).

**Context.** The target \(V\) is arbitrary, and the scalar action is
the native integer action on the existing hom groups of \(E\).

Source: derived here. -/
def targetProbeLinear (X : C) (V : E) (g : G.obj X ⟶ V) :
    (F ⟶ G) →ₗ[ℤ] (F.obj X ⟶ V) :=
  (CategoryTheory.Linear.rightComp ℤ (F.obj X) g).comp (evaluationLinear F G X)

/-- **The target probe retains postcomposition.**
For \(g:G(X)\to V\), its value at \(\alpha\) is \(\alpha_X\gg g\),
using the original coefficient component in the preadditive target.

Source: derived here. -/
@[simp] theorem targetProbeLinear_apply (X : C) (V : E)
    (g : G.obj X ⟶ V) (α : F ⟶ G) :
    targetProbeLinear X V g α = α.app X ≫ g := rfl

/-- **Full source Hom tests detect zero components.**
The component \(\alpha_X\) is zero exactly when
\(f\gg\alpha_X=0\) for every \(U\) and every \(f:U\to F(X)\).

**Context.** \(E\) is preadditive. The reverse implication uses
\(U=F(X)\) and \(f=1_{F(X)}\), rather than an assumed detecting object.

Source: derived here. -/
theorem app_eq_zero_iff_source_probes (X : C) (α : F ⟶ G) :
    α.app X = 0 ↔ ∀ (U : E) (f : U ⟶ F.obj X), sourceProbeLinear X U f α = 0 := by
  constructor
  · intro h U f
    change f ≫ α.app X = 0
    rw [h, comp_zero]
  · intro h
    simpa only [sourceProbeLinear_apply, Category.id_comp] using h (F.obj X) (𝟙 _)

/-- **Full target Hom tests detect zero components.**
One has \(\alpha_X=0\) exactly when \(\alpha_X\gg g=0\) for every
\(g:G(X)\to V\) and every target \(V\).

**Context.** The preadditive target supplies zero maps, and the actual
identity \(g=1_{G(X)}\) proves the reverse implication.

Source: derived here. -/
theorem app_eq_zero_iff_target_probes (X : C) (α : F ⟶ G) :
    α.app X = 0 ↔ ∀ (V : E) (g : G.obj X ⟶ V), targetProbeLinear X V g α = 0 := by
  constructor
  · intro h V g
    change α.app X ≫ g = 0
    rw [h, zero_comp]
  · intro h
    simpa only [targetProbeLinear_apply, Category.comp_id] using h (G.obj X) (𝟙 _)

/-- **Full source probes detect equality without changing coefficients.**
For \(\alpha,\beta:F\Rightarrow G\), equality \(\alpha_X=\beta_X\)
is equivalent to equality of all \(f\gg\alpha_X\) and \(f\gg\beta_X\).

**Context.** The target is preadditive and the same object \(X\) is used
on both sides; the identity source probe supplies an actual equality witness.

Source: derived here. -/
theorem app_eq_iff_source_probes (X : C) (α β : F ⟶ G) :
    α.app X = β.app X ↔ ∀ (U : E) (f : U ⟶ F.obj X),
      sourceProbeLinear X U f α = sourceProbeLinear X U f β := by
  constructor
  · intro h U f
    change f ≫ α.app X = f ≫ β.app X
    rw [h]
  · intro h
    simpa only [sourceProbeLinear_apply, Category.id_comp] using h (F.obj X) (𝟙 _)

/-- **A mono coefficient postfactor cancels in every source probe.**
If \(\beta_X:G(X)\to H(X)\) is mono, then
\(f\gg\alpha_X\gg\beta_X=0\) exactly when \(f\gg\alpha_X=0\).

**Context.** \(f:U\to F(X)\) is arbitrary. The native cancellation law
is applied to the actual postfactor, with no exactness hypothesis.

Source: derived here. -/
theorem source_probe_comp_zero_iff (X : C) (U : E) (f : U ⟶ F.obj X)
    (α : F ⟶ G) (β : G ⟶ H) [Mono (β.app X)] :
    sourceProbeLinear X U f (α ≫ β) = 0 ↔ sourceProbeLinear X U f α = 0 := by
  change f ≫ (α.app X ≫ β.app X) = 0 ↔ f ≫ α.app X = 0
  rw [← Category.assoc]
  constructor
  · intro h
    apply (cancel_mono (β.app X)).mp
    rw [h, zero_comp]
  · intro h
    rw [h, zero_comp]

/-- **Source probes respect a change of test object.**
For \(u:U'\to U\) and \(f:U\to F(X)\), the probe satisfies
\(P_{u\gg f}(\alpha)=u\gg P_f(\alpha)\).

**Context.** All objects lie in the same preadditive target category;
the equation is the native associative composition, with no new chart.

Source: derived here. -/
theorem source_probe_precomp (X : C) {U U' : E} (u : U' ⟶ U)
    (f : U ⟶ F.obj X) (α : F ⟶ G) :
    sourceProbeLinear X U' (u ≫ f) α = u ≫ sourceProbeLinear X U f α := by
  exact Category.assoc u f (α.app X)

/-- **Coefficient naturality transports the source probe.**
For \(q:X\to Y\), one has
\(f\gg F(q)\gg\alpha_Y=f\gg\alpha_X\gg G(q)\).

**Context.** \(F,G\) are arbitrary functors and \(\alpha\) is their
actual natural transformation; the test map is \(f:U\to F(X)\).

Source: derived here. -/
theorem source_probe_naturality {X Y : C} (q : X ⟶ Y) (U : E)
    (f : U ⟶ F.obj X) (α : F ⟶ G) :
    sourceProbeLinear Y U (f ≫ F.map q) α =
      sourceProbeLinear X U f α ≫ G.map q := by
  change (f ≫ F.map q) ≫ α.app Y = (f ≫ α.app X) ≫ G.map q
  rw [Category.assoc, α.naturality, ← Category.assoc]

end MathlibExt.CoefficientHom
