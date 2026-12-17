/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveCoefficientQuotient
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Actual Hom tests of finite-projective coefficient classes

Every finite projective module supports a well-defined evaluation of the
coefficient quotient. Native precomposition gives integer-linear Hom tests
on these evaluated classes. Their collection is faithful because actual
identity probes recover finite-projective coefficient vanishing.

The test objects need not be flat, injective, or finite projective. The
well-definedness proof concerns the finite-projective source module at which
the original coefficient transformation is evaluated.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uE vE

namespace MathlibExt.FiniteProjectiveCoefficientQuotient

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive]

/-- **Every actual finite projective module evaluates the coefficient quotient.**
For a finite projective \(M\), the integer-linear map is
\(e_M:Q(F,G)\to\operatorname{Hom}(F(M),G(M))\), \([\alpha]\mapsto\alpha_M\).

**Context.** The actual vanishing kernel kills evaluation at \(M\),
so native quotient lifting supplies the map. The ring and carrier universes
remain independent and the preadditive target is arbitrary.

Source: derived here. -/
def evaluationAt (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M] :
    Class F G →ₗ[ℤ] (F.obj M ⟶ G.obj M) :=
  descend F G (NatTrans.appHom M).toIntLinearMap (by
    intro α hα
    exact (mem_vanishingKernel_iff F G α).mp hα M inferInstance inferInstance)

/-- **Finite-projective class evaluation retains the original component.**
For \(\alpha:F\Rightarrow G\), one has \(e_M([\alpha])=\alpha_M\).

**Context.** \(M\) is genuinely finite projective; no chosen coefficient
representative is substituted into the statement.

Source: derived here. -/
@[simp] theorem evaluationAt_classProjection (M : ModuleCat.{vM} R)
    [Module.Finite R M] [Module.Projective R M] (α : F ⟶ G) :
    evaluationAt F G M (classProjection F G α) = α.app M := rfl

/-- **A source Hom test of the actual coefficient class is integer-linear.**
For \(f:U\to F(M)\), the map is \(q\mapsto f\gg e_M(q)\).

**Context.** \(M\) is finite projective, while the preadditive test
object \(U\) has no flatness or finite-projectivity restriction.

Source: derived here. -/
def sourceHomTest (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M]
    (U : E) (f : U ⟶ F.obj M) : Class F G →ₗ[ℤ] (U ⟶ G.obj M) :=
  (CategoryTheory.Linear.leftComp ℤ (G.obj M) f).comp (evaluationAt F G M)

/-- **The class Hom test retains its actual coefficient representative.**
For \(\alpha:F\Rightarrow G\), the value is \(f\gg\alpha_M\).

Source: derived here. -/
@[simp] theorem sourceHomTest_classProjection (M : ModuleCat.{vM} R)
    [Module.Finite R M] [Module.Projective R M] (U : E) (f : U ⟶ F.obj M) (α : F ⟶ G) :
    sourceHomTest F G M U f (classProjection F G α) = f ≫ α.app M := rfl

/-- **The full finite-projective class Hom tests are faithful.**
A class \(q\in Q(F,G)\) is zero exactly when all actual
\(f\gg e_M(q)\) are zero for finite projective \(M\), arbitrary \(U\), and \(f\).

**Context.** The identity at each \(F(M)\) recovers its actual component;
the coefficient quotient zero criterion then gives the converse.

Source: derived here. -/
theorem class_eq_zero_iff_sourceHomTests (q : Class F G) :
    q = 0 ↔ ∀ (M : ModuleCat.{vM} R) (hfin : Module.Finite R M)
      (hproj : Module.Projective R M),
      letI : Module.Finite R M := hfin
      letI : Module.Projective R M := hproj
      ∀ (U : E) (f : U ⟶ F.obj M), sourceHomTest F G M U f q = 0 := by
  obtain ⟨α, rfl⟩ := (vanishingKernel F G).mkQ_surjective q
  rw [classProjection_eq_zero_iff]
  constructor
  · intro h M hfin hproj
    letI : Module.Finite R M := hfin
    letI : Module.Projective R M := hproj
    intro U f
    change f ≫ α.app M = 0
    rw [h M hfin hproj, comp_zero]
  · intro h M hfin hproj
    letI : Module.Finite R M := hfin
    letI : Module.Projective R M := hproj
    have hi := h M hfin hproj (F.obj M) (𝟙 _)
    simpa only [sourceHomTest_classProjection, Category.id_comp] using hi

/-- **The evaluated class Hom tests recover equality of classes.**
Two classes \(q,q'\) agree if every finite-projective source Hom test
has the same value on both classes.

**Context.** The difference \(q-q'\) lies in the actual integer quotient
module; native linearity turns equality into the faithful zero test.

Source: derived here. -/
theorem class_eq_of_sourceHomTests (q q' : Class F G)
    (h : ∀ (M : ModuleCat.{vM} R) (hfin : Module.Finite R M)
      (hproj : Module.Projective R M),
      letI : Module.Finite R M := hfin
      letI : Module.Projective R M := hproj
      ∀ (U : E) (f : U ⟶ F.obj M), sourceHomTest F G M U f q =
        sourceHomTest F G M U f q') : q = q' := by
  apply sub_eq_zero.mp
  apply (class_eq_zero_iff_sourceHomTests F G (q - q')).mpr
  intro M hfin hproj
  letI : Module.Finite R M := hfin
  letI : Module.Projective R M := hproj
  intro U f
  rw [map_sub, h M hfin hproj U f, sub_self]

/-- **Changing the source test object keeps its original composition.**
For \(u:U'\to U\), the class probe satisfies
\(P_{u\gg f}(q)=u\gg P_f(q)\).

**Context.** \(M\) is finite projective and all Hom maps are the native
maps of the preadditive target, with no flatness assumption on \(U,U'\).

Source: derived here. -/
theorem sourceHomTest_precomp (M : ModuleCat.{vM} R)
    [Module.Finite R M] [Module.Projective R M] {U U' : E}
    (u : U' ⟶ U) (f : U ⟶ F.obj M) (q : Class F G) :
    sourceHomTest F G M U' (u ≫ f) q = u ≫ sourceHomTest F G M U f q := by
  exact Category.assoc u f (evaluationAt F G M q)

end MathlibExt.FiniteProjectiveCoefficientQuotient
