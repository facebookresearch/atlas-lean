/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Span.Basic
public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneClassVanishing
public import MathlibExtTest.Algebra.Category.ModuleCat.SixRightDerivedObstructionClasses

/-!
# Actual linear first-derived classes over the six-element ring

Use the original integer multiplication-by-six and quotient sequence from the
published client. Native coextension to \(R=\mathbb Z/6\) supplies its nonzero
identity connecting class. Testing by the rank-one free \(R\)-module turns that
element into an actual first-derived annihilator morphism.

Its additive order is exactly six. The general coefficient-class homomorphism
shows that natural scalar coefficients two and three act nontrivially on this
morphism, while their two composite actions vanish. The coefficient ring itself
is the same genuine nonflat integer module from the scalar-extension client.
All native derived-category and resolution contexts remain explicit.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open MathlibExtTest.NonflatSixMappedHomologyDefect
open MathlibExtTest.SixRightDerivedObstructionClasses
open MathlibExtTest.CoextensionSixMappedHomologyDefect (identityElement)

namespace MathlibExtTest.SixLinearRightDerivedClasses

local instance coextension_additive : Γ.Additive := by
  constructor
  intro X Y f g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change (f.hom + g.hom).comp φ = f.hom.comp φ + g.hom.comp φ
  rfl

local instance coextension_preservesFiniteLimits : PreservesFiniteLimits Γ := by
  letI : Γ.IsRightAdjoint := (ModuleCat.restrictCoextendScalarsAdj ringMap).isRightAdjoint
  infer_instance

variable [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- **The testing object is the rank-one free coefficient module.** Its ring is
\(R=\mathbb Z/6\), with the same original integer ring map. It lies in the
published target category \(D\), in the smallest carrier universe.

Source: derived here. -/
abbrev Test : D := ModuleCat.of R R

/-- **The original identity element gives an actual input morphism.** The
\(R\)-linear map from the rank-one module to \(\Gamma(A)\) sends one to the
published identity map of \(A\). This is a native span-singleton linear map.
The original coefficient and native contexts are unchanged.

Source: derived here. -/
def identityInput : Test ⟶ Γ.obj A :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _ identityElement)

/-- **The published nonzero first-derived element gives an actual morphism.**
The \(R\)-linear map \(R\to R^1\Gamma(M)\) sends one to the published identity
connecting class. It uses the same original short exact sequence and native contexts.

Source: derived here. -/
def identityMorphism : Test ⟶ (Γ.rightDerived 1).obj M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _ identityClass)

/-- **The actual morphism factors through the original connecting map.**
The rank-one input followed by the published connecting map is exactly the
morphism of the identity connecting class. This follows from native linear
composition with a span-singleton map, in the displayed contexts.

Source: derived here. -/
theorem identityMorphism_connecting : identityMorphism = identityInput ≫ connecting := by
  apply ModuleCat.hom_ext
  change LinearMap.toSpanSingleton R _ (connecting.hom identityElement) =
    connecting.hom.comp (LinearMap.toSpanSingleton R _ identityElement)
  exact (LinearMap.comp_toSpanSingleton connecting.hom identityElement).symm

/-- **The same identity class is an actual annihilator morphism.** For the
published original integer short exact sequence, the identity morphism is
annihilated by \(R^1\Gamma(6)\). Its class belongs to the native coyoneda kernel
at the rank-one testing object. All native contexts are displayed above.

Source: derived here. -/
def identityKernelClass : Γ.rightDerivedOneKernelClasses originalSequence Test :=
  ⟨identityMorphism, by
    change identityMorphism ≫ (Γ.rightDerived 1).map originalSequence.f = 0
    rw [identityMorphism_connecting, Category.assoc]
    change identityInput ≫ (Γ.nativeRightDerivedZeroConnecting originalSequence
      originalSequence_shortExact ≫ (Γ.rightDerived 1).map originalSequence.f) = 0
    rw [nativeRightDerivedZeroConnecting_comp_zero, comp_zero]⟩

/-- **The actual annihilator morphism is nonzero.** Its value at the element
one of the rank-one free testing module is the published nonzero identity
connecting class. This retains a genuine first-derived witness over \(R=\mathbb Z/6\).

Source: derived here. -/
theorem identityKernelClass_ne_zero : identityKernelClass ≠ 0 := by
  intro h
  have hm : identityMorphism = 0 := congrArg Subtype.val h
  have hc := congrArg (fun f : Test ⟶ (Γ.rightDerived 1).obj M => f.hom (1 : R)) hm
  change (1 : R) • identityClass = 0 at hc
  rw [one_smul] at hc
  exact identityClass_ne_zero hc

/-- **The linear annihilator class has exact additive order six.** For every
\(n\in\mathbb N\), \(n\) times the actual class is zero exactly when
\(6\mid n\) in \(\mathbb Z\). Evaluation at one gives the necessary condition;
\(R\)-linearity gives sufficiency. The displayed native contexts are retained.

Source: derived here. -/
theorem identityKernelClass_annihilator (n : ℕ) :
    n • identityKernelClass = 0 ↔ (6 : ℤ) ∣ (n : ℤ) := by
  constructor
  · intro h
    have hm : n • identityMorphism = 0 := congrArg Subtype.val h
    have hc := congrArg (fun f : Test ⟶ (Γ.rightDerived 1).obj M => f.hom (1 : R)) hm
    change n • ((1 : R) • identityClass) = 0 at hc
    rw [one_smul] at hc
    exact (identityClass_annihilator n).mp hc
  · intro h
    have hc := (identityClass_annihilator n).mpr h
    apply Subtype.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change n • (r • identityClass) = 0
    simpa only [smul_nsmul, smul_zero] using congrArg (fun x => r • x) hc

/-- **The identity morphism has actual universal cokernel coordinates.** Its
inverse linear coordinate is a morphism from the rank-one testing module into
\(\operatorname{coker}(\Gamma(q))\). Its obstruction inclusion is the actual
identity morphism. The original short exact sequence and native contexts are retained.

Source: derived here. -/
def identityCoordinate : Test ⟶ cokernel (Γ.map originalSequence.g) :=
  (Γ.rightDerivedOneClassLinearEquiv originalSequence originalSequence_shortExact Test).symm
    identityKernelClass

/-- **The identity coordinate retains its original first-derived inclusion.**
Composition with the published obstruction inclusion gives the nonzero
identity morphism from the rank-one module. The contexts are the displayed ones.

Source: derived here. -/
theorem identityCoordinate_inclusion :
    identityCoordinate ≫ Γ.rightDerivedOneObstructionInclusion originalSequence
      originalSequence_shortExact = identityMorphism := by
  let e := Γ.rightDerivedOneClassLinearEquiv originalSequence originalSequence_shortExact Test
  exact congrArg Subtype.val (e.apply_symm_apply identityKernelClass)

/-- **The general additive coefficient map gives the actual scalar action.**
For every \(n\in\mathbb N\), the published scalar coefficient \(n1_\Gamma\)
acts on the actual annihilator morphism by \(n\)-fold addition. This is the
specialization of the new coefficient-class additive homomorphism to the
original sequence and testing object, with all native contexts retained.

Source: derived here. -/
theorem identityKernelClass_coefficient_action (n : ℕ) :
    rightDerivedOneClassCoefficient (scalarCoefficient n) originalSequence Test
      identityKernelClass = n • identityKernelClass := by
  change rightDerivedOneClassCoefficient (n • 𝟙 Γ) originalSequence Test
    identityKernelClass = n • identityKernelClass
  rw [rightDerivedOneClassCoefficient_nsmul n (𝟙 Γ) originalSequence
    originalSequence_shortExact Test, rightDerivedOneClassCoefficient_id]
  rfl

/-- **Scalar coefficients two and three retain nonzero class actions.** Both
published natural scalar coefficients act nontrivially on the actual first-derived
annihilator morphism. The original integer sequence and native contexts are retained.

Source: derived here. -/
theorem identityKernelClass_two_three_actions :
    rightDerivedOneClassCoefficient (scalarCoefficient 2) originalSequence Test
        identityKernelClass ≠ 0 ∧
      rightDerivedOneClassCoefficient (scalarCoefficient 3) originalSequence Test
        identityKernelClass ≠ 0 := by
  rw [identityKernelClass_coefficient_action, identityKernelClass_coefficient_action]
  constructor
  · intro h
    have hn := (identityKernelClass_annihilator 2).mp h
    exact (by decide : ¬ (6 : ℤ) ∣ (2 : ℤ)) hn
  · intro h
    have hn := (identityKernelClass_annihilator 3).mp h
    exact (by decide : ¬ (6 : ℤ) ∣ (3 : ℤ)) hn

/-- **The two nonzero scalar class actions have zero composites.** Acting by
three then two, or two then three, sends the actual identity annihilator morphism
to zero. The coefficients are the original natural transformations over
\(R=\mathbb Z/6\), and the displayed native contexts are retained.

Source: derived here. -/
theorem identityKernelClass_composite_actions_zero :
    rightDerivedOneClassCoefficient (scalarCoefficient 2) originalSequence Test
        (rightDerivedOneClassCoefficient (scalarCoefficient 3) originalSequence Test
          identityKernelClass) = 0 ∧
      rightDerivedOneClassCoefficient (scalarCoefficient 3) originalSequence Test
        (rightDerivedOneClassCoefficient (scalarCoefficient 2) originalSequence Test
          identityKernelClass) = 0 := by
  constructor
  · rw [identityKernelClass_coefficient_action, map_nsmul,
      identityKernelClass_coefficient_action, smul_smul]
    change (6 : ℕ) • identityKernelClass = 0
    exact (identityKernelClass_annihilator 6).mpr (dvd_refl _)
  · rw [identityKernelClass_coefficient_action, map_nsmul,
      identityKernelClass_coefficient_action, smul_smul]
    change (6 : ℕ) • identityKernelClass = 0
    exact (identityKernelClass_annihilator 6).mpr (dvd_refl _)

/-- **The nonflat integer coefficient ring retains the genuine additive profile.**
The same \(R=\mathbb Z/6\) is nonflat over \(\mathbb Z\), the actual first-derived
annihilator class is nonzero, both scalar actions are nonzero, and their two
composites vanish. Every map and witness belongs to the original integer sequence.
The displayed native derived-category contexts remain hypotheses.

Source: derived here. -/
theorem nonflat_integer_additive_class_profile :
    ¬ Module.Flat ℤ R ∧ identityKernelClass ≠ 0 ∧
      (rightDerivedOneClassCoefficient (scalarCoefficient 2) originalSequence Test
          identityKernelClass ≠ 0 ∧
        rightDerivedOneClassCoefficient (scalarCoefficient 3) originalSequence Test
          identityKernelClass ≠ 0) ∧
      (rightDerivedOneClassCoefficient (scalarCoefficient 2) originalSequence Test
          (rightDerivedOneClassCoefficient (scalarCoefficient 3) originalSequence Test
            identityKernelClass) = 0 ∧
        rightDerivedOneClassCoefficient (scalarCoefficient 3) originalSequence Test
          (rightDerivedOneClassCoefficient (scalarCoefficient 2) originalSequence Test
            identityKernelClass) = 0) :=
  ⟨coefficient_not_flat, identityKernelClass_ne_zero, identityKernelClass_two_three_actions,
    identityKernelClass_composite_actions_zero⟩

end MathlibExtTest.SixLinearRightDerivedClasses
