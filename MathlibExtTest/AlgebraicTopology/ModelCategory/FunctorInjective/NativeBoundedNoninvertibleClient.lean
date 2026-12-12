/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicTopology.ModelCategory.FunctorInjective.BoundedGenerators

/-!
# A noninvertible square for the native bounded factor

The square from `𝟙 X` to `u` has left side `𝟙 X` and right side `u`.
The actual native middle map still satisfies both original factor-leg equations.
A separate example with functions distinguishes these equations from coherence
of independently chosen objectwise comparison witnesses.
-/

set_option autoImplicit false

universe w uC vC uD vD

open CategoryTheory MorphismProperty HomotopicalAlgebra
open HomotopicalAlgebra.FunctorInjective

namespace NativeBoundedNoninvertibleClient

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] {S : Type w} [SmallCategory S]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (κLP : Cardinal.{w}) [Fact κLP.IsRegular]
  [IsCardinalLocallyPresentable C κLP] (s : D ≌ S)

example {X Y : D ⥤ C} (u : X ⟶ Y) (a : D) (hu : ¬ IsIso (u.app a)) :
    let p := Arrow.mk (𝟙 X)
    let q := Arrow.mk u
    let φ : p ⟶ q := Arrow.homMk (𝟙 X) u (by rfl)
    let b := boundedConstruction d κLP s
    let _ : OrderBot b.cardinal.ord.ToType := boundedOrdinalBottom b.cardinal
    let _ : b.family.generators.IsCardinalForSmallObjectArgument b.cardinal := b.eligible
    let native := b.factorization
    ¬ IsIso φ ∧
      native.Z.map φ = SmallObject.objMap b.family.generators b.cardinal φ ∧
      native.i.app q = native.i.app p ≫ native.Z.map φ ∧
      native.Z.map φ ≫ native.p.app q = native.p.app p ≫ u := by
  let p := Arrow.mk (𝟙 X)
  let q := Arrow.mk u
  let φ : p ⟶ q := Arrow.homMk (𝟙 X) u (by rfl)
  let b := boundedConstruction d κLP s
  let native := b.factorization
  have hLeft : (𝟙 X) ≫ native.i.app q = native.i.app p ≫ native.Z.map φ :=
    native.i.naturality φ
  refine ⟨?_, rfl, (Category.id_comp (native.i.app q)).symm.trans hLeft, native.p.naturality φ⟩
  intro hIso
  let _ : IsIso φ := hIso
  let _ : IsIso u := inferInstanceAs (IsIso φ.right)
  apply hu
  change IsIso (((evaluation D C).obj a).map u)
  infer_instance

end NativeBoundedNoninvertibleClient

namespace ObjectwiseComparisonChoice

private def inject (A : Type) : A → A ⊕ A := Sum.inl
private def project (A : Type) : A ⊕ A → A := Sum.elim id id
private def includeZero : PUnit → Bool := fun _ ↦ false
private def middle : PUnit ⊕ PUnit → Bool ⊕ Bool := Sum.map includeZero includeZero
private def atSource : PUnit ⊕ PUnit → PUnit ⊕ PUnit := fun _ ↦ Sum.inl PUnit.unit
private def atTarget : Bool ⊕ Bool → Bool ⊕ Bool := id

-- Both identity arrows factor by the left injection followed by the fold.
-- The square acts by `includeZero` on both sides and by `middle` on the sums.
example :
    ¬ Function.Surjective includeZero ∧
      middle ∘ inject PUnit = inject Bool ∘ includeZero ∧
      project Bool ∘ middle = includeZero ∘ project PUnit ∧
      atSource ∘ inject PUnit = inject PUnit ∧
      project PUnit ∘ atSource = project PUnit ∧
      atTarget ∘ inject Bool = inject Bool ∧
      project Bool ∘ atTarget = project Bool ∧
      atTarget ∘ middle ≠ middle ∘ atSource := by
  refine ⟨?_, rfl, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro onto
    obtain ⟨x, hx⟩ := onto true
    change false = true at hx
    cases hx
  · funext z
    cases z <;> rfl
  · funext x
    cases x
    rfl
  · funext z
    rcases z with x | x <;> cases x <;> rfl
  · intro coherent
    have obstruction := congrFun coherent (Sum.inr PUnit.unit)
    change (Sum.inr false : Bool ⊕ Bool) = Sum.inl false at obstruction
    cases obstruction

end ObjectwiseComparisonChoice
