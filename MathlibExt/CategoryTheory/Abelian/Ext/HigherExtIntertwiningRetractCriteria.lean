/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.HigherExtIntertwiningScalarRestriction

/-!
# Actual coefficient-compatible source-retract criteria

Actual source inclusion and retraction satisfy their coefficient source
squares. The constructed restricted SourceEnd maps then compose to the native
identity, as do their higher lift quotient refinements. Injectivity,
surjectivity, and original class zero reflection are earned from those actual
inverse equations, without assuming a linear inverse or faithful functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w uB

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {B : Type uB} [Ring B] {M M' : C}
  (θ : B →+* (End M)ᵐᵒᵖ) (θ' : B →+* (End M')ᵐᵒᵖ) (r : Retract M M')
  (hr : ∀ b : B, (θ' b).unop.asHom ≫ r.r = r.r ≫ (θ b).unop.asHom)
  (hi : ∀ b : B, (θ b).unop.asHom ≫ r.i = r.i ≫ (θ' b).unop.asHom)
  (Y : C) (n : ℕ)

/-- **Actual coefficient-compatible source retraction and inclusion give a native Ext inverse.**
For actual `θ,θ',r,hr,hi,Y,n`, the constructed source retraction map followed
by the actual inclusion map fixes each original Ext class under restricted coefficients.

Source: native degree-zero source composition and actual retract equation `r.i≫r.r=𝟙`.
-/
theorem coefficientPrecomposition_retract_inverse (α : Ext M Y n) :
    (coefficientPrecomposition θ' θ r.i hi Y n).hom
      ((coefficientPrecomposition θ θ' r.r hr Y n).hom α) = α := by
  change (Ext.mk₀ r.i).comp ((Ext.mk₀ r.r).comp α (zero_add n)) (zero_add n) = α
  rw [Ext.mk₀_comp_mk₀_assoc, r.retract, Ext.mk₀_id_comp]

include hi in
/-- **The actual coefficient-compatible source retraction is injective on native Ext classes.**
For actual `θ,θ',r,hr,hi,Y,n`, applying the constructed inclusion map recovers
both original classes, so equality of retraction images reflects their equality.

Source: earned actual coefficient-linear source-retract inverse.
-/
theorem coefficientPrecomposition_retract_injective :
    Function.Injective (coefficientPrecomposition θ θ' r.r hr Y n).hom := by
  intro α β hαβ
  have he := congrArg (coefficientPrecomposition θ' θ r.i hi Y n).hom hαβ
  rw [coefficientPrecomposition_retract_inverse θ θ' r hr hi Y n,
    coefficientPrecomposition_retract_inverse θ θ' r hr hi Y n] at he
  exact he

include hr in
/-- **The actual coefficient-compatible source inclusion is onto the original Ext module.**
For actual `θ,θ',r,hr,hi,Y,n`, the source-retraction image of each original
class is an actual preimage under the constructed inclusion map.

Source: earned actual coefficient-linear source-retract inverse.
-/
theorem coefficientPrecomposition_retract_surjective :
    Function.Surjective (coefficientPrecomposition θ' θ r.i hi Y n).hom := by
  intro α
  exact ⟨(coefficientPrecomposition θ θ' r.r hr Y n).hom α,
    coefficientPrecomposition_retract_inverse θ θ' r hr hi Y n α⟩

/-- **The actual coefficient-compatible higher quotient source maps have their native inverse.**
For actual `θ,θ',r,hr,hi,n,S,q`, the constructed higher quotient retraction
followed by inclusion is the original additive source-retract inverse with checked coefficients.

Source: reviewed native higher quotient source-retract inverse and checked module refinements.
-/
theorem coefficientLiftPrecomposition_retract_inverse (S : ShortComplex C)
    (q : shortExactLiftQuotient M S n) :
    (coefficientLiftPrecomposition θ' θ r.i hi S n).hom
      ((coefficientLiftPrecomposition θ θ' r.r hr S n).hom q) = q :=
  shortExactLiftSourceMap_retract_inverse M S n r q

include hi in
/-- **The actual coefficient-compatible higher quotient retraction is injective.**
For actual `θ,θ',r,hr,hi,n,S`, the constructed inclusion recovers every
original higher quotient class, giving actual equality reflection.

Source: earned coefficient-linear higher quotient source-retract inverse.
-/
theorem coefficientLiftPrecomposition_retract_injective (S : ShortComplex C) :
    Function.Injective (coefficientLiftPrecomposition θ θ' r.r hr S n).hom := by
  intro q q' hqq'
  have he := congrArg (coefficientLiftPrecomposition θ' θ r.i hi S n).hom hqq'
  rw [coefficientLiftPrecomposition_retract_inverse θ θ' r hr hi n S,
    coefficientLiftPrecomposition_retract_inverse θ θ' r hr hi n S] at he
  exact he

include hi in
/-- **The actual checked source retraction reflects zero of original higher quotient classes.**
For actual `θ,θ',r,hr,hi,n,S,q`, zero of the constructed retraction image is
equivalent to original quotient zero, using its actual injective inverse structure.

Source: earned higher quotient source-retract injectivity and native module zero preservation.
-/
theorem coefficientLiftPrecomposition_retract_zero_iff (S : ShortComplex C)
    (q : shortExactLiftQuotient M S n) :
    (coefficientLiftPrecomposition θ θ' r.r hr S n).hom q = 0 ↔ q = 0 := by
  constructor
  · intro hq
    exact coefficientLiftPrecomposition_retract_injective θ θ' r hr hi n S
      (hq.trans (map_zero (coefficientLiftPrecomposition θ θ' r.r hr S n).hom).symm)
  · rintro rfl
    exact map_zero _

end CategoryTheory.Abelian.Ext.SourceEnd
