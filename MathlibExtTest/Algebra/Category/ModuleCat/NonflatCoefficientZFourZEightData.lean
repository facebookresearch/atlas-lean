/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.TensorCoefficientQuotientEndHom
public import MathlibExt.Algebra.Category.ModuleCat.TensorCoefficientHomologyObstruction
public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatTensorBocksteinCoefficients
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Original integer coefficient injection and nonflat tensor probe data

The original coefficient map Z/4 → Z/8 sends x to 2x, using the native
additive quotient lift. It is an actual injective integer-linear map.
Reduction Z/8 → Z/2 is the published original coefficient map. The tensor
probe module is the published nonflat Z/2 integer module.

Original one/two/three values of the injection and original reduction
values retain all finite coefficient cases. No tensor monicity or expected
comparison is assumed; the nonflat tensor loss is proved in a separate module.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor

namespace MathlibExtTest.NonflatCoefficientZFourZEightData

/-- **The original nonflat tensor probe module is Z/2 over the integers.**
The native module-category object is \(M=\mathbb Z/2\), in carrier universe zero.

**Context.** This is the published original second coefficient object,
whose actual nonflatness over \(\mathbb Z\) is retained below as a called contract.

Source: derived here. -/
abbrev M : ModuleCat.{0} ℤ := NonflatTensorBocksteinCoefficients.V2

/-- **The original coefficient injection source is Z/4.**
The native object is \(A=\operatorname{ModuleCat.of}_{\mathbb Z}(\mathbb Z/4)\).

Source: derived here. -/
abbrev A : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)

/-- **The original coefficient injection target is the published Z/8 module.**
The native object is \(B=\mathbb Z/8\), retaining its original integer action.

Source: derived here. -/
abbrev B : ModuleCat.{0} ℤ := NonflatZ8LayerBocksteinData.V

/-- **The actual original coefficient injection is multiplication by two.**
The map \(i:\mathbb Z/4\to\mathbb Z/8\) sends \([x]_4\) to \([2x]_8\).

**Context.** Native ZMod.lift descends the original additive map
\(\mathbb Z\to\mathbb Z/8\), \(x\mapsto2x\), because it kills four.

Source: derived here. -/
def inclusion : A ⟶ B :=
  ModuleCat.ofHom (ZMod.lift 4
    ⟨(2 : ℤ) • Int.castAddHom (ZMod 8), by decide⟩).toIntLinearMap

/-- **The original coefficient reduction is the published map to Z/2.**
The map is \(q:B\to M\), \([x]_8\mapsto[x]_2\).

**Context.** The actual original reduction map, its classes and its
nonzero value at one are reused; no new reduction factory is defined.

Source: derived here. -/
abbrev reduction : B ⟶ M := NonflatTensorBocksteinCoefficients.reduction

/-- **The original injection retains its actual value at one.**
One has \(i(1)=2\) in \(\mathbb Z/8\).

**Context.** The native quotient lift evaluates the original integer
one, and the original additive map sends it to the class of two.

Source: derived here. -/
@[simp] theorem inclusion_one : inclusion (1 : ZMod 4) = (2 : ZMod 8) := by
  change ZMod.lift 4 ⟨(2 : ℤ) • Int.castAddHom (ZMod 8), by decide⟩
    ((1 : ℤ) : ZMod 4) = (2 : ZMod 8)
  rw [ZMod.lift_coe] <;> decide

/-- **The original injection retains the actual value at two.**
One has \(i(2)=4\) in \(\mathbb Z/8\).

**Context.** Additivity of the actual original injection and its
value at one give the original double value, without a tensor assumption.

Source: derived here. -/
@[simp] theorem inclusion_two : inclusion (2 : ZMod 4) = (4 : ZMod 8) := by
  calc
    inclusion (2 : ZMod 4) = inclusion ((1 : ZMod 4) + 1) := rfl
    _ = inclusion (1 : ZMod 4) + inclusion 1 := inclusion.hom.map_add _ _
    _ = (4 : ZMod 8) := by rw [inclusion_one] <;> decide

/-- **The original injection retains the actual value at three.**
One has \(i(3)=6\) in \(\mathbb Z/8\).

**Context.** The original sum of two and one retains the actual
values already proved for the original integer-linear map.

Source: derived here. -/
@[simp] theorem inclusion_three : inclusion (3 : ZMod 4) = (6 : ZMod 8) := by
  calc
    inclusion (3 : ZMod 4) = inclusion ((2 : ZMod 4) + 1) := rfl
    _ = inclusion (2 : ZMod 4) + inclusion 1 := inclusion.hom.map_add _ _
    _ = (6 : ZMod 8) := by rw [inclusion_two, inclusion_one] <;> decide

/-- **The actual original coefficient injection is injective.**
The map \(i:\mathbb Z/4\to\mathbb Z/8\), \(x\mapsto2x\), is injective.

**Context.** All four original classes have distinct actual images
\(0,2,4,6\); native finite cases retain these original coefficient values.

Source: derived here. -/
theorem inclusion_injective : Function.Injective inclusion := by
  intro a b hab
  have h0 : inclusion (0 : ZMod 4) = 0 := inclusion.hom.map_zero
  fin_cases a <;> fin_cases b <;>
    simp only [h0, inclusion_one, inclusion_two, inclusion_three] at hab <;>
    norm_num at hab ⊢

/-- **The actual original coefficient injection is monic.**
The native module-category morphism \(i:A\to B\) is monic.

**Context.** Native module-category monicity is earned by the actual
four-class injectivity proof, rather than supplied as a desired tensor outcome.

Source: derived here. -/
instance inclusion_mono : Mono inclusion :=
  (ModuleCat.mono_iff_injective _).mpr inclusion_injective

/-- **Original coefficient reduction retains every natural-number class.**
For \(n\in\mathbb N\), one has \(q([n]_8)=[n]_2\).

**Context.** The published original reduction uses the native ring
map for \(2\mid8\); this is its ordinary natural-cast preservation law.

Source: derived here. -/
theorem reduction_natCast (n : ℕ) : reduction (n : ZMod 8) = (n : ZMod 2) :=
  (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).map_natCast n

/-- **The actual tensor probe module is nonflat over the integers.**
One has \(\neg\operatorname{Flat}_{\mathbb Z}(M)\).

**Context.** The published original Z/2 coefficient nonflatness
contract is reused, with the same actual integer module carrier.

Source: derived here. -/
theorem tensor_probe_not_flat : ¬ Module.Flat ℤ M :=
  NonflatTensorBocksteinCoefficients.second_coefficient_not_flat

end MathlibExtTest.NonflatCoefficientZFourZEightData
