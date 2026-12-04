/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.SheafTorsorExtension

/-!
# Tests for the extension attached to a torsor
-/

@[expose] public section

namespace MathlibExtTest.CategoryTheory.Sites.SheafTorsorExtension

open _root_.CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type (max u v)} [Ring R]
  {M : Sheaf J (ModuleCat.{max u v} R)} (T : SheafTorsor M) [HasSheafify J (ModuleCat.{max u v} R)]

/-- The extension sequence starts at `M` and ends at the constant sheaf `R`. -/
example : T.extensionSequence.X₁ = M ∧
    T.extensionSequence.X₃ = (constantSheaf J (ModuleCat.{max u v} R)).obj (ModuleCat.of R R) :=
  ⟨rfl, rfl⟩

/-- `M ⟶ E_P` is a monomorphism. -/
example : Mono T.extensionι := inferInstance

/-- The comparison of the sheafified presheaf sequence with the extension sequence is the counit
on `M` and the identity on `E_P` and on `R`. -/
example : T.extensionSequenceIso.hom.τ₁ =
      (sheafificationAdjunction J (ModuleCat.{max u v} R)).counit.app M ∧
    T.extensionSequenceIso.hom.τ₂ = 𝟙 _ ∧ T.extensionSequenceIso.hom.τ₃ = 𝟙 _ := by
  refine ⟨((sheafificationIso M).hom_comp_eq_id.mp ?_).symm, rfl, rfl⟩
  ext1
  simp [isoSheafify_hom]

/-- The extension sequence `0 → M → E_P → R → 0` is short exact. -/
example [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
    [J.PreservesSheafification (forget (ModuleCat.{max u v} R))] :
    T.extensionSequence.ShortExact :=
  T.extensionSequence_shortExact

end MathlibExtTest.CategoryTheory.Sites.SheafTorsorExtension
