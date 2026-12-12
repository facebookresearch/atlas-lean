/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.SheafTorsorExtensionPresheaf

/-!
# Tests for the presheaf extension attached to a torsor
-/

@[expose] public section

namespace MathlibExtTest.CategoryTheory.Sites.SheafTorsorExtensionPresheaf

open _root_.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]
  {M : Sheaf J (ModuleCat.{w} R)} (T : SheafTorsor M)

/-- The presheaf sequence `M ⟶ extensionPresheaf ⟶ R` is exact. -/
example : T.extensionPresheafSequence.Exact :=
  T.extensionPresheafSequence_exact

/-- Its first map is injective on sections. -/
example (U : Cᵒᵖ) : Function.Injective (T.extensionPresheafι.app U).hom :=
  T.extensionPresheafι_app_injective U

/-- The first map sends `m` to the class of `(m, 0)`. -/
example (U : Cᵒᵖ) (m : M.obj.obj U) :
    (T.extensionPresheafι.app U).hom m = (Submodule.Quotient.mk (m, 0) : T.Sections U) :=
  rfl

/-- The second map is the augmentation, the sum of the coefficients. -/
example (U : Cᵒᵖ) (m : M.obj.obj U) (g : T.P.obj.obj U →₀ R) :
    (T.extensionPresheafπ.app U).hom (Submodule.Quotient.mk (m, g) : T.Sections U) =
      Finsupp.linearCombination R (fun _ ↦ (1 : R)) g :=
  rfl

/-- In the quotient, `[p · m] = [p] + m`. -/
example (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U) :
    (Submodule.Quotient.mk (0, Finsupp.single (T.act U p m) 1) : T.Sections U) =
      Submodule.Quotient.mk (m, Finsupp.single p 1) := by
  refine ((Submodule.Quotient.eq _).mpr ?_).symm
  have h : (m, Finsupp.single p (1 : R) - Finsupp.single (T.act U p m) 1) ∈ T.relations U :=
    Submodule.subset_span ⟨⟨p, m⟩, rfl⟩
  simpa using h

/-- `diff` inverts the action at a base point. -/
example (U : Cᵒᵖ) (p₀ q : T.P.obj.obj U) : T.act U p₀ (T.diff U p₀ q) = q :=
  Equiv.ofBijective_apply_symm_apply _ (T.bijective U p₀) q

/-- Restriction sends the class of `(m, [p])` to the class of `(m|_V, [p|_V])`. -/
example {U V : Cᵒᵖ} (f : U ⟶ V) (m : M.obj.obj U) (p : T.P.obj.obj U) :
    (T.extensionPresheaf.map f).hom (Submodule.Quotient.mk (m, Finsupp.single p 1) : T.Sections U) =
      Submodule.Quotient.mk ((M.obj.map f).hom m, Finsupp.single (T.P.obj.map f p) 1) := by
  change (Submodule.Quotient.mk (T.restrict f (m, Finsupp.single p 1)) : T.Sections V) = _
  simp [SheafTorsor.restrict]

/-- The retraction at `p₀` sends `(m, r [p₀ · n])` to `m + r • n`. -/
example (U : Cᵒᵖ) (p₀ : T.P.obj.obj U) (m n : M.obj.obj U) (r : R) :
    T.retraction U p₀ (m, Finsupp.single (T.act U p₀ n) r) = m + r • n := by
  simp [SheafTorsor.retraction, SheafTorsor.diff, Finsupp.linearCombination_single,
    Equiv.ofBijective_symm_apply_apply]

end MathlibExtTest.CategoryTheory.Sites.SheafTorsorExtensionPresheaf
