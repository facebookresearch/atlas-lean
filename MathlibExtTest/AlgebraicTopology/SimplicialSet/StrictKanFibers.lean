/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.Fiber
import MathlibExt.CategoryTheory.Subfunctor.PreimagePullback

/-!
# Strict Kan fibers: public contract checks

An arbitrary horn in the strict fiber of a Kan fibration has a filler whose
image under the original map is the prescribed constant vertex. The second
contract retains the original strict-fiber inclusion under basepoint transport.
-/

@[expose] public section

universe u

open CategoryTheory Limits HomotopicalAlgebra Simplicial SSet Opposite
open SSet.modelCategoryQuillen

namespace MathlibExtTest.StrictKanFibers

variable {X Y : SSet.{u}} (f : X ⟶ Y) (y : Y _⦋0⦌)

/-- A horn filler in the actual strict fiber satisfies both its boundary equation
and the original constant-label equation in the ambient simplicial set. -/
theorem exists_horn_filler [Fibration f] (n : ℕ) (i : Fin (n + 2))
    (a : (Λ[n + 1, i] : SSet.{u}) ⟶ (Subcomplex.fiber f y : SSet.{u})) :
    ∃ b : Δ[n + 1] ⟶ (Subcomplex.fiber f y : SSet.{u}),
      Λ[n + 1, i].ι ≫ b = a ∧
        (b ≫ (Subcomplex.fiber f y).ι) ≫ f = SSet.const y := by
  let sq : CommSq a Λ[n + 1, i].ι
      (terminal.from (Subcomplex.fiber f y : SSet.{u}))
      (terminal.from (Δ[n + 1] : SSet.{u})) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  refine ⟨sq.lift, sq.fac_left, ?_⟩
  simp only [Category.assoc, Subcomplex.fiber_ι_comp, SSet.comp_const]

/-- The defining pullback of the actual strict fiber retains the supplied map
and vertex without a fibrancy assumption on the target. -/
example : IsPullback (Subcomplex.fiber f y).ι
    (IsTerminal.from stdSimplex.isTerminalObj₀ (Subcomplex.fiber f y : SSet.{u}))
    f (SSet.const (X := Δ[0]) y) :=
  Subcomplex.fiber_isPullback f y

/-- The generic Subfunctor theorem applies to the literal simplicial preimage square. -/
example (B : Y.Subcomplex) : IsPullback (B.preimage f).ι (B.fromPreimage f) f B.ι :=
  Subfunctor.preimage_isPullback B f

/-- Constant targets have literal equality fibers in every simplicial degree. -/
example {A : Type u} (g : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj A) (a : A)
    {n : SimplexCategoryᵒᵖ} {x : X.obj n} :
    x ∈ (Subcomplex.fiber g a).obj n ↔ g.app n x = a :=
  Subcomplex.mem_fiber_const_obj_iff g a

/-- Fiber transport preserves the given basepoint, including its ambient value. -/
example {X' Y' : SSet.{u}} {f' : X' ⟶ Y'}
    (g : X ⟶ X') (h : Y ⟶ Y') (hc : g ≫ f' = f ≫ h)
    {y' : Y' _⦋0⦌} (hy : h.app _ y = y') (x : X _⦋0⦌) (hx : f.app _ x = y) :
    ((Subcomplex.mapFiber g h hc hy).app _
      (Subcomplex.fiber.basePoint (f := f) x hx)).val = g.app _ x := by
  rw [Subcomplex.mapFiber_app_basePoint]
  rfl

end MathlibExtTest.StrictKanFibers
