/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-! # The split kernel of a first cochain differential -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C]

/-- Let `A` be a nonnegative cochain complex, and suppose the identity is homotopic to
`p : A ⟶ A`. If `ι : K ⟶ A.X 0` is closed, `e : A.X 0 ⟶ K` retracts it, and `e ≫ ι`
is the degree-zero component of `p`, then `ι` is a kernel of `A.d 0 1`. The lift of a
closed arrow `g` is the literal `g ≫ e`. -/
def kernelIsLimitOfDegreeZeroHomotopy {A : CochainComplex C ℕ} {p : A ⟶ A}
    (h : Homotopy (𝟙 A) p) {K : C} (ι : K ⟶ A.X 0) (e : A.X 0 ⟶ K)
    (split : ι ≫ e = 𝟙 K) (projector : e ≫ ι = p.f 0) (closed : ι ≫ A.d 0 1 = 0) :
    IsLimit (KernelFork.ofι ι closed) := by
  have hprev : prevD 0 h.hom = 0 := by
    rw [prevD_nat]
    change h.hom 0 0 ≫ A.d 0 0 = 0
    rw [A.shape 0 0 (by decide), comp_zero]
  have heq := h.comm 0
  rw [id_f, dNext_eq h.hom (show (ComplexShape.up ℕ).Rel 0 1 by decide), hprev,
    add_zero] at heq
  refine KernelFork.IsLimit.ofι ι closed (fun g _ ↦ g ≫ e) ?_ ?_
  · intro W g hg
    rw [Category.assoc, projector]
    have hb := congrArg (g ≫ ·) heq
    simpa only [Preadditive.comp_add, ← Category.assoc, hg, zero_comp, zero_add,
      Category.comp_id] using hb.symm
  · intro W g _ m hm
    rw [← hm, Category.assoc, split, Category.comp_id]

end HomologicalComplex
