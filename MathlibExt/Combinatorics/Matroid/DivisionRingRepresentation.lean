/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Opposite
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Module.Shrink
import Mathlib.Data.Fintype.Shrink

/-! # Representations of matroids over division rings

We use left modules over `Dᵐᵒᵖ` to model right modules over a division ring `D`, as in
Kühne, Pendavingh and Yashfe, *Von Staudt constructions for skew-linear and multilinear
matroids*, Definition 2.1(i) of [arXiv:2012.07361v1](https://arxiv.org/abs/2012.07361v1).
-/

@[expose] public section

universe u v w

namespace Matroid

variable {α : Type v}

/-- A representation of a matroid `M` over a division ring `D` in a right `D`-module `V` is a
map from its ground set to `V`. A subset of the ground set is independent in `M` if and only if
the corresponding family is linearly independent over `Dᵐᵒᵖ`. The family is indexed by the subset,
so distinct elements with the same vector do not become a single index. -/
structure Representation (M : Matroid α) (D : Type u) [DivisionRing D] (V : Type w)
    [AddCommGroup V] [Module Dᵐᵒᵖ V] where
  /-- The vector assigned to each ground-set element. -/
  toFun : M.E → V
  /-- Independence agrees with linear independence of the indexed family. -/
  indep_iff {I : Set α} (hI : I ⊆ M.E) :
    M.Indep I ↔ LinearIndependent Dᵐᵒᵖ (fun i : I ↦ toFun ⟨i, hI i.2⟩)

/-- A finite matroid is representable over `D` if it has a representation in a right `D`-module.
It suffices to take the module in the universe of `D`, since the finitely many representing
vectors span a module that can be put in that universe (`Representation.isRepresentableOver`). -/
def IsRepresentableOver (M : Matroid α) [M.Finite] (D : Type u) [DivisionRing D] : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Dᵐᵒᵖ V),
    _root_.Nonempty (M.Representation D V)

/-- A finite matroid is skew-linear if it is representable over some division ring. The
universe of the division ring is independent of the universe of the matroid's labels. -/
def IsSkewLinear (M : Matroid α) [M.Finite] : Prop :=
  ∃ (D : Type u) (_ : DivisionRing D), M.IsRepresentableOver D

/-- A representation of a finite matroid in a right `D`-module of any universe witnesses
representability over `D`. The span of the representing vectors is a quotient of the free
module on the finite ground set, and hence is small in the universe of `D`. -/
theorem Representation.isRepresentableOver {M : Matroid α} [M.Finite]
    {D : Type u} [DivisionRing D] {V : Type w} [AddCommGroup V] [Module Dᵐᵒᵖ V]
    (r : M.Representation D V) : M.IsRepresentableOver D := by
  let : Finite M.E := M.ground_finite
  let : Small.{u} (M.E →₀ Dᵐᵒᵖ) := small_map Finsupp.equivFunOnFinite
  let f := Finsupp.linearCombination Dᵐᵒᵖ r.toFun
  let W := f.range
  let : Small.{u} W := small_of_surjective f.surjective_rangeRestrict
  let e := Shrink.linearEquiv Dᵐᵒᵖ W
  let g := W.subtype.comp e.toLinearMap
  have hg : Function.Injective g := W.subtype_injective.comp e.injective
  let realized (i : M.E) : Shrink.{u} W :=
    e.symm ⟨r.toFun i, Finsupp.single i 1, by simp [f]⟩
  refine ⟨Shrink.{u} W, inferInstance, inferInstance, ⟨⟨realized, ?_⟩⟩⟩
  intro I hI
  have hcomp : (g ∘ (fun i : I ↦ realized ⟨i, hI i.2⟩)) =
      (fun i : I ↦ r.toFun ⟨i, hI i.2⟩) := by
    funext i
    simp [g, realized]
  rw [r.indep_iff hI, ← hcomp]
  exact g.linearIndependent_iff_of_injOn hg.injOn

end Matroid
