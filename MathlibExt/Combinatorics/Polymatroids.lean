/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

/-! # Polymatroids and submodular base polyhedra -/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Combinatorics.Polymatroids

/-- The submodular polyhedron `P(f)` is the set of vectors `x` for which the sum of
coordinates on every finite subset `S` is at most `f S`. The same inequalities define a
set for any real set function `f`, without requiring submodularity or normalization.

Source: A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B
(2003), §44.1. -/
def submodularPolyhedron {E : Type*} (f : Finset E → ℝ) : Set (E → ℝ) :=
  {x | ∀ S : Finset E, ∑ e ∈ S, x e ≤ f S}

/-- The base polyhedron `B(f)` consists of the points of `P(f)` where the inequality for
the whole finite ground set is tight. The definition does not assert that the set is nonempty.

Source: S. Fujishige, *Submodular Functions and Optimization*, 2nd ed. (2005), §§2.2–2.3. -/
def basePolyhedron {E : Type*} [Fintype E] (f : Finset E → ℝ) : Set (E → ℝ) :=
  {x | x ∈ submodularPolyhedron f ∧ ∑ e, x e = f Finset.univ}

/-- The polymatroid region `P₊(f)` is the nonnegative part of `P(f)`. For a normalized
nondecreasing submodular function `f` on a finite ground set, this is its polymatroid.
The defining inequalities are also meaningful for arbitrary real set functions.

Source: A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B
(2003), §44.1. -/
def polymatroid {E : Type*} (f : Finset E → ℝ) : Set (E → ℝ) :=
  {x | x ∈ submodularPolyhedron f ∧ ∀ e, 0 ≤ x e}

/-- On a finite ground set `E`, a coordinate `x e` of a point in the base polyhedron lies
in the closed interval from `f(E) - f(E \ {e})` to `f({e})`. No submodularity, normalization,
or monotonicity of `f` is assumed.

Source: derived here. -/
theorem basePolyhedron_coordinate_bounds {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} {x : E → ℝ} (hx : x ∈ basePolyhedron f) (e : E) :
    f Finset.univ - f (Finset.univ.erase e) ≤ x e ∧ x e ≤ f {e} := by
  obtain ⟨hP, htotal⟩ := hx
  have hrest := hP (Finset.univ.erase e)
  have hsum : (∑ i ∈ Finset.univ.erase e, x i) + x e = f Finset.univ :=
    (Finset.sum_erase_add _ x (Finset.mem_univ e)).trans htotal
  refine ⟨?_, by simpa only [Finset.sum_singleton] using hP {e}⟩
  calc
    f Finset.univ - f (Finset.univ.erase e) ≤ f Finset.univ - ∑ i ∈ Finset.univ.erase e, x i :=
      sub_le_sub_left hrest _
    _ = x e := by rw [← hsum, add_sub_cancel_left]

end MathlibExt.Combinatorics.Polymatroids
