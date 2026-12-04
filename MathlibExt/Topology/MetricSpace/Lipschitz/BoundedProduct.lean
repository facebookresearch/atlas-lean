/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic

/-!
# Products and finite sums of Lipschitz functions

Mathlib's `LipschitzOnWith.mul` is about the multiplication of a normed group. For real functions,
a product of two functions that are Lipschitz and bounded on a set is Lipschitz on that set, and a
finite sum of functions that are Lipschitz on a set is Lipschitz on it.

## Main results

* `LipschitzOnWith.mul_of_abs_le`: if `f` and `g` are Lipschitz on `s` with constants `Kf`, `Kg`
  and bounded there by `Mf`, `Mg`, then `x ↦ f x * g x` is Lipschitz on `s` with constant
  `Mf * Kg + Mg * Kf`.
* `LipschitzOnWith.finset_sum`: a finite sum of functions that are Lipschitz on `s` is Lipschitz
  on `s`, with the sum of the constants as constant.
-/

@[expose] public section

open scoped NNReal

namespace LipschitzOnWith

/-- **A product of bounded Lipschitz real functions is Lipschitz.** Let `s` be a subset of a
pseudometric space and `f g` real functions that are Lipschitz on `s` with constants `Kf` and `Kg`,
with `|f x| ≤ Mf` and `|g x| ≤ Mg` for `x ∈ s`. Then `x ↦ f x * g x` is Lipschitz on `s` with
constant `Mf * Kg + Mg * Kf`.

Source: derived here (standard). -/
theorem mul_of_abs_le {α : Type*} [PseudoMetricSpace α] {f g : α → ℝ} {s : Set α}
    {Kf Kg Mf Mg : ℝ≥0} (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hfM : ∀ x ∈ s, |f x| ≤ Mf) (hgM : ∀ x ∈ s, |g x| ≤ Mg) :
    LipschitzOnWith (Mf * Kg + Mg * Kf) (fun x => f x * g x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have h1 := hf.dist_le_mul x hx y hy
  have h2 := hg.dist_le_mul x hx y hy
  rw [Real.dist_eq] at h1 h2 ⊢
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  calc |f x * g x - f y * g y| = |f x * (g x - g y) + g y * (f x - f y)| := by rw [e]
    _ ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ Mf * (Kg * dist x y) + Mg * (Kf * dist x y) := by
        gcongr
        · exact hfM x hx
        · exact hgM y hy
    _ = ↑(Mf * Kg + Mg * Kf) * dist x y := by push_cast; ring

/-- **A finite sum of Lipschitz functions is Lipschitz.** Let `s` be a subset of a pseudo-emetric
space, `t` a finite set of indices, and `f i` functions into a seminormed additive group that are
Lipschitz on `s` with constants `K i` for `i ∈ t`. Then `x ↦ ∑ i ∈ t, f i x` is Lipschitz on `s`
with constant `∑ i ∈ t, K i`.

Source: derived here (standard). -/
theorem finset_sum {α ι E : Type*} [PseudoEMetricSpace α] [SeminormedAddCommGroup E]
    (t : Finset ι) {f : ι → α → E} {K : ι → ℝ≥0} {s : Set α}
    (h : ∀ i ∈ t, LipschitzOnWith (K i) (f i) s) :
    LipschitzOnWith (∑ i ∈ t, K i) (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (α := α) (0 : E)).lipschitzOnWith (s := s)
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end LipschitzOnWith
