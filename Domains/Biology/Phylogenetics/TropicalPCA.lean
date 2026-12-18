/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The tropical metric and tropical projection on tree space

Yoshida (2025) performs principal component analysis on the space of ultrametric trees using the
max-plus (tropical) algebra. Trees on `m` leaves are distance vectors in `ℝ^e / ℝ·1`, the tropical
metric is `d_tr(x, y) = max_i (x_i − y_i) − min_i (x_i − y_i)`, and the projection onto a tropical
polytope `tconv(D¹, …, Dˢ)` is the max-plus combination `π(x)_i = max_l (λ_l + D^l_i)` with
`λ_l = min_i (x_i − D^l_i)`. A projected subgradient method minimizes the sum of tropical distances
from the gene trees to their projections.

This module formalizes the metric and the finite-generator projection formula over a finite
coordinate type:

* `tropicalDist x y = max_i (x_i − y_i) − min_i (x_i − y_i)`, the tropical **pseudometric** on
  coordinate vectors, with its nonnegativity, vanishing on the diagonal, symmetry, invariance under
  adding a constant vector, and the triangle inequality. Distinct vectors differing by a constant
  have distance zero, so this is a pseudometric on `ℝ^ι`; the invariance lemma is what lets it
  descend to the quotient `ℝ^ι / ℝ·1`, but the quotient metric itself is not defined here.
* `tropicalProjection s x`, the max-plus projection of `x` onto the tropical span of the finitely
  many generators `s`, with `tropicalProjection_le` (it never exceeds `x` coordinatewise) and
  `tropicalProjection_mem_span` (it lies in the tropical span of the generators).

The ultrametric structure of tree space, the nearest-point property of the projection onto an
ultrametric tropical linear space and its non-expansiveness, the tropical PCA objective, and the
subgradient theorem driving the descent method need a development of tropical convex geometry that
this module does not contain; they are left as follow-up work and are not stated here. A
finite-span nearest-point statement for the projection defined here is expressible without a new
polytope type, but it is not part of this partial contribution and is not credited to the source's
theorems.

## References

* R. Yoshida, "Projected Gradient Descent Method for Tropical Principal Component Analysis over
  Tree Space", Mathematics 13(11) (2025) 1776. The locators below are those of the preprint
  arXiv:2504.11201v1: the tropical metric is §2, Definition 3, Eq. (1) and Remark 2; the tropical
  span is §2, Definition 4; the finite-generator projection formula is §4, Eq. (8). The numbering
  of the journal version was not verified.
-/

open Finset

namespace Domains.Biology.Phylogenetics.TropicalPCA

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem sup'_neg_eq (g : ι → ℝ) :
    (univ.sup' univ_nonempty fun i => -g i) = -(univ.inf' univ_nonempty fun i => g i) := by
  apply le_antisymm
  · refine sup'_le _ _ fun i _ => ?_
    have : (univ.inf' univ_nonempty fun i => g i) ≤ g i := inf'_le _ (mem_univ i)
    linarith
  · obtain ⟨i0, _, hi0⟩ := exists_mem_eq_inf' univ_nonempty g
    rw [hi0]
    exact le_sup' (fun i => -g i) (mem_univ i0)

private theorem inf'_neg_eq (g : ι → ℝ) :
    (univ.inf' univ_nonempty fun i => -g i) = -(univ.sup' univ_nonempty fun i => g i) := by
  apply le_antisymm
  · obtain ⟨i0, _, hi0⟩ := exists_mem_eq_sup' univ_nonempty g
    rw [hi0]
    exact inf'_le (fun i => -g i) (mem_univ i0)
  · refine le_inf' _ _ fun i _ => ?_
    have : g i ≤ univ.sup' univ_nonempty fun i => g i := le_sup' _ (mem_univ i)
    linarith

private theorem sup'_add_const (g : ι → ℝ) (c : ℝ) :
    (univ.sup' univ_nonempty fun i => g i + c) = (univ.sup' univ_nonempty fun i => g i) + c := by
  apply le_antisymm
  · refine sup'_le _ _ fun i _ => ?_
    have : g i ≤ univ.sup' univ_nonempty fun i => g i := le_sup' _ (mem_univ i)
    linarith
  · obtain ⟨i0, _, hi0⟩ := exists_mem_eq_sup' univ_nonempty g
    rw [hi0]
    have : g i0 + c ≤ univ.sup' univ_nonempty fun i => g i + c := le_sup' (fun i => g i + c)
      (mem_univ i0)
    linarith

private theorem inf'_add_const (g : ι → ℝ) (c : ℝ) :
    (univ.inf' univ_nonempty fun i => g i + c) = (univ.inf' univ_nonempty fun i => g i) + c := by
  apply le_antisymm
  · obtain ⟨i0, _, hi0⟩ := exists_mem_eq_inf' univ_nonempty g
    rw [hi0]
    have : (univ.inf' univ_nonempty fun i => g i + c) ≤ g i0 + c := inf'_le (fun i => g i + c)
      (mem_univ i0)
    linarith
  · refine le_inf' _ _ fun i _ => ?_
    have : (univ.inf' univ_nonempty fun i => g i) ≤ g i := inf'_le _ (mem_univ i)
    linarith

/-- The tropical pseudometric `d_tr(x, y) = max_i (x_i − y_i) − min_i (x_i − y_i)` on coordinate
vectors `ℝ^ι`. Distinct vectors differing by a constant have distance zero, so it is a pseudometric
on `ℝ^ι`; it descends to a metric on the quotient by `ℝ·1`, which is not defined here.

Source: R. Yoshida, "Projected Gradient Descent Method for Tropical Principal Component Analysis
over Tree Space", Mathematics 13(11) (2025) 1776, arXiv:2504.11201v1 §2, Definition 3, Eq. (1) and
Remark 2 (the tropical metric). -/
noncomputable def tropicalDist (x y : ι → ℝ) : ℝ :=
  (univ.sup' univ_nonempty fun i => x i - y i) - univ.inf' univ_nonempty fun i => x i - y i

/-- The tropical pseudometric is nonnegative: the maximum coordinate difference is at least the
minimum. Derived here.

Source: R. Yoshida, Mathematics 13(11) (2025) 1776, arXiv:2504.11201v1 §2, Definition 3. -/
theorem tropicalDist_nonneg (x y : ι → ℝ) : 0 ≤ tropicalDist x y := by
  rw [tropicalDist, sub_nonneg]
  obtain ⟨i0, _, hi0⟩ := exists_mem_eq_sup' univ_nonempty fun i => x i - y i
  rw [hi0]
  exact inf'_le (fun i => x i - y i) (mem_univ i0)

/-- The tropical metric vanishes on the diagonal. -/
@[simp] theorem tropicalDist_self (x : ι → ℝ) : tropicalDist x x = 0 := by
  simp [tropicalDist, sub_self, sup'_const, inf'_const]

/-- The tropical metric is symmetric. -/
theorem tropicalDist_comm (x y : ι → ℝ) : tropicalDist x y = tropicalDist y x := by
  have e : (fun i => x i - y i) = fun i => -((fun i => y i - x i) i) := by funext i; ring
  rw [tropicalDist, tropicalDist, e, sup'_neg_eq, inf'_neg_eq]
  ring

/-- Adding a constant vector to the first argument leaves the tropical pseudometric unchanged, so
it descends to the quotient `ℝ^ι / ℝ·1`. Derived here.

Source: R. Yoshida, Mathematics 13(11) (2025) 1776, arXiv:2504.11201v1 §2, Definition 3 and
Remark 2 (the metric on the quotient by `ℝ·1`). -/
theorem tropicalDist_add_const (x y : ι → ℝ) (c : ℝ) :
    tropicalDist (fun i => x i + c) y = tropicalDist x y := by
  have e : (fun i => (x i + c) - y i) = fun i => (x i - y i) + c := by funext i; ring
  rw [tropicalDist, tropicalDist, e, sup'_add_const, inf'_add_const]
  ring

/-- **The triangle inequality for the tropical metric.** -/
theorem tropicalDist_triangle (x y z : ι → ℝ) :
    tropicalDist x z ≤ tropicalDist x y + tropicalDist y z := by
  have hsup : (univ.sup' univ_nonempty fun i => x i - z i)
      ≤ (univ.sup' univ_nonempty fun i => x i - y i)
        + univ.sup' univ_nonempty fun i => y i - z i := by
    refine sup'_le _ _ fun i _ => ?_
    have h1 : x i - y i ≤ univ.sup' univ_nonempty fun i => x i - y i :=
      le_sup' (fun i => x i - y i) (mem_univ i)
    have h2 : y i - z i ≤ univ.sup' univ_nonempty fun i => y i - z i :=
      le_sup' (fun i => y i - z i) (mem_univ i)
    have : x i - z i = (x i - y i) + (y i - z i) := by ring
    rw [this]; exact add_le_add h1 h2
  have hinf : (univ.inf' univ_nonempty fun i => x i - y i)
        + (univ.inf' univ_nonempty fun i => y i - z i)
      ≤ univ.inf' univ_nonempty fun i => x i - z i := by
    rw [le_inf'_iff]
    intro i _
    have h1 : (univ.inf' univ_nonempty fun i => x i - y i) ≤ x i - y i :=
      inf'_le (fun i => x i - y i) (mem_univ i)
    have h2 : (univ.inf' univ_nonempty fun i => y i - z i) ≤ y i - z i :=
      inf'_le (fun i => y i - z i) (mem_univ i)
    have : x i - z i = (x i - y i) + (y i - z i) := by ring
    rw [this]; exact add_le_add h1 h2
  rw [tropicalDist, tropicalDist, tropicalDist]
  linarith

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- The tropical (max-plus) projection `π(x)_i = max_l (λ_l + s_l i)` with
`λ_l = min_i (x_i − s_l i)` of `x` onto the tropical span of the finitely many generators
`s : κ → ι → ℝ`.

Source: R. Yoshida, Mathematics 13(11) (2025) 1776, arXiv:2504.11201v1 §4, Eq. (8) (the
finite-generator projection formula). -/
noncomputable def tropicalProjection (s : κ → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  univ.sup' univ_nonempty fun l => (univ.inf' univ_nonempty fun j => x j - s l j) + s l i

/-- **The tropical projection never exceeds its argument.** `π(x)_i ≤ x_i` at every coordinate.

Derived here from the projection formula: each `λ_l = min_j (x_j − s_l j) ≤ x_i − s_l i`.

Source: R. Yoshida, Mathematics 13(11) (2025) 1776, arXiv:2504.11201v1 §4, Eq. (8) (the
projection formula). -/
theorem tropicalProjection_le (s : κ → ι → ℝ) (x : ι → ℝ) (i : ι) :
    tropicalProjection s x i ≤ x i := by
  refine sup'_le _ _ fun l _ => ?_
  have h : (univ.inf' univ_nonempty fun j => x j - s l j) ≤ x i - s l i := inf'_le _ (mem_univ i)
  linarith

/-- `y` lies in the tropical span of the generators `s` when `y_i = max_l (λ_l + s_l i)` for some
max-plus coefficients `λ`.

Source: R. Yoshida, Mathematics 13(11) (2025) 1776, arXiv:2504.11201v1 §2, Definition 4 (the
tropical span). -/
def InTropicalSpan (s : κ → ι → ℝ) (y : ι → ℝ) : Prop :=
  ∃ lam : κ → ℝ, ∀ i, y i = univ.sup' univ_nonempty fun l => lam l + s l i

/-- **The tropical projection lies in the tropical span of the generators**, with the max-plus
coefficients `λ_l = min_i (x_i − s_l i)`. This is the definitional witness read off the
projection formula, not a separate result of the source.

Source: R. Yoshida, Mathematics 13(11) (2025) 1776, arXiv:2504.11201v1 §4, Eq. (8). -/
theorem tropicalProjection_mem_span (s : κ → ι → ℝ) (x : ι → ℝ) :
    InTropicalSpan s (tropicalProjection s x) :=
  ⟨fun l => univ.inf' univ_nonempty fun j => x j - s l j, fun _ => rfl⟩

end Domains.Biology.Phylogenetics.TropicalPCA
