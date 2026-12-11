/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.Convex.StdSimplexWeights

public section

namespace MathlibExt.GameTheory.EquilibriumFibres

open Convexity Finset LemkeHowsonWanted

variable {M N : Type*} [Fintype M] [Fintype N]

private theorem left (C : M → N → ℝ) (x z w : StdSimplex ℝ M) (y : StdSimplex ℝ N)
    (p : ℝ) (hw : ∀ i, w.weights i = (1 - p) * x.weights i + p * z.weights i) :
    bilinPayoff C w y = (1 - p) * bilinPayoff C x y + p * bilinPayoff C z y := by
  simp only [bilinPayoff_eq_left, hw, add_mul, mul_assoc, sum_add_distrib, mul_sum]

private theorem right (C : M → N → ℝ) (x : StdSimplex ℝ M) (y z w : StdSimplex ℝ N)
    (p : ℝ) (hw : ∀ j, w.weights j = (1 - p) * y.weights j + p * z.weights j) :
    bilinPayoff C x w = (1 - p) * bilinPayoff C x y + p * bilinPayoff C x z := by
  simp only [bilinPayoff_eq_right, hw, add_mul, mul_assoc, sum_add_distrib, mul_sum]

private theorem mix_le {a b c d p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hac : a ≤ c)
    (hbd : b ≤ d) : (1 - p) * a + p * b ≤ (1 - p) * c + p * d :=
  add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left hbd hp.1)

/-- **Equilibria with a common column strategy form a convex set in the row simplex.** If
$(x,y)$ and $(z,y)$ are equilibria of the same finite bimatrix game, then for every $p$ in
$[0,1]$ there is an equilibrium with column strategy $y$ and row weights $(1-p)x+pz$.
This includes the endpoints and does not require nondegeneracy.

Source: Bernhard von Stengel, *Game Theory Basics*, lecture notes of 8 September 2016.
For mixed payoffs and mutual best responses, see Y. Shoham and K. Leyton-Brown, *Multiagent
Systems*, electronic revision 1.1, Definitions 3.2.7 and 3.3.3–3.3.4 (pp. 60, 62).
The fixed-column equilibrium segment is proved here. -/
theorem row_fibre_segment (A B : M → N → ℝ) {x z : StdSimplex ℝ M} {y : StdSimplex ℝ N}
    (hx : IsBimatrixNash A B x y) (hz : IsBimatrixNash A B z y) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    ∃ w : StdSimplex ℝ M, (∀ i, w.weights i = (1 - p) * x.weights i + p * z.weights i) ∧
      IsBimatrixNash A B w y := by
  let f i := (1 - p) * x.weights i + p * z.weights i
  have hf : ∀ i, 0 ≤ f i := fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (x.nonneg i))
    (mul_nonneg hp.1 (z.nonneg i))
  have ht : ∑ i, f i = 1 := by simp [f, sum_add_distrib, ← mul_sum, StdSimplex.total_of_fintype]
  let w := StdSimplex.ofWeights f hf ht
  have hw i : w.weights i = f i := StdSimplex.ofWeights_weights _ _ _ i
  refine ⟨w, hw, fun x' => ?_, fun y' => ?_⟩
  · rw [left A x z w y p hw]
    have he := mix_le hp (hx.1 x') (hz.1 x'); linarith
  · rw [left B x z w y' p hw, left B x z w y p hw]; exact mix_le hp (hx.2 y') (hz.2 y')

/-- **Equilibria with a common row strategy form a convex set in the column simplex.** If
$(x,y)$ and $(x,z)$ are equilibria, every column mixture $(1-p)y+pz$ for $0\le p\le1$ is an
equilibrium against the same $x$.

Source: Bernhard von Stengel, *Game Theory Basics*, lecture notes of 8 September 2016.
For mixed payoffs and mutual best responses, see Y. Shoham and K. Leyton-Brown, *Multiagent
Systems*, electronic revision 1.1, Definitions 3.2.7 and 3.3.3–3.3.4 (pp. 60, 62).
The fixed-row equilibrium segment is proved here. -/
theorem column_fibre_segment (A B : M → N → ℝ) {x : StdSimplex ℝ M} {y z : StdSimplex ℝ N}
    (hy : IsBimatrixNash A B x y) (hz : IsBimatrixNash A B x z) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    ∃ w : StdSimplex ℝ N, (∀ j, w.weights j = (1 - p) * y.weights j + p * z.weights j) ∧
      IsBimatrixNash A B x w := by
  let f j := (1 - p) * y.weights j + p * z.weights j
  have hf : ∀ j, 0 ≤ f j := fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (y.nonneg j))
    (mul_nonneg hp.1 (z.nonneg j))
  have ht : ∑ j, f j = 1 := by simp [f, sum_add_distrib, ← mul_sum, StdSimplex.total_of_fintype]
  let w := StdSimplex.ofWeights f hf ht
  have hw j : w.weights j = f j := StdSimplex.ofWeights_weights _ _ _ j
  refine ⟨w, hw, fun x' => ?_, fun y' => ?_⟩
  · rw [right A x' y z w p hw, right A x y z w p hw]; exact mix_le hp (hy.1 x') (hz.1 x')
  · rw [right B x y z w p hw]; have he := mix_le hp (hy.2 y') (hz.2 y'); linarith

end MathlibExt.GameTheory.EquilibriumFibres
