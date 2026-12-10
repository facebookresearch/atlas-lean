/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.ErdosProblem154

/-!
# Residue-proportion corollaries of Erdős Problem 154

For Sidon sequences contained in `{0, …, N k}`, with `N k` tending to infinity and
cardinality divided by `Real.sqrt (N k)` tending to one, the tests pair the sumset limits
with residue proportions normalized by the cardinalities of the sets. Both parity classes
are exercised at modulus two, and residue one is exercised at modulus three.

Source: M. N. Kolountzakis,
On the uniform distribution in residue classes of dense sets of integers with distinct sums,
arXiv:math/9808061 (J. Number Theory 76 (1999)), https://arxiv.org/abs/math/9808061; Erdos
Problems #154, https://www.erdosproblems.com/154; formal-conjectures ErdosProblems/154.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/154.lean.
-/

open Filter
open scoped Pointwise
open MathlibExt.NumberTheory.ErdosProblem154Wanted

namespace MathlibExtTest.NumberTheory.ErdosProblem154

private theorem residue_proportions (m : ℕ) (hm : 2 ≤ m) (N : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (hN : Tendsto (fun k => (N k : ℝ)) atTop atTop)
    (hAN : ∀ k, ∀ a ∈ A k, a ≤ N k)
    (hA : ∀ k, (A k : Set ℕ).IsSidon)
    (hdense : Tendsto (fun k => ((A k).card : ℝ) / Real.sqrt (N k)) atTop (nhds 1))
    (i : ℕ) (hi : i < m) :
    Tendsto (fun k =>
      ((((A k + A k).filter (fun s => s % m = i)).card : ℝ) / ((A k + A k).card : ℝ),
        (((A k).filter (fun a => a % m = i)).card : ℝ) / ((A k).card : ℝ)))
      atTop (nhds ((1 / m : ℝ), (1 / m : ℝ))) := by
  have hsum := conjecture_holds.1 m hm N A hN hAN hA hdense i hi
  have hset := conjecture_holds.2 m hm N A hN hAN hA hdense i hi
  have hrelative : Tendsto
      (fun k => (((A k).filter (fun a => a % m = i)).card : ℝ) / ((A k).card : ℝ))
      atTop (nhds (1 / m : ℝ)) := by
    have h := hset.div hdense (by norm_num : (1 : ℝ) ≠ 0)
    simp only [div_one] at h
    apply h.congr'
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    exact div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hk).ne' _ _
  exact hsum.prodMk_nhds hrelative

example (N : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (hN : Tendsto (fun k => (N k : ℝ)) atTop atTop)
    (hAN : ∀ k, ∀ a ∈ A k, a ≤ N k)
    (hA : ∀ k, (A k : Set ℕ).IsSidon)
    (hdense : Tendsto (fun k => ((A k).card : ℝ) / Real.sqrt (N k)) atTop (nhds 1)) :
    Tendsto (fun k =>
      ((((A k + A k).filter (fun s => s % 2 = 0)).card : ℝ) / ((A k + A k).card : ℝ),
        (((A k).filter (fun a => a % 2 = 0)).card : ℝ) / ((A k).card : ℝ)))
      atTop (nhds ((1 / 2 : ℝ), (1 / 2 : ℝ))) := by
  exact residue_proportions 2 (by decide) N A hN hAN hA hdense 0 (by decide)

example (N : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (hN : Tendsto (fun k => (N k : ℝ)) atTop atTop)
    (hAN : ∀ k, ∀ a ∈ A k, a ≤ N k)
    (hA : ∀ k, (A k : Set ℕ).IsSidon)
    (hdense : Tendsto (fun k => ((A k).card : ℝ) / Real.sqrt (N k)) atTop (nhds 1)) :
    Tendsto (fun k =>
      ((((A k + A k).filter (fun s => s % 2 = 1)).card : ℝ) / ((A k + A k).card : ℝ),
        (((A k).filter (fun a => a % 2 = 1)).card : ℝ) / ((A k).card : ℝ)))
      atTop (nhds ((1 / 2 : ℝ), (1 / 2 : ℝ))) := by
  exact residue_proportions 2 (by decide) N A hN hAN hA hdense 1 (by decide)

example (N : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (hN : Tendsto (fun k => (N k : ℝ)) atTop atTop)
    (hAN : ∀ k, ∀ a ∈ A k, a ≤ N k)
    (hA : ∀ k, (A k : Set ℕ).IsSidon)
    (hdense : Tendsto (fun k => ((A k).card : ℝ) / Real.sqrt (N k)) atTop (nhds 1)) :
    Tendsto (fun k =>
      ((((A k + A k).filter (fun s => s % 3 = 1)).card : ℝ) / ((A k + A k).card : ℝ),
        (((A k).filter (fun a => a % 3 = 1)).card : ℝ) / ((A k).card : ℝ)))
      atTop (nhds ((1 / 3 : ℝ), (1 / 3 : ℝ))) := by
  exact residue_proportions 3 (by decide) N A hN hAN hA hdense 1 (by decide)

end MathlibExtTest.NumberTheory.ErdosProblem154
