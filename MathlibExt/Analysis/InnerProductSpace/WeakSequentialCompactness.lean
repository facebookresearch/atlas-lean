/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Convex
import MathlibExt.Analysis.FunctionalAnalysis.BanachSaks

/-!
# Bounded sequences in a Hilbert space have weakly convergent subsequences

A Hilbert space is uniformly convex, and viewed as a real Banach space every bounded sequence in
it has a subsequence converging under every real continuous linear functional (the extraction in
`BanachSaks`). Testing the real and imaginary parts of $\langle y,\cdot\rangle$ gives
$\langle y,x_{n_j}\rangle\to\langle y,z\rangle$ for every $y$; conjugating puts the moving vector in
the first slot, and Cauchy–Schwarz at $y=z$ gives $\|z\|\le1$.
-/

public section

open Filter Topology InnerProductSpace
open MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted

namespace WeakSequentialCompactness

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- **Bounded sequences in a Hilbert space have weakly convergent subsequences.** If $(x_n)$ is a
sequence in a Hilbert space $H$ with $\sup_n\|x_n\|\le1$, then there are a subsequence
$(x_{n_j})$ and $z\in H$ with $\|z\|\le1$ such that $\langle x_{n_j},y\rangle\to\langle z,y\rangle$
for every $y\in H$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 19.7, p. 215, with a hint on p. 452 (closed span, diagonal extraction on a countable
dense set, extension and Riesz representation of the limiting functional),
https://bass.math.uconn.edu/. The Lean proof, which instead reuses the weak extraction for
uniformly convex spaces through the underlying real space, is derived here. -/
theorem exists_subseq_tendsto_inner (x : ℕ → H) (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : H, ‖z‖ ≤ 1 ∧
      ∀ y, Tendsto (fun j ↦ inner 𝕜 (x (φ j)) y) atTop (𝓝 (inner 𝕜 z y)) := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  obtain ⟨φ, hφ, z, hz⟩ := exists_subseq_tendsto_real_dual_of_norm_le hx
  have hpair (y : H) : Tendsto (fun j ↦ inner 𝕜 y (x (φ j))) atTop (𝓝 (inner 𝕜 y z)) := by
    let F := (innerSL 𝕜 y).restrictScalars ℝ
    have hr := hz (RCLike.reCLM.comp F)
    have hi := hz (RCLike.imCLM.comp F)
    change Tendsto (fun j ↦ RCLike.re (F (x (φ j)))) atTop (𝓝 (RCLike.re (F z))) at hr
    change Tendsto (fun j ↦ RCLike.im (F (x (φ j)))) atTop (𝓝 (RCLike.im (F z))) at hi
    have coecont : Continuous (RCLike.ofReal : ℝ → 𝕜) := RCLike.continuous_ofReal
    change Tendsto (fun j ↦ F (x (φ j))) atTop (𝓝 (F z))
    simpa only [Function.comp_def, RCLike.re_add_im] using
      (coecont.continuousAt.tendsto.comp hr).add
        ((coecont.continuousAt.tendsto.comp hi).mul_const (RCLike.I : 𝕜))
  refine ⟨φ, hφ, z, ?_, fun y ↦ ?_⟩
  · have hbound := le_of_tendsto ((hpair z).norm) (Eventually.of_forall fun j ↦
        (norm_inner_le_norm z (x (φ j))).trans
          (by exact mul_le_of_le_one_right (norm_nonneg _) (hx (φ j)) :
            ‖z‖ * ‖x (φ j)‖ ≤ ‖z‖))
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at hbound
    nlinarith [norm_nonneg z]
  · have h := (hpair y).star
    change Tendsto (fun j ↦ (starRingEnd 𝕜) (inner 𝕜 y (x (φ j)))) atTop
      (𝓝 ((starRingEnd 𝕜) (inner 𝕜 y z))) at h
    simpa only [inner_conj_symm] using h

end WeakSequentialCompactness
