/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Analysis.Normed.Lp.DualC0
public import Batteries.Util.ProofWanted

/-!
# Tail separation of null sequences in the supremum norm

The distance in `ℓ^∞(ℕ)` from a bounded complex sequence to the subspace `c₀(ℕ)` of null
sequences is the limit superior of the moduli of its terms; in particular `c₀(ℕ)` is closed.
The subspace is `MathlibExt.Analysis.Normed.Lp.DualC0.c0Submodule ℂ ℕ`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Normed.Lp.C0TailSeparationWanted

open scoped ENNReal
open Filter MathlibExt.Analysis.Normed.Lp.DualC0

/-- **Tail separation of null sequences in the supremum norm.** For every bounded complex
sequence $a \in \ell^\infty(\mathbb{N})$, its distance in the supremum norm
$\|a\|_\infty = \sup_j |a_j|$ to the subspace $c_0(\mathbb{N})$ of sequences tending to zero is
$$\operatorname{dist}(a, c_0(\mathbb{N})) = \inf_{b \in c_0(\mathbb{N})} \|a - b\|_\infty
  = \limsup_{j \to \infty} |a_j|.$$

Source: [G. Teschl, Mathematical Methods in Quantum Mechanics][teschl2014mathematical],
§0.2, (0.28) and the example after it, p. 16. The source states only that $c_0(\mathbb{N})$ is
closed in $\ell^\infty(\mathbb{N})$, by bounding $\|a - b\|_\infty$ below for every null
sequence $b$; it does not state the distance formula. -/
theorem_wanted infDist_c0Submodule_eq_limsup (a : lp (fun _ : ℕ => ℂ) ∞) :
    Metric.infDist a (c0Submodule ℂ ℕ : Set (lp (fun _ : ℕ => ℂ) ∞)) =
      limsup (fun j => ‖(a : ℕ → ℂ) j‖) atTop

/-- **The null sequences form a closed subspace of $\ell^\infty$.** The subspace
$c_0(\mathbb{N})$ of complex sequences tending to zero is a closed subset of
$\ell^\infty(\mathbb{N})$ with the supremum norm.

Source: [G. Teschl, Mathematical Methods in Quantum Mechanics][teschl2014mathematical],
§0.2, the example after (0.28), p. 16. -/
theorem_wanted isClosed_c0Submodule :
    IsClosed (c0Submodule ℂ ℕ : Set (lp (fun _ : ℕ => ℂ) ∞))

end MathlibExt.Analysis.Normed.Lp.C0TailSeparationWanted
