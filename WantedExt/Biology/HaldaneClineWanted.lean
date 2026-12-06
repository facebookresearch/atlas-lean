/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Haldane's cline in a symmetric step environment

The migration parameter `m` is the displacement variance. Selection is `s` on the
positive half-line and `-s` on the negative half-line.
-/

@[expose] public section

namespace WantedExt.Biology.HaldaneClineWanted

open Filter
open scoped Topology

/-- An allele-frequency cline on the real line with symmetric step selection.
The second derivative and equilibrium equation are required only away from zero;
the frequency and its first derivative are continuous at zero. -/
structure IsSymmetricStepCline (s m : ℝ) (p : ℝ → ℝ) : Prop where
  frequency_mem : ∀ x, p x ∈ Set.Ioo 0 1
  differentiable : ∀ x, DifferentiableAt ℝ p x
  twice_differentiable : ∀ x, x ≠ 0 → DifferentiableAt ℝ (deriv p) x
  equation_pos : ∀ x, 0 < x →
    m / 2 * deriv (deriv p) x + s * p x * (1 - p x) = 0
  equation_neg : ∀ x, x < 0 →
    m / 2 * deriv (deriv p) x - s * p x * (1 - p x) = 0
  continuousAt_zero : ContinuousAt p 0
  continuousAt_deriv_zero : ContinuousAt (deriv p) 0
  tendsto_neg : Tendsto p atBot (𝓝 0)
  tendsto_deriv_neg : Tendsto (deriv p) atBot (𝓝 0)
  tendsto_pos : Tendsto p atTop (𝓝 1)
  tendsto_deriv_pos : Tendsto (deriv p) atTop (𝓝 0)

/-- **Haldane's symmetric step cline.** For selection strength `s > 0` and migration
displacement variance `m > 0`, the profile with center value `1/2`, the stated
hyperbolic-tangent formula on the positive half-line, and reflection
`p(x) = 1 - p(-x)` on the negative half-line is a cline. Its derivative at the
center is `sqrt (s / (3 * m))`.

Sources: J. B. S. Haldane, "The theory of a cline", J. Genetics 48 (1948),
277–284, pp. 278, 280–283, (4)–(6), https://doi.org/10.1007/BF02986626;
J. Felsenstein, Theoretical Evolutionary Genetics, December 2019 version,
Section IV.11, pp. 204–207, (IV-56)–(IV-71),
https://felsenst.github.io/pgbook/pgbook.pdf;
R. Bürger, "Two-locus clines on the real line with a step environment",
Theor. Popul. Biol. 117 (2017), 1–22, https://doi.org/10.1016/j.tpb.2017.08.002,
arXiv:1708.03499v1, Sections 2–3, (2.7), (2.10), (3.1)–(3.2), Theorem 3.2,
(3.25)–(3.26), and (3.29)–(3.30). -/
theorem_wanted haldane_cline (s m : ℝ) (hs : 0 < s) (hm : 0 < m) :
    ∃ p : ℝ → ℝ,
      p 0 = 1 / 2 ∧
      (∀ x, 0 < x →
        p x = -(1 / 2) + 3 / 2 *
          Real.tanh (Real.sqrt (s / (2 * m)) * x +
            Real.artanh (Real.sqrt (2 / 3))) ^ 2) ∧
      (∀ x, x < 0 → p x = 1 - p (-x)) ∧
      IsSymmetricStepCline s m p ∧
      HasDerivAt p (Real.sqrt (s / (3 * m))) 0

end WantedExt.Biology.HaldaneClineWanted
