/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Breakdown of the classical balanced state

Population-averaged rates `r ∈ ℝⁿ` of a recurrent network obey
`τ ṙ = -r + f(JKbar [W r + X])`, where `W` is the effective connectivity,
`X` the external input and `JKbar` the coupling strength. In the classical
balanced state the total input `I = JKbar [W r + X]` stays `O(1)` while
`JKbar → ∞`, so in the limit `r = -W⁻¹ X`, a linear function of the stimulus
that balanced network theory requires to be nonnegative.

Baker, Zhu and Rosenbaum show this breaks down: for a nonsingular Dale's-law
matrix with a positive entry, there are infinitely many purely excitatory
stimuli `X` (all entries positive) for which `-W⁻¹ X` has a negative entry.

Sources: C. Baker, V. Zhu, R. Rosenbaum, "Nonlinear stimulus representations
in neural circuits with approximate excitatory-inhibitory balance", PLoS
Computational Biology 16 (2020) e1008192, Results (rate model, Eq. 1; total
input, Eq. 2; balanced rates, Eq. 3) and Methods (Theorem 1 with proof),
https://doi.org/10.1371/journal.pcbi.1008192 (PMC7526938).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Card

@[expose] public section

namespace WantedExt.Biology.Neuroscience.BalancedStateBreakdownWanted

open Matrix

/-- **Dale's law**: each column of a real square matrix `W` is entrywise nonnegative
(excitatory) or entrywise nonpositive (inhibitory). -/
def DalesLaw {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ b, (∀ a, 0 ≤ W a b) ∨ (∀ a, W a b ≤ 0)

/-- **Breakdown of the classical balanced state** (Baker, Zhu and Rosenbaum 2020,
Methods, Theorem 1 and the remark after its proof). Let `W` be a real nonsingular
`n × n` matrix satisfying Dale's law, with every column nonzero and at least one
positive entry. Then the
set of purely excitatory stimuli `X` (all entries strictly positive) for which
the balanced rate vector `r = -W⁻¹ X` has a negative entry is infinite (hence
nonempty).

The positive-entry hypothesis forces `n ≥ 1` and guarantees an excitatory
column; nonsingularity gives every row a nonzero entry, which is what makes
each constructed `X` strictly positive.

Sources: C. Baker, V. Zhu, R. Rosenbaum, "Nonlinear stimulus representations
in neural circuits with approximate excitatory-inhibitory balance", PLoS
Computational Biology 16 (2020) e1008192, Methods (Theorem 1 and the remark after its
proof), https://doi.org/10.1371/journal.pcbi.1008192. -/
public theorem_wanted infinite_pos_stimulus_neg_rate
    (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (hdet : W.det ≠ 0)
    (hdale : DalesLaw W)
    (hcol : ∀ b, ∃ a, W a b ≠ 0)
    (hpos : ∃ a b, 0 < W a b) :
    Set.Infinite {X : Fin n → ℝ | (∀ a, 0 < X a) ∧ ∃ a, (-(W⁻¹ *ᵥ X)) a < 0}

end WantedExt.Biology.Neuroscience.BalancedStateBreakdownWanted
