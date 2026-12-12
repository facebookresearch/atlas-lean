/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Synchronization of pulse-coupled oscillators (Mirollo–Strogatz)

Following Mirollo and Strogatz (1990), `N` identical integrate-and-fire oscillators have phases
`φ_i ∈ [0, 1]` that advance at the same speed and states `x_i = f(φ_i)`, where `f` and its inverse
`g` satisfy `StateFunction`: `f` is smooth on `[0, 1]`, with `f(0) = 0`, `f(1) = 1`, `f' > 0` and
`f'' < 0`, and `g` is the inverse of `f` on `[0, 1]`. An oscillator that reaches phase `1` fires and
resets to `0`; the states of the other oscillators jump by the strength of the pulse, and an
oscillator whose state would reach `1` is absorbed into the firing group (it resets with it). The
planned pages define the iteration with the summed strengths.

This module states the expansion step, `hasDerivAt_firingMap_lt_neg_one`. The measure-zero statement
for never-absorbed configurations (with return-map injectivity and volume expansion)
and full synchronization almost everywhere (`Synchronized` after finitely many firings,
by induction on the number of groups with null sets pulled back through mergers; `IsAbsorbed`
records a merger) are tracked as planned results depending on it, and are not stated here as
`theorem_wanted`.

Here the system is observed at firing events (`fire`): all phases advance until the largest
reaches `1`, the oscillators at `1` (a group of size `k`) fire with strength `s k`, and each other
oscillator moves to `g(f(φ_j) + s k)` if `f(φ_j) + s k < 1` and is absorbed (reset to `0`)
otherwise; `g` is evaluated only on `[0, 1)`. Group strengths are given by any rule `s` with
`s k > 0` for every group size `k ≥ 1`; this includes the identical-strength rule `s k = ε`, the
additive rule `s k = k ε`, and every strength `≥ 1` (immediate absorption of all other
oscillators). Strength rules that depend on more than the group size are not stated.

Sources: R. E. Mirollo and S. H. Strogatz, "Synchronization of pulse-coupled biological
oscillators", SIAM J. Appl. Math. 50 (1990) 1645–1662.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.PulseCoupledOscillators
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

namespace WantedExt.Biology.Neuroscience.PulseCoupledSynchronyWanted

open Finset
open scoped ContDiff

variable {N : ℕ}

/-- The population is fully synchronized: all phases are equal. -/
def Synchronized (φ : Fin N → ℝ) : Prop :=
  ∀ i j, φ i = φ j

/-- Some two oscillators share a phase: an absorption has merged them into one group (or they
started together). -/
def IsAbsorbed (φ : Fin N → ℝ) : Prop :=
  ¬ Function.Injective φ

/-- The firing map of two oscillators (Mirollo and Strogatz 1990):
`h(φ) = g(f(1 - φ) + ε)`. If one oscillator has just fired and the other is at phase `φ`, then
when the second reaches threshold the first is at phase `1 - φ`, and after the pulse of strength
`ε` it is at phase `h(φ)`, provided `f(1 - φ) + ε < 1` (no absorption). -/
noncomputable def firingMap (f g : ℝ → ℝ) (ε φ : ℝ) : ℝ :=
  g (f (1 - φ) + ε)

/-- **The firing map expands.** Let `f` and `g` satisfy `StateFunction f g`: `f` is smooth on
`[0, 1]`, with `f(0) = 0`, `f(1) = 1`, `f' > 0` and `f'' < 0` on `[0, 1]` (one-sided derivatives at
the endpoints), and `g` maps `[0, 1]` to `[0, 1]` and is the inverse of `f` there. Let `ε > 0` and
`0 < φ < 1`, and assume no absorption, `f(1 - φ) + ε < 1`. Then the firing map
`h = firingMap f g ε` has a derivative `d` at `φ` with `d < -1`.

Source: R. E. Mirollo and S. H. Strogatz, "Synchronization of pulse-coupled biological
oscillators", SIAM J. Appl. Math. 50 (1990) 1645–1662. -/
theorem_wanted hasDerivAt_firingMap_lt_neg_one (f g : ℝ → ℝ) (hfg : StateFunction f g)
    (ε φ : ℝ) (hε : 0 < ε) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hnoabs : f (1 - φ) + ε < 1) :
    ∃ d : ℝ, HasDerivAt (firingMap f g ε) d φ ∧ d < -1

end WantedExt.Biology.Neuroscience.PulseCoupledSynchronyWanted
