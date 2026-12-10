/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Pulse-coupled oscillators (Mirollo–Strogatz)

The model of Mirollo and Strogatz (1990) of `N` identical integrate-and-fire oscillators: the
hypotheses on the state function `f` and its inverse `g` (`StateFunction`), and one firing event of
the population (`fire`). The definitions keep the namespace
`WantedExt.Biology.Neuroscience.PulseCoupledSynchronyWanted` of the module that first stated them,
which states the expansion step of the firing map over them.

Sources: R. E. Mirollo and S. H. Strogatz, "Synchronization of pulse-coupled biological
oscillators", SIAM J. Appl. Math. 50 (1990) 1645–1662, Sections 2.1 and 3.1.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.PulseCoupledSynchronyWanted

open Finset
open scoped ContDiff

variable {N : ℕ}

/-- The hypotheses on the state function `f` and its inverse `g` (Mirollo and Strogatz 1990,
Section 2.1): `f` is smooth on `[0, 1]`, with `f(0) = 0`, `f(1) = 1`, `f' > 0` and `f'' < 0` on
`[0, 1]` (one-sided derivatives at the endpoints); `g` maps `[0, 1]` to `[0, 1]` and is the
inverse of `f` there. -/
structure StateFunction (f g : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ f (Set.Icc 0 1)
  map_zero : f 0 = 0
  map_one : f 1 = 1
  deriv_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < derivWithin f (Set.Icc 0 1) x
  deriv2_neg : ∀ x ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin 2 f (Set.Icc 0 1) x < 0
  inv_mem : ∀ y ∈ Set.Icc (0 : ℝ) 1, g y ∈ Set.Icc (0 : ℝ) 1
  f_g : ∀ y ∈ Set.Icc (0 : ℝ) 1, f (g y) = y
  g_f : ∀ x ∈ Set.Icc (0 : ℝ) 1, g (f x) = x

open Classical in
/-- One firing event of the population with phases `φ`: all phases advance by `1 - max φ`, the
`k` oscillators that reach phase `1` fire with strength `s k` and reset to `0`, and every other
oscillator `j` moves to phase `g(f(ψ_j) + s k)` if `f(ψ_j) + s k < 1`, and is absorbed (reset to
`0`) otherwise, where `ψ` are the advanced phases. -/
noncomputable def fire (f g : ℝ → ℝ) (s : ℕ → ℝ) (φ : Fin N → ℝ) : Fin N → ℝ :=
  let ψ : Fin N → ℝ := fun i => φ i + (1 - ⨆ j, φ j)
  let k := (univ.filter fun i => ψ i = 1).card
  fun i => if ψ i = 1 ∨ 1 ≤ f (ψ i) + s k then 0 else g (f (ψ i) + s k)

end WantedExt.Biology.Neuroscience.PulseCoupledSynchronyWanted
