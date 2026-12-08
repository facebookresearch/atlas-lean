/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign

@[expose] public section

namespace WantedExt.Biology.SignCompatibleInternalCycleWanted

/-- A sign-compatible internal cycle of the flux `v`: a nonzero vector `k` supported on the
internal reactions, steady (`S.mulVec k = 0`), and run in the same direction as `v`
wherever active. The exchange reactions are the complement of `I`. -/
def IsSignCompatibleInternalCycle {M R : Type*} [Fintype M] [Fintype R]
    (S : Matrix M R ℝ) (I : Set R) (v k : R → ℝ) : Prop :=
  k ≠ 0 ∧ (∀ r ∉ I, k r = 0) ∧ S.mulVec k = 0 ∧
    ∀ r ∈ I, k r ≠ 0 → v r ≠ 0 ∧ 0 < k r * v r

/-- A flux is loopless when it admits no sign-compatible internal cycle. -/
def IsLoopless {M R : Type*} [Fintype M] [Fintype R]
    (S : Matrix M R ℝ) (I : Set R) (v : R → ℝ) : Prop :=
  ¬∃ k, IsSignCompatibleInternalCycle S I v k

/-- **Sign-compatible internal cycle of a flux.** For finite species `M` and reactions `R`,
the internal reactions are `I` and the exchange reactions are its complement. A
sign-compatible internal cycle of a flux `v` is a nonzero vector `k` vanishing on every
exchange reaction, steady over all species (`∑ r, S m r * k r = 0` for every species `m`,
which for `k` supported on `I` is the sum over the internal reactions), and run in the
same direction as `v` wherever active (`k r ≠ 0` forces `v r ≠ 0` and `0 < k r * v r`).
The flux `v` is loopless when no such cycle exists. Every positive multiple of a
sign-compatible internal cycle is one, and whether `v` is loopless depends only on the
sign vector `(Real.sign (v r))_{r ∈ I}`.

The steady-state balance ranges over all species, including species exchanged with the
environment: a combination of internal reactions with nonzero net conversion of an
exchanged species is not an internal cycle.

Sources: D. De Martino, F. Capuani, M. Mori, A. De Martino and E. Marinari, "Counting
and correcting thermodynamically infeasible flux cycles in genome-scale metabolic
networks", Metabolites 3 (2013), 946–966, Section 1, Equation (3), and Section 2.2.4,
Figure 2 and Equations (8)–(11), doi:10.3390/metabo3040946. -/
theorem_wanted signCompatibleInternalCycle_spec {M R : Type*} [Fintype M] [Fintype R]
    (S : Matrix M R ℝ) (I : Set R) (v : R → ℝ) :
    (∀ k : R → ℝ, IsSignCompatibleInternalCycle S I v k ↔
      k ≠ 0 ∧ (∀ r ∉ I, k r = 0) ∧ (∀ m : M, ∑ r : R, S m r * k r = 0) ∧
        ∀ r ∈ I, k r ≠ 0 → v r ≠ 0 ∧ 0 < k r * v r) ∧
    (∀ (c : ℝ) (k : R → ℝ), 0 < c →
      IsSignCompatibleInternalCycle S I v k →
        IsSignCompatibleInternalCycle S I v (c • k)) ∧
    (∀ w : R → ℝ, (∀ r ∈ I, Real.sign (v r) = Real.sign (w r)) →
      (IsLoopless S I v ↔ IsLoopless S I w))

end WantedExt.Biology.SignCompatibleInternalCycleWanted
