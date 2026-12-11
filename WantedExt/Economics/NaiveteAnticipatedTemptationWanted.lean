/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Metrizable.Basic

@[expose] public section

open MeasureTheory

namespace WantedExt.Economics.NaiveteAnticipatedTemptationWanted

def Menu (C : Type*) [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] : Type _ :=
  { x : Set (ProbabilityMeasure C) // x.Nonempty ∧ IsCompact x }

def singletonMenu (C : Type*) [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
    (p : ProbabilityMeasure C) : Menu C :=
  ⟨{p}, ⟨p, rfl⟩, isCompact_singleton⟩

noncomputable def mixLottery (C : Type*) [MeasurableSpace C]
    (p q : ProbabilityMeasure C) (α : ℝ) : Measure C :=
  ENNReal.ofReal α • (p : Measure C) + ENNReal.ofReal (1 - α) • (q : Measure C)

def IsAffineOnMixtures (C : Type*) [MeasurableSpace C]
    (u : ProbabilityMeasure C → ℝ) : Prop :=
  ∀ (p q : ProbabilityMeasure C) (α : ℝ), α ∈ Set.Icc 0 1 →
    ∀ r : ProbabilityMeasure C, (r : Measure C) = mixLottery C p q α →
      u r = α * u p + (1 - α) * u q

def IsExpectedUtility (C : Type*) [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
    (u : ProbabilityMeasure C → ℝ) : Prop :=
  Continuous u ∧ IsAffineOnMixtures C u

def PosAffineEquiv (C : Type*) [MeasurableSpace C]
    (u v : ProbabilityMeasure C → ℝ) : Prop :=
  ∃ (a b : ℝ), 0 < a ∧ ∀ p, u p = a * v p + b

def argMax (C : Type*) [MeasurableSpace C]
    (u : ProbabilityMeasure C → ℝ) (x : Set (ProbabilityMeasure C)) :
    Set (ProbabilityMeasure C) :=
  { p ∈ x | ∀ q ∈ x, u q ≤ u p }

noncomputable def strotzU (C : Type*) [MeasurableSpace C]
    (u vhat : ProbabilityMeasure C → ℝ) (x : Set (ProbabilityMeasure C)) : ℝ :=
  sSup (u '' argMax C vhat x)

def IsStrotzRepresentation (C : Type*) [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
    (pref : Menu C → Menu C → Prop) (ch : Menu C → ProbabilityMeasure C)
    (u v vhat : ProbabilityMeasure C → ℝ) : Prop :=
  (IsExpectedUtility C u ∧ ∃ p q, u p ≠ u q) ∧
  (IsExpectedUtility C v ∧ ∃ p q, v p ≠ v q) ∧
  (IsExpectedUtility C vhat ∧ ∃ p q, vhat p ≠ vhat q) ∧
  (∀ x : Menu C, ∃ p ∈ argMax C vhat x.val, u p = strotzU C u vhat x.val) ∧
  (∀ x y : Menu C, pref x y ↔ strotzU C u vhat x.val ≥ strotzU C u vhat y.val) ∧
  ∀ x : Menu C, ch x ∈ argMax C u (argMax C v x.val)

def IsNaive (C : Type*) [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
    (pref : Menu C → Menu C → Prop) (ch : Menu C → ProbabilityMeasure C) : Prop :=
  ∀ x : Menu C, pref x (singletonMenu C (ch x))

def IsSophisticated (C : Type*) [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
    (pref : Menu C → Menu C → Prop) (ch : Menu C → ProbabilityMeasure C) : Prop :=
  ∀ x : Menu C, pref x (singletonMenu C (ch x)) ∧ pref (singletonMenu C (ch x)) x

def MoreAligned (C : Type*) [MeasurableSpace C]
    (u v vhat : ProbabilityMeasure C → ℝ) : Prop :=
  (∃ α ∈ Set.Icc (0 : ℝ) 1,
    PosAffineEquiv C vhat (fun p => α * u p + (1 - α) * v p)) ∨
  PosAffineEquiv C v (fun p => -u p)

/-- **Naivete is anticipated temptation more aligned with commitment utility.**
Let `C` be a compact metrizable space of outcomes with its Borel σ-algebra, and
`ProbabilityMeasure C` the Borel probability measures `Δ(C)` with the weak topology
(topology of convergence in distribution). Menus (`Menu C`) are the nonempty compact
subsets of `Δ(C)`. An expected-utility function (`IsExpectedUtility C u`) is a weakly
continuous `u : Δ(C) → ℝ` with `u r = α * u p + (1 - α) * u q` whenever the lottery
`r` equals the mixture `α * p + (1 - α) * q` of measures (`mixLottery`,
`IsAffineOnMixtures`); it is nontrivial if `∃ p q, u p ≠ u q`. `PosAffineEquiv C u v`
(`u ≈ v`) means `u p = a * v p + b` for all `p` for some `a > 0`; `argMax C u x` is
`B_u(x) = argmax_{p ∈ x} u(p)`. A Strotz representation (`IsStrotzRepresentation`) of
the menu preference `pref` and choice function `ch` is a triple `(u, v, vhat)` of
nontrivial expected-utility functions such that `strotzU C u vhat x` (the `sSup` of `u`
over `B_vhat(x)`, attained) represents `pref`, and `ch x ∈ B_u(B_v(x))` for every menu.
The individual is naive (`IsNaive`) if `x ≽ {ch(x)}` for every menu (`singletonMenu`),
sophisticated (`IsSophisticated`) if `x ~ {ch(x)}` for every menu. `MoreAligned C u v
vhat` (`vhat ≫_u v`) means `vhat ≈ α * u + (1 - α) * v` for some `α ∈ [0, 1]` or
`v ≈ -u`. Then naivete holds if and only if anticipated temptation is more aligned
with commitment utility, and sophistication if and only if `vhat ≈ v`.

Source: D. S. Ahn, R. Iijima, Y. Le Yaouanq and T. Sarver, "Behavioural characterizations
of naivete for time-inconsistent preferences", _Review of Economic Studies_ 86(6) (2019),
2319–2355, https://doi.org/10.1093/restud/rdy076, Section 3.1 (primitives: outcomes,
lotteries, menus, expected-utility functions, `≈`, `B_u`, the preference and the choice
function) and Section 3.2 (Definition 1, naive and sophisticated; Definition 2, Strotz
representation; Definition 3, more `u`-aligned; Theorem 1). -/
theorem_wanted naivete_sophistication_iff_alignment
    (C : Type*) [TopologicalSpace C] [CompactSpace C]
    [TopologicalSpace.MetrizableSpace C] [MeasurableSpace C] [BorelSpace C]
    (pref : Menu C → Menu C → Prop) (ch : Menu C → ProbabilityMeasure C)
    (u v vhat : ProbabilityMeasure C → ℝ)
    (hrep : IsStrotzRepresentation C pref ch u v vhat) :
    (IsNaive C pref ch ↔ MoreAligned C u v vhat) ∧
    (IsSophisticated C pref ch ↔ PosAffineEquiv C vhat v)

end WantedExt.Economics.NaiveteAnticipatedTemptationWanted
