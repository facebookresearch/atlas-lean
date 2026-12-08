/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Recombination load outside a selected maximal-fitness genotype -/

@[expose] public section

namespace WantedExt.Biology.RecombinationLoadWanted

/-- Deterministic recombination increases the number of individuals whose genotype differs
from a selected maximal-fitness genotype by at most a factor `1 + r`. Genotypes have `L` loci
over a finite allele alphabet. Exactly proportion `r` of every initial genotype class
participates, and `pairing` assigns each participant to exactly one of the two slots of a pair.
Each pair is replaced by two offspring inheriting each allele from one of its parents;
nonparticipants remain unchanged. The participation equality and pairing data express the
integer-count and pairing feasibility conditions without rounding. Other fitness maximizers
are counted whenever their genotype differs from `g_max`; uniqueness is not assumed.

Source: K. Crona, "Recombination and peak jumping", PLoS ONE 13(3) (2018), e0193123,
Lemma 1, https://doi.org/10.1371/journal.pone.0193123. -/
public theorem_wanted nonoptimal_count_after_recombination_le
    {A : Type*} [Fintype A] (L N K : ℕ)
    (w : (Fin L → A) → ℝ) (g_max : Fin L → A)
    (hmax : ∀ g, w g ≤ w g_max)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (before after : Fin N → Fin L → A) (participates : Fin N → Prop)
    (hparticipation : ∀ g : Fin L → A,
      (Nat.card {i : Fin N // participates i ∧ before i = g} : ℝ) =
        r * (Nat.card {i : Fin N // before i = g} : ℝ))
    (pairing : (Fin K × Bool) ≃ {i : Fin N // participates i})
    (hinheritance : ∀ (p : Fin K) (b : Bool) (l : Fin L),
      after (pairing (p, b)).val l = before (pairing (p, false)).val l ∨
        after (pairing (p, b)).val l = before (pairing (p, true)).val l)
    (hunchanged : ∀ i : Fin N, ¬ participates i → after i = before i) :
    (Nat.card {i : Fin N // after i ≠ g_max} : ℝ) ≤
      (1 + r) * (Nat.card {i : Fin N // before i ≠ g_max} : ℝ)

end WantedExt.Biology.RecombinationLoadWanted
