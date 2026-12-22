/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.ConditionalLevinKt

@[expose] public section

/-!
# Tests for conditional Levin–Kolmogorov complexity and GapMcKtP
-/

set_option autoImplicit false

open Cslib.GapMcKtPWanted

namespace CSLibExtTest.Computability.Kolmogorov.ConditionalLevinKt

/-- Some positive-time description attains `Kt(x | z)`. -/
example (U : TimedUniversalMachine) (x z : List Bool) :
    ∃ p : List Bool, ∃ t : ℕ, 0 < t ∧ U.machine.outputsWithin p z x t ∧
      (Kt U).1.complexity x z = p.length + Nat.clog 2 t :=
  ((Kt U).2.1 x z).1

/-- `Kt(x | z)` is at most the cost of every positive-time description. -/
example (U : TimedUniversalMachine) (x z p : List Bool) (t : ℕ) (ht : 0 < t)
    (h : U.machine.outputsWithin p z x t) :
    (Kt U).1.complexity x z ≤ p.length + Nat.clog 2 t :=
  ((Kt U).2.1 x z).2 p t ht h

/-- The YES and NO sets of `GapMcKtP` are disjoint, by the strict separation of the
thresholds at admissible lengths. -/
example (U : TimedUniversalMachine) (T : GapThresholds) (x z : List Bool)
    (hyes : (x, z) ∈ ((Kt U).1.GapMcKtP T).1) (hno : (x, z) ∈ ((Kt U).1.GapMcKtP T).2) :
    False := by
  obtain ⟨-, hL, hle⟩ := (((Kt U).2.2 T x z).1).1 hyes
  obtain ⟨-, -, hge⟩ := (((Kt U).2.2 T x z).2).1 hno
  exact absurd (hge.trans hle) (not_le.2 (T.separated _ hL))

/-- An equal-length pair at an admissible length lies in the promise exactly when its complexity
is at most the YES threshold or at least the NO threshold. -/
example (U : TimedUniversalMachine) (γ : ℝ) (x z : List Bool) (hlen : x.length = z.length)
    (hL : x.length ∈ (logarithmicThresholds γ).lengths) :
    ((x, z) ∈ ((Kt U).1.GapMcKtP (logarithmicThresholds γ)).1 ∨
        (x, z) ∈ ((Kt U).1.GapMcKtP (logarithmicThresholds γ)).2) ↔
      (((Kt U).1.complexity x z : ℝ) ≤ γ * Real.logb 2 x.length ∨
        (x.length : ℝ) - 1 ≤ (Kt U).1.complexity x z) := by
  rw [((Kt U).2.2 _ x z).1, ((Kt U).2.2 _ x z).2]
  simp only [logarithmicThresholds]
  constructor
  · rintro (⟨-, -, h⟩ | ⟨-, -, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨hlen, hL, h⟩
    · exact Or.inr ⟨hlen, hL, h⟩

end CSLibExtTest.Computability.Kolmogorov.ConditionalLevinKt
