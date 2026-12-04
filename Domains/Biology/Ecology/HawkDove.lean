/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorStability
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Hawk–Dove game with cheap fights

In the Hawk–Dove game two contestants compete for a resource of value `V`. A Hawk escalates and
a Dove retreats from an escalated contest: two Hawks each win `V` or are injured at cost `C`
with even chances, a Hawk takes the resource from a Dove, and two Doves share it. With rows and
columns ordered Hawk, Dove, the row player's payoff matrix is
`A = [[(V - C) / 2, V], [0, V / 2]]` (`payoffMatrix V C`).

Write `E(q, p)` for the payoff `(q, 1 - q) · A (p, 1 - p)` of the mixed strategy that plays Hawk
with probability `q` against the one that plays Hawk with probability `p`. For all real `V`,
`C`, `p` and `q`, `E(q, p) = q (V - p C) / 2 + (1 - p) V / 2`, so
`E(q, p) - E(p, p) = (q - p)(V - p C) / 2`. When fights are cheap, `V ≥ C > 0`:

* against any `p < 1`, pure Hawk earns `(1 - p)(V - p C) / 2 > 0` more than `p` itself, so no
  `p < 1` is even a symmetric Nash equilibrium;
* against pure Hawk, every `q < 1` earns `(1 - q)(V - C) / 2 ≥ 0` less than Hawk itself, strictly
  when `V > C`; when `V = C` it earns as much, and against `q` Hawk then earns
  `C (1 - q)² / 2 > 0` more than `q` itself, which is the second ESS condition.

## Main definitions

* `payoffMatrix V C`: the Hawk–Dove payoff matrix `[[(V - C) / 2, V], [0, V / 2]]`, rows and
  columns ordered Hawk, Dove.

## Main results

* `isESS_iff_of_le`: for `C > 0`, `V ≥ C` and every real `p`, the vector `(p, 1 - p)` is an
  evolutionarily stable state of `payoffMatrix V C` (`Replicator.IsESS`) if and only if
  `p = 1`: pure Hawk is the only ESS.

## Implementation notes

The ESS predicate is the matrix-game `MathlibExt.Biology.Dynamics.Replicator.IsESS` of
`Domains.Biology.Dynamics.ReplicatorStability`, which includes membership of the simplex, so
`isESS_iff_of_le` holds for every real `p`, both sides being false when `p` is outside
`0 ≤ p ≤ 1`. The forward direction goes through `IsESS.isNash`.

## References

* J. Maynard Smith, *Evolution and the Theory of Games*, Cambridge University Press (1982),
  Ch. 2.
-/

@[expose] public section

namespace Domains.Biology.Ecology.HawkDove

open Matrix
open MathlibExt.Biology.Dynamics.Replicator (IsESS)

/-- **Hawk–Dove payoff matrix.** The row player's payoffs `[[(V - C) / 2, V], [0, V / 2]]` for
the value of the resource `V` and the cost of injury `C`, with rows and columns ordered Hawk
(index `0`), Dove (index `1`). The mixed strategy that plays Hawk with probability `p` is the
vector `(p, 1 - p)`.

Source: Maynard Smith (1982), Ch. 2. -/
noncomputable def payoffMatrix (V C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(V - C) / 2, V; 0, V / 2]

-- For all real `V`, `C`, `q` and `p`, the payoff of `(q, 1 - q)` against `(p, 1 - p)` is
-- `q (V - p C) / 2 + (1 - p) V / 2`.
private lemma payoff_eq (V C q p : ℝ) :
    ![q, 1 - q] ⬝ᵥ payoffMatrix V C *ᵥ ![p, 1 - p] = q * (V - p * C) / 2 + (1 - p) * V / 2 := by
  simp [payoffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

-- Every `q : Fin 2 → ℝ` whose coordinates sum to `1` is `(q 0, 1 - q 0)`.
private lemma eq_vecCons_of_sum_eq_one {q : Fin 2 → ℝ} (h : ∑ i, q i = 1) :
    q = ![q 0, 1 - q 0] := by
  rw [Fin.sum_univ_two] at h
  ext i
  fin_cases i
  · simp
  · simp
    linarith

/-- **Hawk–Dove game: pure Hawk is the only ESS when `V ≥ C > 0`.** Let `C > 0` and `V ≥ C`. For
every real `p`, the vector `(p, 1 - p)` is an evolutionarily stable state of the Hawk–Dove matrix
game (`Replicator.IsESS` for `payoffMatrix V C`) if and only if `p = 1` (pure Hawk). For
`0 ≤ p ≤ 1` the vector is the mixed strategy that plays Hawk with probability `p`; for other `p`
both sides are false, since `Replicator.IsESS` requires a mixed strategy.

Source: Maynard Smith (1982), Ch. 2, for the Hawk–Dove game and for pure Hawk being an ESS when
`V > C`. Derived here: the boundary case `V = C`, where Dove earns as much as Hawk against Hawk
and the second ESS condition decides, and the converse, that no other `p` is an ESS, both from
the identity `E(q, p) - E(p, p) = (q - p)(V - p C) / 2` for the payoff `E(q, p)` of `(q, 1 - q)`
against `(p, 1 - p)`. -/
theorem isESS_iff_of_le (V C : ℝ) (hC : 0 < C) (hCV : C ≤ V) (p : ℝ) :
    IsESS (payoffMatrix V C) ![p, 1 - p] ↔ p = 1 := by
  constructor
  · intro h
    have hp1 : p ≤ 1 := by
      have := h.1.1 1
      simp at this
      linarith
    by_contra hne
    have hlt : p < 1 := lt_of_le_of_ne hp1 hne
    -- Against `(p, 1 - p)`, pure Hawk earns `(1 - p)(V - p C) / 2 > 0` more than `(p, 1 - p)`,
    -- so `(p, 1 - p)` is not even a symmetric Nash equilibrium.
    have hN := h.isNash.2 ![1, 1 - 1]
      ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩
    rw [payoff_eq, payoff_eq] at hN
    have hVp : 0 < V - p * C := by nlinarith
    nlinarith [mul_pos (sub_pos.2 hlt) hVp]
  · rintro rfl
    refine ⟨⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩, ?_⟩
    rintro q ⟨hq0, hq1⟩ hne
    obtain ⟨r, rfl⟩ : ∃ r, q = ![r, 1 - r] := ⟨q 0, eq_vecCons_of_sum_eq_one hq1⟩
    have hr1 : r ≤ 1 := by
      have := hq0 1
      simp at this
      linarith
    have hr : r < 1 := by
      refine lt_of_le_of_ne hr1 ?_
      rintro rfl
      exact hne rfl
    simp only [payoff_eq]
    rcases hCV.lt_or_eq with hlt | rfl
    · -- `V > C`: against Hawk, `(r, 1 - r)` earns `(1 - r)(V - C) / 2 > 0` less than Hawk.
      left
      nlinarith [mul_pos (sub_pos.2 hr) (sub_pos.2 hlt)]
    · -- `V = C`: it earns as much against Hawk, and `C (1 - r)² / 2 > 0` less against itself.
      right
      constructor
      · ring
      · nlinarith [mul_pos (mul_pos (sub_pos.2 hr) (sub_pos.2 hr)) hC]

end Domains.Biology.Ecology.HawkDove
