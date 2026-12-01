/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 92
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Lattice.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

open Asymptotics Filter

namespace MathlibExt.Geometry.ErdosProblem92Wanted

/-! Source record `FC-ErdosProblem92`, ported from FormalConjectures
`ErdosProblems/92.lean` (the equidistance toolkit with its boundedness
proof, and the two disproved weak/strong variants) and checked against
erdosproblems.com/92. `ℝ²` is written `EuclideanSpace ℝ (Fin 2)` (the
notation is absent from this Mathlib pin); `dist`, `=o`, and `Real.log`
are Mathlib's. Status: resolved false (both variants; via the disproof
of Problem 90). The historical positive propositions are preserved as
`conjectureWeak`/`conjectureStrong`; their disproofs are the
unregistered companion `disprovedForm`. -/

open Classical in
/-- Most points of `points` on one circle about `x`. -/
noncomputable def maxEquidistantPointsAt
    (x : EuclideanSpace ℝ (Fin 2)) (points : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  letI otherPoints := points.erase x
  letI distances := otherPoints.image (dist x)
  sSup (distances.image fun d ↦ (otherPoints.filter fun p ↦ dist x p = d).card)

/-- Every point sees at least `k` equidistant others. -/
def hasMinEquidistantProperty (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  A.Nonempty ∧ ∀ x ∈ A, k ≤ maxEquidistantPointsAt x A

/-- Attainable equidistance values for `n`-point sets. -/
@[nolint defsWithUnderscore]
noncomputable def possible_f_values (n : ℕ) : Set ℕ :=
  {k | ∃ (points : Finset (EuclideanSpace ℝ (Fin 2))) (_ : points.card = n),
    hasMinEquidistantProperty k points}

/-- Attainable values are bounded by `n`. -/
theorem possible_f_values_BddAbove (n : ℕ) : BddAbove (possible_f_values n) := by
  classical
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨points, hcard, ⟨x, hx⟩, hall⟩ := hk
  refine (hall x hx).trans ?_
  unfold maxEquidistantPointsAt
  refine csSup_le' fun m hm => ?_
  rw [Finset.mem_coe, Finset.mem_image] at hm
  obtain ⟨d, hd, rfl⟩ := hm
  calc ((points.erase x).filter fun p => dist x p = d).card
      ≤ (points.erase x).card := Finset.card_filter_le _ _
    _ ≤ points.card := Finset.card_erase_le
    _ = n := hcard

/-- Maximal equidistance number for `n` planar points. -/
noncomputable def f (n : ℕ) : ℕ := sSup <| possible_f_values n

/-- `f` is `n^{o(1)}` (weak variant, disproved). -/
def conjectureWeak : Prop :=
  ∃ o : ℕ → ℝ,
    o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ n, (f n : ℝ) ≤ n ^ (o n)

/-- `f` is `n^{c/log log n}` (strong variant, disproved). -/
def conjectureStrong : Prop :=
  ∃ c > 0, ∀ᶠ n in atTop, (f n : ℝ) ≤ n ^ (c / (n : ℝ).log.log)

/-- Neither variant holds (companion recording the disproofs). -/
def disprovedForm : Prop := ¬ conjectureWeak ∧ ¬ conjectureStrong

/--
Resolved false: Both targets refuted. Sawin (arXiv:2605.20579) gives n-point sets, n arbitrarily
large, with > n^1.014 unit-distance pairs. Pruning vertices of degree < average/2 leaves n' <= n
points (n' -> infinity) with minimum unit-distance degree >= n^0.014/... >= n'^c, so f(n') >=
n'^c for infinitely many n'. That contradicts f(n) <= n^{o(1)} (weak) and, a fortiori, eventual
f(n) <= n^{c/log log n} (strong). erdosproblems.com/92 states the disproof of #90 disproves #92.
Lean f counts, per point, the most others at one distance, so unit-distance degree is a lower
bound. No Lean proof of #92 itself. This records external mathematics; no external Lean proof
was replayed or imported by this migration. This target is refuted: Target conjectureWeak
refuted. Both targets refuted. Sawin (arXiv:2605.20579) gives n-point sets, n arbitrarily large,
with > n^1.014 unit-distance pairs. Pruning vertices of degree < average/2 leaves n' <= n points
(n' -> infinity) with minimum unit-distance degree >= n^0.014/... >= n'^c, so f(n') >= n'^c for
infinitely many n'. That contradicts f(n) <= n^{o(1)} (weak) and, a fortiori, eventual f(n) <=
n^{c/log log n} (strong). erdosproblems.com/92 states the disproof of #90 disproves #92. Lean f
counts, per point, the most others at one distance, so unit-distance degree is a lower bound. No
Lean proof of #92 itself. Source: Erdos Problems #92 (status disproved),
https://www.erdosproblems.com/92; W. Sawin, An explicit lower bound for the unit distance
problem, arXiv:2605.20579, https://arxiv.org/abs/2605.20579; Alon, Bloom, Gowers, Litt, Sawin,
Shankar, Tsimerman, Wang, Wood, Remarks on the disproof of the unit distance conjecture,
https://arxiv.org/abs/2605.20695. Moved from `OpenConjectures/Geometry/ErdosProblem92`.
-/
public theorem_wanted conjectureWeak_refuted : ¬ conjectureWeak

/--
Resolved false: Both targets refuted. Sawin (arXiv:2605.20579) gives n-point sets, n arbitrarily
large, with > n^1.014 unit-distance pairs. Pruning vertices of degree < average/2 leaves n' <= n
points (n' -> infinity) with minimum unit-distance degree >= n^0.014/... >= n'^c, so f(n') >=
n'^c for infinitely many n'. That contradicts f(n) <= n^{o(1)} (weak) and, a fortiori, eventual
f(n) <= n^{c/log log n} (strong). erdosproblems.com/92 states the disproof of #90 disproves #92.
Lean f counts, per point, the most others at one distance, so unit-distance degree is a lower
bound. No Lean proof of #92 itself. This records external mathematics; no external Lean proof
was replayed or imported by this migration. This target is refuted: Target conjectureStrong
refuted. Both targets refuted. Sawin (arXiv:2605.20579) gives n-point sets, n arbitrarily large,
with > n^1.014 unit-distance pairs. Pruning vertices of degree < average/2 leaves n' <= n points
(n' -> infinity) with minimum unit-distance degree >= n^0.014/... >= n'^c, so f(n') >= n'^c for
infinitely many n'. That contradicts f(n) <= n^{o(1)} (weak) and, a fortiori, eventual f(n) <=
n^{c/log log n} (strong). erdosproblems.com/92 states the disproof of #90 disproves #92. Lean f
counts, per point, the most others at one distance, so unit-distance degree is a lower bound. No
Lean proof of #92 itself. Source: Erdos Problems #92 (status disproved),
https://www.erdosproblems.com/92; W. Sawin, An explicit lower bound for the unit distance
problem, arXiv:2605.20579, https://arxiv.org/abs/2605.20579; Alon, Bloom, Gowers, Litt, Sawin,
Shankar, Tsimerman, Wang, Wood, Remarks on the disproof of the unit distance conjecture,
https://arxiv.org/abs/2605.20695. Moved from `OpenConjectures/Geometry/ErdosProblem92`.
-/
public theorem_wanted conjectureStrong_refuted : ¬ conjectureStrong

end MathlibExt.Geometry.ErdosProblem92Wanted
