/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 1028
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter
open scoped Asymptotics

namespace MathlibExt.Combinatorics.ErdosProblem1028Wanted

/-! Source record `FC-ErdosProblem1028`, ported from FormalConjectures
`ErdosProblems/1028.lean` (`def imbalance`, `noncomputable def H`,
`theorem erdos_1028`, `lower_bound`, `upper_bound`, `erdos_spencer`) and
checked against erdosproblems.com/1028. Upstream `≪`/`≫` is restated as
`=O[atTop]` (Vinogradov notation is absent here). Status: resolved true
(Erdős–Spencer; formalized in Lean). The four conjoined
established bounds are split into separate targets. -/

/-- The imbalance of a finite set `X` under a colouring `f`. -/
def imbalance (f : ℕ → ℕ → ℤ) (X : Finset ℕ) : ℤ :=
  |∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y|

/-- `H n` is the minimum, over all colourings `f` of pairs from
`{1, …, n}` with values in `{-1, 1}`, of the largest imbalance of a subset
`X ⊆ {1, …, n}`. -/
noncomputable def H (n : ℕ) : ℕ :=
  sInf {m | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
    ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)}

/-- `H` grows like `n ^ (3 / 2)` (established). -/
def thetaGrowth : Prop :=
  (fun n => (H n : ℝ)) =Θ[atTop]
    fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)

/-- The linear lower bound `H n ≥ n / 4` eventually (established). -/
def linearLowerBound : Prop :=
  ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ (H n : ℝ)

/-- The upper bound `H =O n ^ (3 / 2)` (established). -/
def upperBound : Prop :=
  (fun n => (H n : ℝ)) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)

/-- The matching lower bound `n ^ (3 / 2) =O H` (established). -/
def lowerBoundMatch : Prop :=
  (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) =O[atTop]
    (fun n => (H n : ℝ))

/--
Resolved true: All four targets are established bounds on H(n), the minimum over +-1 colourings
of the pairs of {1..n} of the maximum subset imbalance. Erdos [Er63d] proved n/4 <= H(n) <<
n^{3/2}, and Erdos-Spencer [ErSp71] proved H(n) >> n^{3/2}. Lean sums f(x,y) over x<y, the
standard unordered-pair reading; with ordered pairs and asymmetric f the source formula would
make H trivially 0, so the unordered reading is the intended one. A Lean proof of the upstream
statement is also linked from formal-conjectures. This records external mathematics; no external
Lean proof was replayed or imported by this migration. This target holds: H =Theta(n^{3/2}):
Erdos upper bound plus Erdos-Spencer lower bound. Source: Erdos Problems #1028 (T. F. Bloom),
accessed 2026-11-26, https://www.erdosproblems.com/1028; formal-conjectures
ErdosProblems/1028.lean, research solved, formal_proof link to plby/lean-proofs
src/v4.29.1/ErdosProblems/Erdos1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1028`.
-/
public theorem_wanted thetaGrowth_holds : thetaGrowth

/--
Resolved true: All four targets are established bounds on H(n), the minimum over +-1 colourings
of the pairs of {1..n} of the maximum subset imbalance. Erdos [Er63d] proved n/4 <= H(n) <<
n^{3/2}, and Erdos-Spencer [ErSp71] proved H(n) >> n^{3/2}. Lean sums f(x,y) over x<y, the
standard unordered-pair reading; with ordered pairs and asymmetric f the source formula would
make H trivially 0, so the unordered reading is the intended one. A Lean proof of the upstream
statement is also linked from formal-conjectures. This records external mathematics; no external
Lean proof was replayed or imported by this migration. This target holds: Eventually n/4 <=
H(n): Erdos [Er63d] (also implied by the n^{3/2} lower bound). Source: Erdos Problems #1028 (T.
F. Bloom), accessed 2026-11-26, https://www.erdosproblems.com/1028; formal-conjectures
ErdosProblems/1028.lean, research solved, formal_proof link to plby/lean-proofs
src/v4.29.1/ErdosProblems/Erdos1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1028`.
-/
public theorem_wanted linearLowerBound_holds : linearLowerBound

/--
Resolved true: All four targets are established bounds on H(n), the minimum over +-1 colourings
of the pairs of {1..n} of the maximum subset imbalance. Erdos [Er63d] proved n/4 <= H(n) <<
n^{3/2}, and Erdos-Spencer [ErSp71] proved H(n) >> n^{3/2}. Lean sums f(x,y) over x<y, the
standard unordered-pair reading; with ordered pairs and asymmetric f the source formula would
make H trivially 0, so the unordered reading is the intended one. A Lean proof of the upstream
statement is also linked from formal-conjectures. This records external mathematics; no external
Lean proof was replayed or imported by this migration. This target holds: H =O(n^{3/2}): Erdos
[Er63d]. Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean, research solved,
formal_proof link to plby/lean-proofs src/v4.29.1/ErdosProblems/Erdos1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1028`.
-/
public theorem_wanted upperBound_holds : upperBound

/--
Resolved true: All four targets are established bounds on H(n), the minimum over +-1 colourings
of the pairs of {1..n} of the maximum subset imbalance. Erdos [Er63d] proved n/4 <= H(n) <<
n^{3/2}, and Erdos-Spencer [ErSp71] proved H(n) >> n^{3/2}. Lean sums f(x,y) over x<y, the
standard unordered-pair reading; with ordered pairs and asymmetric f the source formula would
make H trivially 0, so the unordered reading is the intended one. A Lean proof of the upstream
statement is also linked from formal-conjectures. This records external mathematics; no external
Lean proof was replayed or imported by this migration. This target holds: n^{3/2} =O(H):
Erdos-Spencer [ErSp71]. Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean, research solved,
formal_proof link to plby/lean-proofs src/v4.29.1/ErdosProblems/Erdos1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1028`.
-/
public theorem_wanted lowerBoundMatch_holds : lowerBoundMatch

end MathlibExt.Combinatorics.ErdosProblem1028Wanted
