/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.FiniteAlphabetTM2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Computability.Encoding
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace MathlibExt.ComputerScience.MetricKMedianApproximationWanted

structure Instance where
  n : ℕ
  k : ℕ
  clients : Finset (Fin n)
  facilities : Finset (Fin n)
  distance : Fin n → Fin n → ℚ
  nonneg : ∀ i j, 0 ≤ distance i j
  symm : ∀ i j, distance i j = distance j i
  triangle : ∀ i j l, distance i l ≤ distance i j + distance j l
  eq_zero : ∀ i j, distance i j = 0 ↔ i = j
  budget_pos : 1 ≤ k
  budget_le : k ≤ facilities.card

def frameNat (m : ℕ) : List Bool :=
  List.replicate (Computability.encodeNat m).length true ++
    [false] ++ Computability.encodeNat m

def encodeRat (q : ℚ) : List Bool :=
  [decide (q.num < 0)] ++ frameNat q.num.natAbs ++ frameNat q.den

def mask {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun i => decide (i ∈ S)

def encodeInstance (I : Instance) : List Bool :=
  frameNat I.n ++ frameNat I.k ++ mask I.clients ++ mask I.facilities ++
    (List.finRange I.n).flatMap (fun i =>
      (List.finRange I.n).flatMap fun j => encodeRat (I.distance i j))

def Feasible (I : Instance) (S : Finset (Fin I.n)) : Prop :=
  S.Nonempty ∧ S ⊆ I.facilities ∧ S.card ≤ I.k

noncomputable def cost (I : Instance) (S : Finset (Fin I.n))
    (hS : S.Nonempty) : ℝ :=
  ((∑ i ∈ I.clients, S.inf' hS (fun j => I.distance i j) : ℚ) : ℝ)

/-- **Deterministic metric k-median approximation with arbitrary positive slack.**
For every real `ε > 0`, one deterministic finite-alphabet TM2 computation, with a
single polynomial bound in the encoded input length, works for all finite labelled
rational metric instances and budgets `1 ≤ k ≤ |facilities|`. Its input is the framed
point count and budget, the client and facility masks, and the row-major reduced
rational distance matrix. Naturals use low-to-high bits, prefixed by their bit length
in unary and a zero; rationals use a negative-sign bit, framed numerator magnitude,
and framed denominator. Zero has an empty natural bit payload. Its exact output is
the full unframed membership mask of a nonempty facility subset of size at most `k`.
The sum of nearest-facility distances over clients is at most
`(1 + 2 / Real.exp 1 + ε)` times the minimum cost of a feasible subset, represented
by a feasible minimizing set `O`. Clients may be empty and may overlap facilities.
The computation may depend on `ε`; no exact `1 + 2 / Real.exp 1` ratio is asserted.

Sources: [Comparator statement, `OAI.MetricKMedian.main_finite_work`]
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MetricKMedian.lean#L59-L63)
and [formalization scope]
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/125.md). -/
public theorem_wanted exists_polyTime_approximation (ε : ℝ) (hε : 0 < ε) :
    ∃ solve : Instance → List Bool,
      Nonempty (Cslib.Complexity.FiniteAlphabetTM2ComputableInPolyTime
        encodeInstance id solve) ∧
      ∀ I : Instance, ∃ S : Finset (Fin I.n), ∃ hS : Feasible I S,
        solve I = mask S ∧
        ∃ O : Finset (Fin I.n), ∃ hO : Feasible I O,
          (∀ T : Finset (Fin I.n), ∀ hT : Feasible I T,
            cost I O hO.1 ≤ cost I T hT.1) ∧
          cost I S hS.1 ≤ (1 + 2 / Real.exp 1 + ε) * cost I O hO.1

end MathlibExt.ComputerScience.MetricKMedianApproximationWanted
