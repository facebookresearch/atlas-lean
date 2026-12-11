/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The instance model, bit encoders, output decoder and performance definitions are adapted from
OpenAI's `lean/ComparatorChallenges/KMedianRecovery.lean` in `openai/math`, revision 3344da59.
The comparator supplies the specification, not a proof of the wanted theorem.
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.FiniteAlphabetTM2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Bits

@[expose] public section

namespace Cslib.ComputerScience.RandomizedMetricKMedian

structure Instance where
  n : ℕ
  clients : Finset (Fin n)
  candidates : Finset (Fin n)
  k : ℕ
  distance : Fin n → Fin n → ℚ
  covered : clients ∪ candidates = Finset.univ
  candidates_nonempty : candidates.Nonempty
  k_pos : 0 < k
  distance_nonneg : ∀ i j, 0 ≤ distance i j
  distance_self : ∀ i, distance i i = 0
  distance_symm : ∀ i j, distance i j = distance j i
  distance_triangle : ∀ i j l, distance i l ≤ distance i j + distance j l

def encodeNat (n : ℕ) : List Bool :=
  List.replicate n.bits.length true ++ [false] ++ n.bits

def encodeRat (q : ℚ) : List Bool :=
  [decide (q.num < 0)] ++ encodeNat q.num.natAbs ++ encodeNat q.den

def encode (I : Instance) : List Bool :=
  encodeNat I.n ++ encodeNat I.k ++
    (List.finRange I.n).map (fun i => decide (i ∈ I.clients)) ++
    (List.finRange I.n).map (fun i => decide (i ∈ I.candidates)) ++
    ((List.finRange I.n).flatMap fun i =>
      (List.finRange I.n).flatMap fun j => encodeRat (I.distance i j))

def encodePair (p : List Bool × List Bool) : List Bool :=
  (p.1.flatMap fun b => [true, b]) ++ [false] ++ p.2

def seedWord {m : ℕ} (s : Fin m → Bool) : List Bool :=
  (List.finRange m).map s

def decode (I : Instance) (out : List Bool) : Finset (Fin I.n) :=
  I.candidates.filter fun i => out.getD i.val false = true

def Feasible (I : Instance) (S : Finset (Fin I.n)) : Prop :=
  S ⊆ I.candidates ∧ S.card ≤ I.k ∧ (I.clients.Nonempty → S.Nonempty)

noncomputable def cost (I : Instance) (S : Finset (Fin I.n)) : ℝ :=
  ∑ c ∈ I.clients, if h : S.Nonempty then S.inf' h (fun j => (I.distance c j : ℝ)) else 0

noncomputable def comparisonSets (I : Instance) : Finset (Finset (Fin I.n)) :=
  I.candidates.powerset.filter fun S => S.Nonempty ∧ S.card ≤ I.k

noncomputable def optimum (I : Instance) : ℝ := by
  classical
  exact (comparisonSets I).inf' (by
    obtain ⟨i, hi⟩ := I.candidates_nonempty
    refine ⟨{i}, ?_⟩
    simp only [comparisonSets, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.singleton_subset_iff.mpr hi, Finset.singleton_nonempty i,
      by simpa using Nat.succ_le_iff.mpr I.k_pos⟩) (cost I)

noncomputable def successProbability (I : Instance) (P : Polynomial ℕ)
    (run : List Bool × List Bool → List Bool) (σ : ℝ) : ℝ := by
  classical
  let m := P.eval (encode I).length
  exact ((Finset.univ.filter fun s : Fin m → Bool =>
    cost I (decode I (run (encode I, seedWord s))) ≤ (2 - σ) * optimum I).card : ℝ) /
      (2 : ℝ) ^ m

noncomputable def expectedCost (I : Instance) (P : Polynomial ℕ)
    (run : List Bool × List Bool → List Bool) : ℝ :=
  let m := P.eval (encode I).length
  (∑ s : Fin m → Bool, cost I (decode I (run (encode I, seedWord s)))) / (2 : ℝ) ^ m

/-- **Randomized metric k-median approximation below two.** There is an absolute real
`σ > 0` such that, for every real `a > 0`, one binary randomized polynomial-time algorithm
works on every finite labelled rational pseudometric instance. The client and candidate sets
cover the points, the candidate set is nonempty, and the budget is positive. Feasibility means
at most `k` candidate centers, nonempty when clients exist. Cost sums nearest-center distances
and is zero for empty centers; `optimum` minimizes it over nonempty candidate subsets of size
at most `k`.

The instance encoding gives the point count, budget, full client and candidate masks, and
row-major rational distances. Naturals are framed low-to-high `Nat.bits`; rationals give the
negative-numerator bit and framed numerator magnitude and denominator. The machine uses
`encodePair`, prefixing each first-word bit by one and terminating it by zero, and unframed
binary output, decoded by retaining candidates with a true bit at their position (missing
bits are false). A natural-coefficient polynomial `P` supplies exactly `P(|w|)` uniform seed
bits, and the deterministic finite-alphabet TM2 has polynomial running time in paired input
length. Every seed yields a feasible solution. Over the same full seed space, including
unsuccessful seeds, success probability is at least
`1 - (|clients| + |candidates| + 2)^(-a)` and expected cost is at most `(2 - σ) * optimum`;
success means cost at most that same bound. Distinct points may have distance zero.

Source: [Comparator statement and exact computational model](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KMedianRecovery.lean#L7-L104).

Source: [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/125.md). -/
public theorem_wanted exists_randomized_approximation_below_two :
    ∃ σ : ℝ, 0 < σ ∧ ∀ a : ℝ, 0 < a →
      ∃ (P : Polynomial ℕ) (run : List Bool × List Bool → List Bool),
        Nonempty (Cslib.Complexity.FiniteAlphabetTM2ComputableInPolyTime encodePair id run) ∧
        ∀ I : Instance,
          (∀ s : Fin (P.eval (encode I).length) → Bool,
            Feasible I (decode I (run (encode I, seedWord s)))) ∧
          successProbability I P run σ ≥
            1 - Real.rpow (I.clients.card + I.candidates.card + 2 : ℝ) (-a) ∧
          expectedCost I P run ≤ (2 - σ) * optimum I

end Cslib.ComputerScience.RandomizedMetricKMedian
