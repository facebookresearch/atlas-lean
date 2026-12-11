/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.OSSS
public import Mathlib.InformationTheory.Hamming

/-!
# Simulating a local decoder for an encoded truth table

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.4, Lemma 24.4.6, pp. 473–474.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace Cslib.CodingTheory.LocalDecodingTruthTable

open StatMech.OSSS Finset

variable {J I R : Type*}

/-- **Query trace.** For a Boolean word $w$ on $J$ and an adaptive decision tree $T$, record the
queried coordinates in order on the branch selected by $w$. Repeated queries are counted again.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.4, proof of Lemma 24.4.6, pp. 473–474. The simulation computes
an answer at each queried coordinate; the ordered trace with repeated visits counted is defined
here. -/
def trace (w : J → Bool) : DecisionTree J → List J
  | .leaf _ => []
  | .node i yes no => i :: (if w i then trace w yes else trace w no)

/-- **Query depth.** The largest number of queries on any root-to-leaf branch of $T$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.4, Lemma 24.4.6, pp. 473–474 (query budget). -/
def depth : DecisionTree J → ℕ
  | .leaf _ => 0
  | .node _ yes no => max (depth yes) (depth no) + 1

/-- **Costed simulation.** Given a procedure $A$ returning an answer bit and a natural-number
cost at each coordinate, traverse $T$ using those computed bits. Return the output bit and the
sum of the costs of the calls plus one step for each node and the final leaf visited.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.4, proof of Lemma 24.4.6, p. 474. It substitutes a computation
for each oracle query; the node, leaf and supplied answer costs are part of this finite tree
model. -/
def simulate (A : J → Bool × ℕ) : DecisionTree J → Bool × ℕ
  | .leaf b => (b, 1)
  | .node i yes no =>
    let ans := A i
    let rest := if ans.1 then simulate A yes else simulate A no
    (rest.1, 1 + ans.2 + rest.2)

/-- **Exact simulation on each branch.** For any adaptive tree $T$ and deterministic procedure
$A$, write $w$ for its answer table and $L$ for the query trace. The simulated bit equals the
oracle evaluation on $w$. There are $|L|$ calls, at most the depth of $T$, and the total charge
is $1+|L|+\sum_{i\in L}\operatorname{cost}(A(i))$, summing with multiplicity.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.4, Lemma 24.4.6, pp. 473–474. The source argues that local
decoding remains polynomial-time after query substitution. The exact branch charge, counting
repeated calls and visited nodes, is proved here.
-/
theorem simulate_spec (A : J → Bool × ℕ) (T : DecisionTree J) :
    let w := fun i ↦ (A i).1
    let L := trace w T
    (simulate A T).1 = T.eval w ∧ L.length ≤ depth T ∧
      (simulate A T).2 = 1 + L.length + (L.map fun i ↦ (A i).2).sum := by
  induction T with
  | leaf b => simp [simulate, DecisionTree.eval, trace, depth]
  | node i yes no hy hn =>
    dsimp only at hy hn ⊢
    cases h : (A i).1 <;>
      simp only [simulate, DecisionTree.eval, trace, depth, h, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.map_cons, List.sum_cons] <;>
      exact ⟨by tauto, by omega, by omega⟩

private lemma sum_cost_le (A : J → Bool × ℕ) {K : ℕ} (h : ∀ i, (A i).2 ≤ K) (L : List J) :
    (L.map fun i ↦ (A i).2).sum ≤ L.length * K := by
  induction L with
  | nil => simp
  | cons i L ih => simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (h i) ih

/-- **Worst-input recovery from an approximate truth table.** Let $E$ encode Boolean functions
on inputs $I$ as Boolean words on a finite coordinate set $J$. For each input and seed in a
finite set $R$, a decoder tree has depth at most $q$. Assume that for every table $f$ and
received word differing from $E(f)$ on at most one tenth of $J$, the trees recover $f(i)$ on
at least two thirds of the seeds for each $i$. Let $A$ have deterministic answer bits with
this accuracy for the particular $f$ and cost at most $K$ per call. For each requested input,
the simulation succeeds on at least two thirds of the seeds and costs at most $1+q(K+1)$
steps for every seed. The probability interpretation uses nonempty uniform seed and coordinate
sets; the count inequalities themselves require no division.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §24.4, Lemma 24.4.6, pp. 473–474. With a polylogarithmic local
decoder and at most one tenth error in the encoded truth table, the source obtains success at
least two thirds on each input. Here a finite seed count and the bound 1+q(K+1) are proved for
the supplied cost model. -/
theorem worst_input_recovery [Fintype J] [Fintype R] (E : (I → Bool) → J → Bool)
    (T : I → R → DecisionTree J) {q K : ℕ} (hq : ∀ i r, depth (T i r) ≤ q)
    (hlocal : ∀ f w, 10 * hammingDist w (E f) ≤ Fintype.card J → ∀ i,
      2 * Fintype.card R ≤ 3 * #{r | (T i r).eval w = f i})
    (f : I → Bool) (A : J → Bool × ℕ) (hA : ∀ j, (A j).2 ≤ K)
    (happrox : 10 * #{j | (A j).1 ≠ E f j} ≤ Fintype.card J) (i : I) :
    2 * Fintype.card R ≤ 3 * #{r | (simulate A (T i r)).1 = f i} ∧
      ∀ r, (simulate A (T i r)).2 ≤ 1 + q * (K + 1) := by
  let w := fun j ↦ (A j).1
  have hout r : (simulate A (T i r)).1 = (T i r).eval w := (simulate_spec ..).1
  refine ⟨by simpa only [hout] using hlocal f w happrox i, fun r ↦ ?_⟩
  obtain ⟨_, hlen, hcost⟩ := simulate_spec A (T i r)
  rw [hcost]
  let L := trace w (T i r)
  calc
    _ ≤ 1 + L.length + L.length * K := Nat.add_le_add_left (sum_cost_le A hA L) _
    _ = 1 + L.length * (K + 1) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (hlen.trans (hq i r))) _

end Cslib.CodingTheory.LocalDecodingTruthTable
