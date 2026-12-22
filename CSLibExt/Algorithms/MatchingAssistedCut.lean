/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-!
# Conditional-expectation cuts with matching orientations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Algorithms 3.16–3.17, pp. 60–61. Vadhan derandomizes the independent vertex-bit
construction for ordinary unweighted MaxCut. The paired orientation scheme, weighted certificate
and its implementation details are local extensions.
-/

@[expose] public section
open Finset

namespace MatchingAssistedCut

variable {n : ℕ} {I : Type*}
local notation "Bits" n => Fin n → Bool

/-- **Edges on disjoint orientation blocks.** The vertices of pair `j` are `(j,false)` and
`(j,true)`; a singleton group leaves one position unused. Each edge has two different vertices,
listed in nondecreasing block order, and a rational weight. In a simple graph each edge occurs
once. Edges internal to distinct blocks form the supplied matching; parallel indexed edges
are also allowed and their weights are counted separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, pp. 60–61, uses an unweighted loopless graph. The paired representation and rational
weights are specified here. -/
structure Edge (n : ℕ) where
  u : Fin n × Bool
  v : Fin n × Bool
  sorted : u.1 ≤ v.1
  distinct : u ≠ v
  weight : ℚ

/-- **Colors produced by block orientations.** XOR the orientation at the block with the
vertex's slot bit. Thus the two members of every pair are opposite on every orientation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Algorithm 3.16, p. 60, uses one independent bit per vertex. Here a single bit couples the
two slots of a supplied block. -/
def color (r : Bits n) (v : Fin n × Bool) := xor (r v.1) v.2

/-- **Contribution with given endpoint orientations.** Weight counts if and only if the two
slot colors differ. The two arguments are block orientations, not final vertex colors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, p. 60, defines crossing edges. The weighted slot convention here implements that
predicate on paired vertices. -/
def Edge.pay (e : Edge n) (a b : Bool) : ℚ :=
  if xor a e.u.2 = xor b e.v.2 then 0 else e.weight

private theorem opposite (e : Edge n) (a b : Bool) :
    e.pay a b + e.pay a (!b) = e.weight := by
  cases a <;> cases b <;> cases h : e.u.2 <;> cases h' : e.v.2 <;> simp [Edge.pay, h, h']

private theorem inside (e : Edge n) (h : e.u.1 = e.v.1) (a : Bool) : e.pay a a = e.weight := by
  have hp : e.u.2 ≠ e.v.2 := fun he => e.distinct (Prod.ext h he)
  cases a <;> cases hb : e.u.2 <;> cases hc : e.v.2 <;> simp_all [Edge.pay]

/-- **Exact prefix potential per edge.** After the blocks with indices below `k` have been
oriented according to `r`, an internal edge always contributes its full weight; a cross-block
edge contributes its actual weight if closed and half its weight otherwise. Placeholder bits
at undecided indices do not select a branch of the computation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Eq. (3.2), p. 61, counts fixed cuts and half of undecided edges. Internal paired edges
and weights are treated separately in this potential. -/
def Edge.potential (e : Edge n) (k : ℕ) (r : Bits n) : ℚ :=
  if e.u.1 = e.v.1 then e.weight else
  if e.v.1.val < k then e.pay (r e.u.1) (r e.v.1) else e.weight / 2

/-- **Local orientation score.** At block `i` only cross-block edges whose later endpoint
lies in `i` have become newly determined. On such an edge score `b` by its actual contribution
under candidate orientation `b`; all other edges give zero for this comparison.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Algorithm 3.17, p. 61, compares earlier neighbors of one vertex. This weighted score
compares newly closed edges of a whole orientation block. -/
def Edge.gain (e : Edge n) (i : Fin n) (r : Bits n) (b : Bool) : ℚ :=
  if e.u.1 ≠ e.v.1 ∧ e.v.1 = i then e.pay (r e.u.1) b else 0

private theorem update_edge (e : Edge n) (i : Fin n) (r : Bits n) (b : Bool) :
    2 * (e.potential (i.val + 1) (Function.update r i b) - e.potential i.val r) =
      e.gain i r b - e.gain i r (!b) := by
  by_cases h : e.u.1 = e.v.1
  · simp [Edge.potential, Edge.gain, h]
  by_cases he : e.v.1 = i
  · have hne : e.u.1 ≠ i := he ▸ h
    simp [Edge.potential, Edge.gain, he, hne]
    linarith [opposite e (r e.u.1) b]
  have hv : e.v.1.val ≠ i.val := fun H => he (Fin.ext H)
  by_cases hlt : e.v.1.val < i.val
  · have hlow : e.u.1 ≠ i := ne_of_lt (lt_of_le_of_lt e.sorted hlt)
    simp [Edge.potential, Edge.gain, h, he, hlt, Nat.lt_succ_of_lt hlt,
      Function.update_of_ne hlow]
  · simp [Edge.potential, Edge.gain, h, he, hlt, show ¬e.v.1.val < i.val + 1 by omega]

/-- **Orient the first `k≤n` blocks.** Starting from all false placeholders, apply a supplied
comparison rule at each index in order, overwriting only that block. The rule sees the current
partial assignment; the exact greedy rule below uses only earlier bits in its local scores.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Algorithm 3.17, p. 61, fixes one vertex per step. This executable sweep fixes one block
and also permits imperfect comparisons. -/
def orient (choose : Fin n → (Bits n) → Bool) : (k : ℕ) → k ≤ n → Bits n
  | 0, _ => fun _ => false
  | k + 1, h =>
    let old := orient choose k (by omega)
    let i : Fin n := ⟨k, h⟩
    Function.update old i (choose i old)

/-- **Greedy orientation with deterministic ties.** Scan all indexed edges to evaluate each
candidate's local score, and take true only if its score is strictly larger. In particular ties
go to false. This implementation does not claim linear-time preprocessing or adjacency access.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Algorithm 3.17, p. 61, compares cuts to decided neighbors. The blockwise weighted
implementation here uses rational comparisons. -/
def greedy [Fintype I] (E : I → Edge n) (i : Fin n) (r : Bits n) : Bool :=
  decide ((∑ e, (E e).gain i r false) < ∑ e, (E e).gain i r true)

/-- **Expected cut weight over fair orientations of the last `k` blocks.** The argument `k` is
the number of unfixed blocks. With `k = 0` the value is the cut weight of the coloring given by
`r`. With `k+1` it is the average of the two values at `k` obtained after setting the bit of
block `n-(k+1)` of `r` to false and to true. So the values of `r` at blocks `n-k, …, n-1` are
overwritten before the cut is evaluated.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Eq. (3.2), p. 61, gives the single-vertex conditional mean. Here the reference experiment
samples block orientations, not the two vertices independently. -/
def fair [Fintype I] (E : I → Edge n) : (k : ℕ) → k ≤ n → (Bits n) → ℚ
  | 0, _, r => ∑ e, if color r (E e).u = color r (E e).v then 0 else (E e).weight
  | k + 1, hk, r =>
    let i : Fin n := ⟨n - (k + 1), by omega⟩
    (fair E k (by omega) (Function.update r i false) +
      fair E k (by omega) (Function.update r i true)) / 2

private theorem final_edge (e : Edge n) (r : Bits n) : e.potential n r =
    if color r e.u = color r e.v then 0 else e.weight := by
  change _ = e.pay (r e.u.1) (r e.v.1)
  by_cases h : e.u.1 = e.v.1
  · rw [h, inside e h]; simp [Edge.potential, h]
  · simp [Edge.potential, h, e.v.1.isLt]

private theorem update_sum [Fintype I] (E : I → Edge n) (i : Fin n) (r : Bits n) (b : Bool) :
    2 * ((∑ e, (E e).potential (i.val + 1) (Function.update r i b)) -
      ∑ e, (E e).potential i.val r) = (∑ e, (E e).gain i r b) - ∑ e, (E e).gain i r (!b) := by
  simp only [← sum_sub_distrib, mul_sum, update_edge]

/-- **Exact conditional score.** For each fixed prefix of `n-k` blocks, the sum of the edge
potentials is the exact expected cut weight over the remaining `k` fair block choices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Eq. (3.2), p. 61, gives the conditional mean for independent vertices. This equality is
for the matching-assisted reference distribution. -/
theorem fair_spec [Fintype I] (E : I → Edge n) (k : ℕ) (hk : k ≤ n) (r : Bits n) :
    fair E k hk r = ∑ e, (E e).potential (n - k) r := by
  induction k generalizing r with
  | zero => simp [fair, final_edge]
  | succ k ih =>
    let i : Fin n := ⟨n - (k + 1), by omega⟩
    have hnext : i.val + 1 = n - k := by dsimp [i]; omega
    have hu := update_sum E i r true
    have hv := update_sum E i r false
    simp only [Bool.not_true, Bool.not_false, hnext] at hu hv
    simp only [fair, ih]
    change ((∑ e, (E e).potential (n - k) (Function.update r i false)) + _) / 2 = _
    change _ = ∑ e, (E e).potential i.val r
    linarith

private theorem start (e : Edge n) (r : Bits n) : 2 * e.potential 0 r =
    e.weight + (if e.u.1 = e.v.1 then e.weight else 0) := by
  by_cases h : e.u.1 = e.v.1 <;> simp [Edge.potential, h] <;> ring

/-- **Certificate with accumulated comparison loss.** At each block suppose the rejected
orientation's local score exceeds the chosen one's by at most `2*η(i)`, for every current
assignment. Write `W` for the total weight and `M` for the total weight of internal edges
(edges joining the two slots of one block). Then the weight of the final cut is at least
`(W + M)/2 - ∑ i, η i`. This covers arbitrary approximate or nonmonotone decisions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Algorithm 3.17, p. 61, makes exact single-vertex comparisons. This weighted blockwise
loss certificate is proved here. -/
theorem certificate [Fintype I] (E : I → Edge n) (choose : Fin n → (Bits n) → Bool)
    (η : Fin n → ℚ) (h : ∀ i r, (∑ e, (E e).gain i r (!(choose i r))) ≤
      (∑ e, (E e).gain i r (choose i r)) + 2 * η i) :
    let r := orient choose n le_rfl
    (∑ e, (E e).weight) + (∑ e, if (E e).u.1 = (E e).v.1 then (E e).weight else 0) ≤
      2 * (∑ e, if color r (E e).u = color r (E e).v then 0 else (E e).weight) + 2 * ∑ i, η i := by
  let initial := ∑ e, (E e).potential 0 (fun _ => false)
  have inv (k : ℕ) (hk : k ≤ n) : initial ≤ (∑ e, (E e).potential k (orient choose k hk)) +
      ∑ j : Fin k, η ⟨j, by omega⟩ := by
    induction k with
    | zero => simp [initial, orient]
    | succ k ih =>
      let i : Fin n := ⟨k, hk⟩
      let r := orient choose k (by omega)
      have ha := update_sum E i r (choose i r)
      have hb := h i r
      have hc := ih (by omega)
      rw [Fin.sum_univ_castSucc]
      change initial ≤ (∑ e, (E e).potential (i.val + 1) (Function.update r i (choose i r))) +
        ((∑ j : Fin k, η ⟨j, by omega⟩) + η i)
      change initial ≤ (∑ e, (E e).potential i.val r) + _ at hc
      linarith
  have hlast := inv n le_rfl
  have hstart : 2 * initial = (∑ e, (E e).weight) +
      ∑ e, if (E e).u.1 = (E e).v.1 then (E e).weight else 0 := by
    simp only [initial, mul_sum, start, sum_add_distrib]
  simp only [final_edge] at hlast
  dsimp only
  linarith

/-- **Matching-assisted greedy MaxCut.** Orienting blocks in index order by the actual
weighted comparison `greedy` returns a coloring with cut weight at least half the sum of all
edge weights plus half the weight of the paired internal edges. In a simple graph represented
with one block per supplied matched pair and one per singleton, the internal edges are exactly
the matching. Isolated slots, parallel indexed edges and rational weights are permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Algorithm 3.17, pp. 60–61, gives half the edge count with one vertex per decision. This
weighted matching bonus and the returned orientations are proved here. -/
theorem greedy_cut [Fintype I] (E : I → Edge n) :
    let r := orient (greedy E) n le_rfl
    (∑ e, (E e).weight) + (∑ e, if (E e).u.1 = (E e).v.1 then (E e).weight else 0) ≤
      2 * ∑ e, if color r (E e).u = color r (E e).v then 0 else (E e).weight := by
  have h (i r) : (∑ e, (E e).gain i r (!(greedy E i r))) ≤ ∑ e, (E e).gain i r (greedy E i r) := by
    by_cases he : (∑ e, (E e).gain i r false) < ∑ e, (E e).gain i r true
    · simp [greedy, he, he.le]
    · simp [greedy, he, le_of_not_gt he]
  simpa using certificate E (greedy E) (fun _ => 0) (by simpa using h)

end MatchingAssistedCut
