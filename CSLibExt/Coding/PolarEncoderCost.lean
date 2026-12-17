/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log

/-!
# XOR circuit cost of the basic polar encoder

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.2, Algorithm 16.4.1 and Proposition 16.4.5, p. 321. The book
gives the recursive encoder and an $O(n\log n)$ running-time bound. The exact XOR and
selected-readout counts are obtained here for the instrumented transform, not for the
evaluator’s running time.
-/

public section

namespace Cslib.CodingTheory.PolarEncoder

private def countedMap {α β : Type*} (f : α → β) : List α → List β × ℕ
  | [] => ([], 0)
  | x :: xs => let (ys, cost) := countedMap f xs; (f x :: ys, cost + 1)

private theorem countedMap_spec {α β : Type*} (f : α → β) (xs : List α) :
    countedMap f xs = (xs.map f, xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [countedMap, ih]

private def xorLayer {n : ℕ} (u v : Vector Bool n) : Vector Bool n × ℕ :=
  let r := countedMap (fun p : Bool × Bool ↦ p.1 ^^ p.2) (u.zip v).toList
  (⟨r.1.toArray, by simp [r, countedMap_spec]⟩, r.2)

private theorem xorLayer_cost {n : ℕ} (u v : Vector Bool n) : (xorLayer u v).2 = n := by
  simp [xorLayer, countedMap_spec]

/-- **Counted polar butterfly.** For length $2^t$, return the transformed word and the number of
binary XOR gates used. A one-bit input is unchanged. Split a longer word as $(U,V)$, XOR the
halves coordinatewise, and concatenate the recursive outputs on $U\oplus V$ and $V$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.2, Algorithm 16.4.1, p. 321, for the recursive bit
transform; the instrumented XOR count is part of this implementation. -/
def butterfly : (t : ℕ) → Vector Bool (2 ^ t) → Vector Bool (2 ^ t) × ℕ
  | 0, x => (x, 0)
  | t + 1, x =>
    let halves : Vector Bool (2 ^ t + 2 ^ t) := x.cast (by rw [pow_succ, Nat.mul_two])
    let u : Vector Bool (2 ^ t) := (halves.take (2 ^ t)).cast (by simp)
    let v : Vector Bool (2 ^ t) := (halves.drop (2 ^ t)).cast (by simp)
    let uv := xorLayer u v
    let left := butterfly t uv.1
    let right := butterfly t v
    ((left.1 ++ right.1).cast (by rw [pow_succ, Nat.mul_two]), uv.2 + left.2 + right.2)

/-- **Exact XOR count.** The full transform uses $t2^t/2$ bitwise XOR gates, including zero
for $t=0$. The count is independent of the input word.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.2, Proposition 16.4.5, p. 321, for the asymptotic bound; the
exact XOR count is proved here. -/
theorem twice_butterfly_cost (t : ℕ) (x : Vector Bool (2 ^ t)) :
    2 * (butterfly t x).2 = t * 2 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [butterfly, Nat.mul_add, xorLayer_cost, ih, pow_succ]; ring

/-- **Basic polar encoder with given retained set.** Read the output positions in $S$ from the
butterfly in increasing order. The second component counts XOR gates plus retained bit readouts;
the choice of $S$ is not part of the encoder.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.2, Algorithm 16.4.1, p. 321, for selecting the supplied
indices after the transform. The readout counter is this implementation’s. -/
def encode {t : ℕ} (S : Finset (Fin (2 ^ t))) (x : Vector Bool (2 ^ t)) : List Bool × ℕ :=
  let r := butterfly t x
  let out := countedMap (fun i : Fin (2 ^ t) ↦ r.1[i]) (S.sort (· ≤ ·))
  (out.1, r.2 + out.2)

/-- **Selected bits and circuit cost.** For $n=2^t$ the encoder reads precisely the requested
positions, and twice its XOR-plus-readout count is $nt+2|S|$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.2, Algorithm 16.4.1 and Proposition 16.4.5, p. 321, for the
selected bits and asymptotic time bound. The exact circuit count is proved here. -/
theorem encode_spec {t : ℕ} (S : Finset (Fin (2 ^ t))) (x : Vector Bool (2 ^ t)) :
    (encode S x).1 = (S.sort (· ≤ ·)).map (fun i ↦ (butterfly t x).1[i]) ∧
      2 * (encode S x).2 = t * 2 ^ t + 2 * S.card := by
  simp [encode, countedMap_spec, Nat.mul_add, twice_butterfly_cost]

/-- **Quasilinear encoder circuit cost.** Along all dyadic blocklengths $n=2^t$, the number
of XOR gates plus selected readouts is $O(n\log_2 n)$ for arbitrary inputs and retained sets.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §16.4.2, Proposition 16.4.5, p. 321. This version counts XOR gates
and retained bit readouts; it does not bound the Lean evaluator’s runtime. -/
theorem encode_cost_isBigO (S : ∀ t : ℕ, Finset (Fin (2 ^ t))) (x : ∀ t : ℕ, Vector Bool (2 ^ t)) :
    (fun t ↦ ((encode (S t) (x t)).2 : ℝ)) =O[Filter.atTop]
      (fun t : ℕ ↦ (((2 ^ t : ℕ) * Nat.log2 (2 ^ t) : ℕ) : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  rw [Real.norm_natCast, Real.norm_natCast, Nat.log2_two_pow]
  have hc : (S t).card ≤ 2 ^ t := by simpa using (S t).card_le_univ
  have hn : 2 ^ t ≤ 2 ^ t * t := Nat.le_mul_of_pos_right _ ht
  have h := (encode_spec (S t) (x t)).2
  rw [Nat.mul_comm t] at h
  exact_mod_cast (show (encode (S t) (x t)).2 ≤ 2 * (2 ^ t * t) by omega)

end Cslib.CodingTheory.PolarEncoder
