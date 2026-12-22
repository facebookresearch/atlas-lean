/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Reconstructing a message from binary distance decisions

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.1, Problem 23.1.1, p. 434, defines NCP over a field; §23.7, Exercise 23.2, p. 447, asks for
polynomial-time equivalence of decision and witness search. Here binary suffix queries recover a
witness with an exact call count, not a full machine-time theorem. -/

@[expose] public section
namespace Cslib.CodingTheory.NearestCodewordWitness

open LinearCode
local notation "𝔹" => ZMod 2
local notation "Word(" n ")" => Fin n → ZMod 2
local notation "Gen(" k "," n ")" => Matrix (Fin k) (Fin n) (ZMod 2)

/-- **Feasibility at a prescribed radius.** Given a binary generator with $k$ rows and $n$
columns, a received word $v$ and a natural radius $t$, feasibility means that some length-$k$
message has an encoding at Hamming distance at most $t$ from $v$. Rows may be dependent.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.1, Problem 23.1.1, p. 434: decide whether some field message x has Δ(v,xG)≤t. Here
feasibility is that same inclusive test for binary messages and an arbitrary generator matrix,
including dependent rows. -/
def Feasible {n k : ℕ} (G : Gen(k,n)) (v : Word(n)) (t : ℕ) : Prop :=
  ∃ x : Word(k), hammingDist v (encode G x) ≤ t


private def rest {n k : ℕ} (G : Gen(k + 1,n)) : Gen(k,n) := fun i ↦ G i.succ

private lemma split_dist {n k : ℕ} (G : Gen(k + 1,n)) (v : Word(n)) (b : 𝔹) (x : Word(k)) :
    hammingDist v (encode G (Fin.cons b x)) = hammingDist (v - b • G 0) (encode (rest G) x) := by
  have he : encode G (Fin.cons b x) = b • G 0 + encode (rest G) x := by
    simp only [encode, Matrix.vecMul_eq_sum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rfl
  rw [he, hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]
  congr 1; abel

/-- **Residual decision queries for a witness.** With $k$ binary generator rows, an $n$-bit
received word, and radius $t$, ask a Boolean decision oracle about the suffix of rows. Keep
the current message bit zero on a yes answer; otherwise take one and subtract the current row
from the target. After the final row, return the selected bits and the list of oracle answers.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.2, p. 447, asks how to find a feasible message using NCP decisions. Here a
binary residual search queries ordinary suffix instances, tries zero first, and subtracts the
current row when taking one. -/
def descend {n : ℕ} (ask : (h : ℕ) → Gen(h,n) → Word(n) → ℕ → Bool) (t : ℕ) :
    (k : ℕ) → Gen(k,n) → Word(n) → (Word(k)) × List Bool
  | 0, _, _ => (Fin.elim0, [])
  | k+1, G, v =>
    let answer := ask k (fun i ↦ G i.succ) v t
    let b : 𝔹 := if answer then 0 else 1
    let (x, trace) := descend ask t k (fun i ↦ G i.succ) (v - b • G 0)
    (Fin.cons b x, answer :: trace)

private theorem descend_correct {n : ℕ} (ask : (h : ℕ) → Gen(h,n) → Word(n) → ℕ → Bool) (t : ℕ)
    (ok : ∀ h G v, ask h G v t = true ↔ Feasible G v t) (k : ℕ) (G : Gen(k,n)) (v : Word(n))
    (h : Feasible G v t) : hammingDist v (encode G (descend ask t k G v).1) ≤ t := by
  induction k generalizing v with
  | zero => obtain ⟨x,hx⟩ := h; simpa only [Subsingleton.elim (descend ask t 0 G v).1 x] using hx
  | succ k ih =>
    let b : 𝔹 := if ask k (fun i ↦ G i.succ) v t then 0 else 1
    have hf : Feasible (rest G) (v - b • G 0) t := by
      by_cases ha : ask k (fun i ↦ G i.succ) v t = true
      · simpa [b, ha] using (ok k (rest G) v).mp ha
      · have hno : ¬Feasible (rest G) v t := fun hh ↦ ha ((ok k (rest G) v).mpr hh)
        obtain ⟨x,hx⟩ := h
        have hh := split_dist G v (x 0) (Fin.tail x)
        rw [Fin.cons_self_tail] at hh
        have hx0 : x 0 = 0 ∨ x 0 = 1 := by
          have H : ∀ a : 𝔹, a = 0 ∨ a = 1 := by decide
          exact H _
        rcases hx0 with hz | ho
        · exact False.elim (hno ⟨Fin.tail x, by simpa [hh, hz] using hx⟩)
        · exact ⟨Fin.tail x, by simpa [hh, ho, b, ha] using hx⟩
    change hammingDist v (encode G (Fin.cons b
      (descend ask t k (fun i ↦ G i.succ) (v - b • G 0)).1)) ≤ t
    rw [split_dist]; exact ih (rest G) _ hf

/-- **Validated binary message search.** For a binary generator matrix, a received word and a
radius, construct a candidate by residual queries. Return it only if its encoded word satisfies
the distance bound. Keep the transcript on rejection as well as on success.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.2, p. 447, asks for search and its converse. Here the returned binary
candidate is validated against the actual encoding distance, and the sequence of answers is
retained even on rejection. -/
def search {n k : ℕ} (ask : (h : ℕ) → Gen(h,n) → Word(n) → ℕ → Bool)
    (G : Gen(k,n)) (v : Word(n)) (t : ℕ) :
    Option (Word(k)) × List Bool :=
  let (x, trace) := descend ask t k G v
  (if hammingDist v (encode G x) ≤ t then some x else none, trace)

/-- **Decision-to-search reduction with a query count.** For every binary $k$-row generator,
target word and radius $t$, the search records exactly $k$ oracle answers, and every message it
returns has an encoding at Hamming distance at most $t$ from the target, whatever the oracle
answers. If the oracle decides feasibility correctly on every instance at radius $t$ (for every
row count, every binary generator matrix and every target word), then the search returns a
message exactly when the instance is feasible. No uniqueness or full-rank assumption is needed.
The converse direction of the exercise, from a search procedure to a decision procedure, is not
formalized here.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§23.7, Exercise 23.2, p. 447, asks for a polynomial-time equivalence of decision and search; the
success criterion under a correct oracle is the decision-to-search direction of that exercise,
stated here for exact oracle answers without a running-time bound. The exact count of $k$
decisions and the validation of the returned witness are derived here; only decision calls are
costed. -/
theorem search_spec {n k : ℕ} (ask : (h : ℕ) → Gen(h,n) → Word(n) → ℕ → Bool)
    (G : Gen(k,n)) (v : Word(n)) (t : ℕ) :
    (search ask G v t).2.length = k ∧
    (∀ x, (search ask G v t).1 = some x → hammingDist v (encode G x) ≤ t) ∧
    ((∀ h H u, ask h H u t = true ↔ Feasible H u t) →
      ((search ask G v t).1.isSome = true ↔ Feasible G v t)) := by
  have len {j : ℕ} (H : Gen(j,n)) (u : Word(n)) : (descend ask t j H u).2.length = j := by
    induction j generalizing u with
    | zero => rfl
    | succ j ih => exact congrArg Nat.succ (ih _ _)
  let x := (descend ask t k G v).1
  refine ⟨len G v, ?_, ?_⟩
  · intro y hy; by_cases hx : hammingDist v (encode G x) ≤ t
    · have he : x = y := by simpa [search, x, hx] using hy
      simpa [← he] using hx
    · change (if hammingDist v (encode G x) ≤ t then some x else none) = some y at hy
      simp [hx] at hy
  · intro ok
    change (if hammingDist v (encode G x) ≤ t then some x else none).isSome = true ↔ _
    by_cases hx : hammingDist v (encode G x) ≤ t
    · exact ⟨fun _ ↦ ⟨x, hx⟩, fun _ ↦ by simp [hx]⟩
    · simp only [ite_eq_right hx, Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun hf ↦ hx (descend_correct ask t ok k G v hf)

end Cslib.CodingTheory.NearestCodewordWitness
