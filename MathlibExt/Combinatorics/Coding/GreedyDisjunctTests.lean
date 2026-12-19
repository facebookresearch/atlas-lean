/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Deterministic group tests from greedy weighted symbol choices

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §22.7, Exercise 22.6, p. 429, asks for a deterministic
polynomial-time construction with asymptotically few disjunct rows. Here a greedy
weighted-symbol construction is given with explicit finite row and score-entry counts, not a
full bit-time bound.
-/

public section

namespace GroupTesting.GreedyDisjunct

open Finset

private def atCol {n q : ℕ} [NeZero q] (v : Vector (Fin q) n) (i : ℕ) : Fin q :=
  if h : i < n then v[i] else 0

private lemma at_push {n q : ℕ} [NeZero q] (v : Vector (Fin q) n) (a : Fin q) {i : ℕ}
    (hi : i < n) : atCol (v.push a) i = atCol v i := by
  simp [atCol, hi, hi.trans (Nat.lt_succ_self _)]

private def load {q : ℕ} (w : ℕ → ℕ → ℕ) (j : ℕ) (r : ℕ → Fin q) (a : Fin q) :=
  ∑ i ∈ range j, if r i = a then w i j else 0

private def best {q : ℕ} [NeZero q] (f : Fin q → ℕ) : Fin q :=
  let scores := Vector.ofFn f
  ((List.finRange q).argmin scores.get).getD 0

private lemma best_le {q : ℕ} [NeZero q] (f : Fin q → ℕ) (a : Fin q) : f (best f) ≤ f a := by
  have he : (Vector.ofFn f).get = f := by funext i; exact Vector.getElem_ofFn i.isLt
  simp only [best, he]
  cases h : (List.finRange q).argmin f with
  | none => have hn := List.argmin_eq_none.mp h; simpa [hn] using List.mem_finRange a
  | some b => exact List.le_of_mem_argmin (List.mem_finRange a) h

private lemma average {q : ℕ} [NeZero q] (w : ℕ → ℕ → ℕ) (j : ℕ) (r : ℕ → Fin q) :
    q * load w j r (best (load w j r)) ≤ ∑ i ∈ range j, w i j := by
  have h := sum_le_sum (s := univ) (fun a _ ↦ best_le (load w j r) a)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply h.trans_eq
  unfold load; rw [sum_comm]; simp

private def fillRun (q : ℕ) [NeZero q] (w : ℕ → ℕ → ℕ) : (n : ℕ) → Vector (Fin q) n × ℕ
  | 0 => ⟨#v[], 0⟩
  | n + 1 => let (v, cost) := fillRun q w n
           (v.push (best (load w n (atCol v))), cost + q * n)

private abbrev fillRow (q : ℕ) [NeZero q] (w : ℕ → ℕ → ℕ) (N : ℕ) := (fillRun q w N).1

private lemma prefix_load {q : ℕ} [NeZero q] (w : ℕ → ℕ → ℕ) (n : ℕ) {j : ℕ} (hj : j < n) :
    let r := atCol (fillRow q w n)
    q * load w j r (r j) ≤ ∑ i ∈ range j, w i j := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro r
    let v := fillRow q w n
    let a := best (load w n (atCol v))
    have hold (i : ℕ) (hi : i < n) : r i = atCol v i := at_push v a hi
    have hl (x) : load w j r x = load w j (atCol v) x := by
      unfold load; apply sum_congr rfl; intro i hi; rw [hold i (by have := mem_range.mp hi; omega)]
    rw [hl]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · rw [hold _ h]; exact ih h
    · have hend : r j = a := by change atCol (v.push a) j = a; simp [atCol]
      rw [hend]; exact average _ _ _

private def weight {N q : ℕ} [NeZero q] (T : List (Vector (Fin q) N)) (i j : ℕ) :=
  2 ^ T.countP (fun v ↦ decide (atCol v i = atCol v j))

/-- **Symbol table with a score-entry counter.**
For $N$ columns, $q>0$ symbols and $s$ greedy coordinates, return the symbol rows and charge
one per earlier-column position scanned in each candidate score. All $q$ candidate scores
are tabulated before taking their minimum. The counter is not a machine running time.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.6, p. 429, asks for a deterministic
construction. The scan of every candidate symbol and the count of earlier-column score entries
are defined here, not a time bound from the exercise. -/
def run (N q : ℕ) [NeZero q] : ℕ → List (Vector (Fin q) N) × ℕ
  | 0 => ([], 0)
  | s + 1 => let (T, cost) := run N q s
           let (v, next) := fillRun q (weight T) N
           (v :: T, cost + next)

/-- **Greedy symbol table.**
For $N$ columns and nonzero alphabet size $q$, construct $s$ coordinates. In each coordinate
visit columns in increasing order, choosing the earliest minimum-score symbol. A collision
with an earlier column costs $2^h$ where $h$ is the number of agreements already recorded.
The most recently produced coordinate is stored first; the row order is immaterial to testing.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.6, p. 429, asks for a deterministic disjunct
matrix and hints at Exercise 4.8. Here symbols are chosen by minimizing a specified exponential
collision score with deterministic tie breaking. -/
def table (N q : ℕ) [NeZero q] (s : ℕ) := (run N q s).1

private lemma table_succ (N q s : ℕ) [NeZero q] : table N q (s + 1) =
    fillRow q (weight (table N q s)) N :: table N q s := rfl

private def potential {N q : ℕ} [NeZero q] (T : List (Vector (Fin q) N)) :=
  ∑ j ∈ range N, ∑ i ∈ range j, weight T i j

private lemma budget_step (N q s : ℕ) [NeZero q] :
    q * potential (table N q (s + 1)) ≤ (q + 1) * potential (table N q s) := by
  let T := table N q s
  let v := fillRow q (weight T) N
  have ht (i j : ℕ) : weight (v :: T) i j = weight T i j +
      (if atCol v i = atCol v j then weight T i j else 0) := by
    by_cases h : atCol v i = atCol v j <;> simp [weight, h, pow_succ, Nat.mul_two]
  change q * potential (v :: T) ≤ _
  have hsum := sum_le_sum (s := range N)
    (fun j hj ↦ prefix_load (q := q) (weight T) N (mem_range.mp hj))
  change (∑ j ∈ range N, q * load (weight T) j (atCol v) (atCol v j)) ≤ potential T at hsum
  rw [← mul_sum] at hsum
  simp only [potential, ht, sum_add_distrib, Nat.mul_add, Nat.add_mul, one_mul]
  exact Nat.add_le_add_left hsum _

private lemma budget (N q s : ℕ) [NeZero q] : (potential (table N q s) : ℝ) ≤
    N ^ 2 * (1 + 1 / (q : ℝ)) ^ s := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  induction s with
  | zero =>
    simp only [table, run, potential, weight, List.countP_nil, pow_zero, sum_const, card_range,
      nsmul_eq_mul, mul_one, Nat.cast_sum]
    calc _ ≤ ∑ _j ∈ range N, (N : ℝ) := sum_le_sum fun j hj ↦ by exact_mod_cast (mem_range.mp hj).le
         _ = _ := by simp; ring
  | succ s ih =>
    have h : (q : ℝ) * (potential (table N q (s + 1)):ℝ) ≤ (q + 1) * (potential (table N q s):ℝ) :=
      by exact_mod_cast budget_step N q s
    apply (mul_le_mul_iff_right₀ hq).mp
    rw [pow_succ _ s]; have he : (q : ℝ) * (1 + 1 / (q : ℝ)) = q + 1 := by field_simp
    nlinarith only [h, mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ q + 1),
      congrArg (fun x : ℝ ↦ (N : ℝ) ^ 2 * (1 + 1 / (q : ℝ)) ^ s * x) he]

private lemma growth {d : ℕ} (hd : 0 < d) : (1 + 1 / (4 * d : ℝ)) ^ (2 * d) ≤ 2 := by
  let h := (1 / (4 * d : ℝ))
  have hpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ : (4 * d : ℝ) * h = 1 := by dsimp [h]; field_simp
  have hn : 0 ≤ h := by dsimp [h]; positivity
  have H (k : ℕ) (hk : k ≤ 2 * d) : (1 + h) ^ k ≤ 1 + 2 * k * h := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hb : (2 * (k : ℝ)) * h ≤ 1 := by
        rw [← h₁]; apply mul_le_mul_of_nonneg_right _ hn; exact_mod_cast (by omega : 2 * k ≤ 4 * d)
      have hs := mul_le_mul_of_nonneg_right (ih (by omega)) (add_nonneg zero_le_one hn)
      rw [pow_succ]; push_cast
      nlinarith only [hs, mul_le_mul_of_nonneg_right hb hn]
  have hh := H (2 * d) le_rfl; push_cast at hh
  change (1 + h) ^ (2 * d) ≤ 2; linarith only [hh, h₁]

private lemma table_length (N q s : ℕ) [NeZero q] : (table N q s).length = s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [table_succ, ih]

/-- **Usable binary test entry.**
An $s$-coordinate greedy table on $N$ columns and $q>0$ symbols supplies one test for each
coordinate-symbol pair $(k,a)$. The test includes column $i$ precisely when its symbol at
coordinate $k$ equals $a$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.4.1, p. 421 (the inner identity code of the Kautz–Singleton
construction) (not read; unverified). -/
def test (N q s : ℕ) [NeZero q] (r : Fin s × Fin q) (i : Fin N) : Bool :=
  decide (atCol ((table N q s)[r.1.val]'(by rw [table_length]; exact r.1.isLt)) i.val = r.2)

/-- **Disjunctness of a finite binary test family.**
For a matrix of tests $M$ on $N$ columns, every target outside a set of at most $d$ competing
columns has a test that includes it and excludes every competitor. The empty competing set is
allowed.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Definition 22.3.3, p. 418 (not read; unverified). -/
abbrev Disjunct {R : Type*} {N : ℕ} (M : R → Fin N → Bool) (d : ℕ) :=
  ∀ i, ∀ S : Finset (Fin N), i ∉ S → S.card ≤ d → ∃ r, M r i = true ∧ ∀ j ∈ S, M r j = false

private lemma weight_le {N q : ℕ} [NeZero q] (T : List (Vector (Fin q) N))
    {i j : ℕ} (hi : i < j) (hj : j < N) : weight T i j ≤ potential T := by
  exact (single_le_sum (f := fun k ↦ weight T k j) (fun _ _ ↦ Nat.zero_le _)
    (mem_range.mpr hi)).trans (single_le_sum (f := fun b ↦ ∑ a ∈ range b, weight T a b)
    (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hj))

private lemma potential_lt (d N : ℕ) [NeZero d] :
    let L := Nat.clog 2 N + 1
    potential (table N (4 * d) (4 * d * L)) < 2 ^ (4 * L) := by
  intro L
  let x := 1 + 1 / (4 * d : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h := budget N (4 * d) (4 * d * L)
  have hg : x ^ (2 * d) ≤ 2 := growth (NeZero.pos d)
  have hfour : x ^ (4 * d) ≤ 4 := by
    rw [show 4 * d = (2 * d) * 2 by ring, pow_mul]
    nlinarith [pow_le_pow_left₀ (pow_nonneg hx _) hg 2]
  have hn : N < 2 ^ L := by
    dsimp [L]; rw [pow_succ]; have := Nat.le_pow_clog (by decide : 1 < 2) N
    have := Nat.two_pow_pos (Nat.clog 2 N); omega
  have hn' : (N : ℝ) < 2 ^ L := by exact_mod_cast hn
  have hh : (N : ℝ) ^ 2 < (4 : ℝ) ^ L := by
    calc _ < ((2 : ℝ) ^ L) ^ 2 := pow_lt_pow_left₀ hn' (by positivity) (by decide)
         _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hb : (potential (table N (4 * d) (4 * d * L)) : ℝ) < (2 : ℝ) ^ (4 * L) := by
    push_cast at h
    change _ ≤ (N : ℝ) ^ 2 * x ^ (4 * d * L) at h
    rw [pow_mul] at h
    calc _ ≤ _ := h
         _ ≤ (N : ℝ) ^ 2 * (4 : ℝ) ^ L := by gcongr
         _ < (4 : ℝ) ^ L * 4 ^ L := by gcongr
         _ = (2 : ℝ) ^ (4 * L) := by rw [← mul_pow, pow_mul]; norm_num
  exact_mod_cast hb

private lemma count_lt (d N : ℕ) [NeZero d] {i j : Fin N} (hne : i ≠ j) :
    let L := Nat.clog 2 N + 1
    let T := table N (4 * d) (4 * d * L)
    T.countP (fun v ↦ decide (atCol v i.val = atCol v j.val)) < 4 * L := by
  intro L T
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  change weight T i.val j.val < _
  apply lt_of_le_of_lt _ (potential_lt d N)
  rcases lt_or_gt_of_ne hne with hi | hi
  · exact weight_le T hi j.isLt
  · rw [show weight T i.val j.val = weight T j.val i.val by simp only [weight, eq_comm]]
    exact weight_le T hi i.isLt

private lemma count_lookup {A : Type*} {s : ℕ} (T : List A) (h : T.length = s) (p : A → Bool) :
    (univ.filter fun k : Fin s ↦ p (T[k.val]'(h ▸ k.isLt)) = true).card = T.countP p := by
  subst s
  simpa only [List.ofFn_getElem] using (List.countP_ofFn (fun k : Fin T.length ↦ T[k.val]) p).symm

/-- **Deterministic disjunct tests at logarithmic coordinate length.**
For $d\ge1$ and $N$ columns, put $L=1+\lceil\log_2 N\rceil$ (with ceiling log zero at $N=0$).
Use $4d$ symbols at $4dL$ greedy coordinates. Their $16d^2L$ binary tests form a $d$-disjunct
matrix. The constructor minimizes symbol scores, not a search over possible defective sets.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §22.7, Exercise 22.6, p. 429, asks for $O(d^2\log N)$ rows for
sufficiently large $N\ge d$. The choices $q=4d$, $s=4d(1+\lceil\log_2 N\rceil)$ and the
resulting exact finite row count are proved here, including the stated zero-size convention. -/
theorem disjunct_tests (d N : ℕ) [NeZero d] :
    let L := Nat.clog 2 N + 1
    let s := 4 * d * L
    Disjunct (test N (4 * d) s) d ∧ Fintype.card (Fin s × Fin (4 * d)) = 16 * d ^ 2 * L := by
  intro L s
  refine ⟨?_, by simp [s]; ring⟩
  let T := table N (4 * d) s
  let key (k : Fin s) (i : Fin N) := atCol (T[k.val]'(by simp [T, table_length])) i.val
  intro i S hnot hcard
  have hc (j : Fin N) (hj : j ∈ S) : (univ.filter fun k ↦ key k i = key k j).card < 4 * L := by
    have he := count_lookup T (table_length N (4 * d) s)
      (fun v ↦ decide (atCol v i.val = atCol v j.val))
    simp only [decide_eq_true_eq] at he
    change (univ.filter _).card < 4 * L
    rw [← show T.countP (fun v ↦ decide (atCol v i.val = atCol v j.val)) =
      (univ.filter fun k ↦ key k i = key k j).card from he.symm]
    exact count_lt d N (fun h ↦ hnot (h ▸ hj))
  let bad (j : Fin N) := univ.filter (fun k ↦ key k i = key k j)
  have hsmall : (S.biUnion bad).card < s := by
    have hb := card_biUnion_le (s := S) (t := bad)
    have hs : ∑ j ∈ S, (bad j).card ≤ ∑ _j ∈ S, (4 * L - 1) :=
      sum_le_sum fun j hj ↦ by have := hc j hj; change _ ≤ _; dsimp [bad]; omega
    have hp : 0 < 4 * L := by dsimp [L]; omega
    have hmul := Nat.mul_le_mul_right (4 * L - 1) hcard
    have hlt := Nat.mul_lt_mul_of_pos_left (by omega : 4 * L - 1 < 4 * L) (NeZero.pos d)
    simp only [sum_const, nsmul_eq_mul] at hs
    dsimp [s]; nlinarith only [hb, hs, hmul, hlt]
  obtain ⟨k, hk⟩ : ∃ k : Fin s, k ∉ S.biUnion bad := by
    by_contra! h; have hh := eq_univ_of_forall h; simp [hh] at hsmall
  refine ⟨(k, key k i), decide_eq_true rfl, fun j hj ↦ ?_⟩
  change decide (key k j = key k i) = false
  apply decide_eq_false; intro he
  exact hk (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, he.symm⟩⟩)

/-- **Materialized binary rows.**
Given $N$ columns, $q>0$ symbols and $s$ greedy coordinates, build the symbol table once.
For each stored coordinate emit its $q$ indicator vectors in symbol order. Duplicated tests,
if any, retain separate row positions in this list.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.6, p. 429 (explicit row output). -/
def binaryRows (N q s : ℕ) [NeZero q] : List (Vector Bool N) :=
  (table N q s).flatMap fun v ↦ (List.finRange q).map fun a ↦ v.map (fun b ↦ decide (b = a))

/-- **Explicit disjunct row list and its size.**
For $d\ge1$ and $N$ columns, use $s=4d(1+\lceil\log_2N\rceil)$ greedy coordinates with $4d$
symbols. The returned list has exactly $16d^2(1+\lceil\log_2N\rceil)$ rows. For every column
outside a set of at most $d$ columns it contains a row true there and false on the entire set.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.6, p. 429, asks for an asymptotic row bound in
the large-$N$ regime. Here the materialized list has exactly $16d^2(1+\lceil\log_2 N\rceil)$
indexed tests and satisfies at-most-$d$ disjunctness. -/
theorem binaryRows_spec (d N : ℕ) [NeZero d] :
    let L := Nat.clog 2 N + 1
    let s := 4 * d * L
    let R := binaryRows N (4 * d) s
    R.length = 16 * d ^ 2 * L ∧ ∀ i : Fin N, ∀ S : Finset (Fin N), i ∉ S → S.card ≤ d →
      ∃ v ∈ R, v[i.val] = true ∧ ∀ j ∈ S, v[j.val] = false := by
  intro L s R
  constructor
  · simp [R, binaryRows, List.length_flatMap, table_length, s]; ring
  · intro i S hi hcard
    obtain ⟨⟨k, a⟩, hk, hs⟩ := (disjunct_tests d N).1 i S hi hcard
    let T := table N (4 * d) s
    have ht : k.val < T.length := (table_length N (4 * d) s).symm ▸ k.isLt
    let u := T[k.val]
    refine ⟨u.map (fun b ↦ decide (b = a)), List.mem_flatMap.mpr ⟨u, List.getElem_mem ht,
      List.mem_map.mpr ⟨a, List.mem_finRange _, rfl⟩⟩, ?_, ?_⟩
    · simpa only [test, atCol, i.isLt, dite_true, Vector.getElem_map] using hk
    · intro j hj; simpa only [test, atCol, j.isLt, dite_true, Vector.getElem_map] using hs j hj

/-- **Polynomial score-entry bound for the disjunct construction.**
For $1\le d\le N$, building the indicated table charges at most $32N^5$ score entries.
Each charged entry compares one previous column's new symbol to a trial symbol and can use
a pair weight obtained by scanning at most $s$ previously built coordinates. No enumeration
of coalitions occurs in the constructor. The statement counts score entries only, not bit time.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §22.7, Exercise 22.6, p. 429, asks for deterministic time
polynomial in $N$. Here the certificate is at most $32N^5$ charged score entries for $1\le d\le
N$; it does not measure bit time or all costs of producing the output. -/
theorem score_bound (d N : ℕ) [NeZero d] (hd : d ≤ N) :
    let s := 4 * d * (Nat.clog 2 N + 1)
    (run N (4 * d) s).2 ≤ 32 * N ^ 5 := by
  intro s
  have fill (q : ℕ) [NeZero q] (w : ℕ → ℕ → ℕ) (n : ℕ) : (fillRun q w n).2 ≤ q * n ^ 2 := by
    induction n with
    | zero => simp [fillRun]
    | succ n ih => change (fillRun q w n).2 + q * n ≤ _; nlinarith only [ih]
  have total (q : ℕ) [NeZero q] (m : ℕ) : (run N q m).2 ≤ m * (q * N ^ 2) := by
    induction m with
    | zero => simp [run]
    | succ m ih =>
      change (run N q m).2 + (fillRun q (weight (table N q m)) N).2 ≤ _
      nlinarith only [ih, fill q (weight (table N q m)) N]
  have hl : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have hp := NeZero.pos d
  calc _ ≤ s * ((4 * d) * N ^ 2) := total _ _
       _ ≤ (4 * N * (2 * N)) * ((4 * N) * N ^ 2) := by dsimp [s]; gcongr; omega
       _ = _ := by ring

end GroupTesting.GreedyDisjunct
