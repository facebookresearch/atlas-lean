/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Combinatorics.Enumerative.StirlingPermutation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Flattened Stirling permutations

Runs are maximal weakly increasing subwords. A Stirling permutation with just one run
lists each letter twice in increasing order.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Start of a run.** Position $i$ of a word $w = w_0 w_1 \cdots w_{m-1}$ of natural numbers
starts a run when $i = 0$ or the letter before it is larger, that is, $w_{i-1} > w_i$. Runs are
the maximal contiguous weakly increasing subwords, so these are exactly the positions where a run
begins.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Section 1 (runs). -/
def wordRunStart {m : ℕ} (w : Fin m → ℕ) (i : Fin m) : Prop :=
  i.val = 0 ∨ ∃ j : Fin m, j.val + 1 = i.val ∧ w i < w j

instance instDecidablePredFinWordRunStart {m : ℕ} (w : Fin m → ℕ) :
    DecidablePred (wordRunStart w) := fun _ => by
  unfold wordRunStart; infer_instance

/-- **Number of runs of a word.** A run of a word $w = w_0 w_1 \cdots w_{m-1}$ of natural numbers is
a maximal contiguous weakly increasing subword. The number of runs of $w$ is the number of
positions $i < m$ that start a run, that is, with $i = 0$ or $w_{i-1} > w_i$; the empty word has
no runs.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Section 1 (runs). -/
def wordRunCount {m : ℕ} (w : Fin m → ℕ) : ℕ :=
  (Finset.univ.filter (wordRunStart w)).card

/-- **Flattened words.** A word $w = w_1 w_2 \cdots w_m$ of natural numbers is flattened when
the leading letters of its runs, read left to right, are weakly increasing. Here a run is a
maximal contiguous weakly increasing subword, so position $i$ starts a run when $i = 1$ or
$w_{i-1} > w_i$; the condition is that $w_i \le w_j$ whenever $i < j$ and both positions
start runs.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Section 1 (flattened). -/
def IsFlattenedWord {m : ℕ} (w : Fin m → ℕ) : Prop :=
  ∀ i j : Fin m, i < j → wordRunStart w i → wordRunStart w j → w i ≤ w j

instance instDecidableIsFlattenedWord {m : ℕ} (w : Fin m → ℕ) :
    Decidable (IsFlattenedWord w) := by
  unfold IsFlattenedWord; infer_instance

/-- **Number of flattened Stirling permutations.** For a natural number $n$,
$|\mathrm{flat}(Q_n)|$ is the number of flattened Stirling permutations of order $n$: words
$w_1 w_2 \cdots w_{2n}$ of natural numbers that are Stirling permutations of order $n$ and whose
runs (maximal contiguous weakly increasing subwords) have weakly increasing leading letters,
read from left to right.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Section 1. -/
noncomputable def flattenedStirlingCount (n : ℕ) : ℕ :=
  Set.ncard {w : Fin (2 * n) → ℕ | IsStirlingPermutation n w ∧ IsFlattenedWord w}

/-- **Counting flattened Stirling permutations by runs.** For natural numbers $n$ and $k$,
$|\mathrm{flat}_k(Q_n)|$ is the number of flattened Stirling permutations of order $n$ with
exactly $k$ runs, where a run is a maximal contiguous weakly increasing subword.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Section 1. -/
noncomputable def flattenedStirlingRunCount (n k : ℕ) : ℕ :=
  Set.ncard {w : Fin (2 * n) → ℕ |
    IsStirlingPermutation n w ∧ IsFlattenedWord w ∧ wordRunCount w = k}

private theorem one_run_iff_monotone {m : ℕ} (w : Fin m → ℕ) (hm : 0 < m) :
    wordRunCount w = 1 ↔ Monotone w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hzero : wordRunStart w 0 := Or.inl rfl
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have unique_start (i : Fin (m + 1)) (hi : wordRunStart w i) : i = a := by
      have hmem : i ∈ Finset.univ.filter (wordRunStart w) := Finset.mem_filter.mpr ⟨by simp, hi⟩
      simpa [ha] using hmem
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    by_contra! hdesc
    have hstart : wordRunStart w i.succ := Or.inr ⟨i.castSucc, rfl, hdesc⟩
    exact Fin.succ_ne_zero i ((unique_start _ hstart).trans (unique_start _ hzero).symm)
  · intro hw
    apply Finset.card_eq_one.mpr
    refine ⟨0, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro (hi | ⟨j, hj, hdesc⟩)
      · exact Fin.ext hi
      · exact (hdesc.not_ge (hw (show j ≤ i from Fin.le_iff_val_le_val.mpr (by omega)))).elim
    · rintro rfl
      exact hzero

private def pairedWord (n : ℕ) (i : Fin (2 * n)) : ℕ := i.val / 2 + 1

private theorem pairedWord_monotone (n : ℕ) : Monotone (pairedWord n) := by
  intro i j hij
  exact Nat.add_le_add_right (Nat.div_le_div_right hij) 1

private theorem pairedWord_stirling (n : ℕ) : IsStirlingPermutation n (pairedWord n) := by
  refine ⟨fun i => Finset.mem_Icc.mpr ⟨by simp [pairedWord], ?_⟩, ?_, ?_⟩
  · have := i.isLt
    dsimp [pairedWord]
    omega
  · intro v hv
    obtain ⟨hv₁, hv₂⟩ := Finset.mem_Icc.mp hv
    let a : Fin (2 * n) := ⟨2 * (v - 1), by omega⟩
    let b : Fin (2 * n) := ⟨2 * (v - 1) + 1, by omega⟩
    apply Finset.card_eq_two.mpr
    refine ⟨a, b, ?_, ?_⟩
    · simp [a, b, Fin.ext_iff]
    · apply Finset.ext
      intro i
      change i ∈ Finset.univ.filter (fun j => pairedWord n j = v) ↔ _
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      change i.val / 2 + 1 = v ↔ i.val = 2 * (v - 1) ∨ i.val = 2 * (v - 1) + 1
      omega
  · intro v _ a b c hab hbc ha hc
    change a.val < b.val at hab
    change b.val < c.val at hbc
    simp only [pairedWord] at ha hc ⊢
    omega

/-- **Exactly one flattened Stirling permutation has one run.** For every natural number
$n \ge 1$, exactly one flattened Stirling permutation of order $n$ has exactly one run.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Proposition 2, part 1. -/
theorem flattenedStirlingRunCount_one (n : ℕ) (hn : 1 ≤ n) :
    flattenedStirlingRunCount n 1 = 1 := by
  have hm : 0 < 2 * n := by omega
  have hmono := pairedWord_monotone n
  have hst := pairedWord_stirling n
  apply Set.ncard_eq_one.mpr
  refine ⟨pairedWord n, ?_⟩
  ext w
  change (IsStirlingPermutation n w ∧ IsFlattenedWord w ∧ wordRunCount w = 1) ↔ w = pairedWord n
  constructor
  · rintro ⟨hw, _, hrun⟩
    have hwmono := (one_run_iff_monotone w hm).mp hrun
    apply List.ofFn_injective
    apply List.Perm.eq_of_sortedLE hwmono.sortedLE_ofFn hmono.sortedLE_ofFn
    exact List.perm_iff_count.mpr fun v =>
      (hw.count_ofFn v).trans (hst.count_ofFn v).symm
  · rintro rfl
    exact ⟨hst, fun _ _ hij _ _ => hmono hij.le, (one_run_iff_monotone _ hm).mpr hmono⟩

/-- **Flattened partitions counted by runs.** For natural numbers $n$ and $k$, $f_{n,k}$ is the
number of permutations $\sigma$ of $\{0, 1, \dots, n - 1\}$ such that the word
$\sigma(0) \sigma(1) \cdots \sigma(n - 1)$ is flattened (the leading letters of its runs, read
left to right, are weakly increasing) and has exactly $k$ runs, where a run is a maximal
contiguous weakly increasing subword. These are the flattened partitions of length $n$ of
Nabawanda, Rakotondrajao, and Bamunoba, with letters $0, \dots, n - 1$ in place of
$1, \dots, n$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Section 1 (flattened
partitions, after Nabawanda, Rakotondrajao, and Bamunoba). -/
def flattenedPermRunCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    IsFlattenedWord (fun i => (σ i : ℕ)) ∧ wordRunCount (fun i => (σ i : ℕ)) = k).card

/-- **Type $B$ set partitions.** For a natural number $n$, a set partition $P$ of the integer
interval $[-n, n] = \{-n, \dots, n\}$ is of type $B$ if for every block $\beta$ of $P$ the set
$-\beta = \{-x : x \in \beta\}$ is again a block of $P$, and exactly one block $\beta$ of $P$
satisfies $-\beta = \beta$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Definition 1. -/
def IsTypeBSetPartition {n : ℕ} (P : Finpartition (Finset.Icc (-(n : ℤ)) n)) : Prop :=
  (∀ b ∈ P.parts, b.image (fun x => -x) ∈ P.parts) ∧
    ∃! b, b ∈ P.parts ∧ b.image (fun x => -x) = b

/-- **A flattened word with four runs.** The word
$w = 1\,1\,2\,2\,9\,9\,3\,8\,8\,3\,4\,6\,6\,7\,7\,4\,5\,5$ of length $18$ is flattened (the
leading letters of its runs, read left to right, are weakly increasing), and it has exactly
$4$ runs, where a run is a maximal contiguous weakly increasing subword.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Section 1 (example). -/
theorem isFlattenedWord_example :
    IsFlattenedWord ![1, 1, 2, 2, 9, 9, 3, 8, 8, 3, 4, 6, 6, 7, 7, 4, 5, 5] ∧
      wordRunCount ![1, 1, 2, 2, 9, 9, 3, 8, 8, 3, 4, 6, 6, 7, 7, 4, 5, 5] = 4 := by
  decide

/-- **A word that is not flattened.** The word $123321445566778899$ is not flattened.

This word is a Stirling permutation of order $9$; its runs $1233$, $2$, $1445566778899$ have
leading letters $1, 2, 1$, which do not weakly increase.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Section 1 (example). -/
theorem not_isFlattenedWord_example :
    ¬ IsFlattenedWord ![1, 2, 3, 3, 2, 1, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9] := by
  decide

/-- **The one-block partition is of type B.** For every natural number $n$, the partition of
the integer interval $[-n, n] = \{-n, \dots, n\}$ into a single block is a type $B$ set
partition: its only block is closed under negation, so it is the unique block equal to its own
negative (the zero-block).

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Definition 1; characteristic
check of `IsTypeBSetPartition`. -/
theorem isTypeBSetPartition_indiscrete (n : ℕ) :
    IsTypeBSetPartition
      (Finpartition.indiscrete (a := Finset.Icc (-(n : ℤ)) n)
        (by rw [Finset.bot_eq_empty]; exact (Finset.nonempty_Icc.2 (by omega)).ne_empty)) := by
  refine ⟨?_, ⟨Finset.Icc (-(n : ℤ)) n, ⟨by simp, ?_⟩, ?_⟩⟩
  · intro b hb
    simp only [Finpartition.indiscrete_parts, Finset.mem_singleton] at hb ⊢
    subst hb
    ext x; simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩; omega
    · intro hx; exact ⟨-x, by omega, by simp⟩
  · ext x; simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩; omega
    · intro hx; exact ⟨-x, by omega, by simp⟩
  · rintro b ⟨hb, -⟩
    simpa using hb

/-- **The shift map.** For a finite set $S$ of integers, $h(S) = \{|i| + 1 : i \in S\}$, a
finite set of natural numbers.

In particular, for every natural number $n$, $h$ sends subsets of $[-n, n]$ to subsets of
$\{1, \dots, n + 1\}$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Lemma 2 (the map `h`). -/
def typeBShift (S : Finset ℤ) : Finset ℕ :=
  S.image fun i => i.natAbs + 1

/-- **Doubled word.** For a finite set $S = \{s_1 < s_2 < \dots < s_k\}$ of natural numbers, the
doubled word of $S$ is $f(S) = s_1 s_1 s_2 s_2 \cdots s_k s_k$, which lists the elements of $S$
in increasing order with each one written twice; $f(\emptyset)$ is the empty word.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Lemma 3 (the map `f`). -/
def doubledWord (S : Finset ℕ) : List ℕ :=
  (S.sort (· ≤ ·)).flatMap fun s => [s, s]

/-- **Wrapped word of a finite set.** For a finite set $S = \{s_1 < s_2 < \dots < s_k\}$ of natural
numbers, the wrapped word $g(S)$ is $s_1 s_2 s_2 \cdots s_k s_k s_1$: the smallest element, then
each larger element written twice in increasing order, then the smallest element again. For
$S = \emptyset$, $g(S)$ is the empty word.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Lemma 3 (the map `g`). -/
def wrappedWord (S : Finset ℕ) : List ℕ :=
  match S.sort (· ≤ ·) with
  | [] => []
  | s :: t => s :: t.flatMap (fun x => [x, x]) ++ [s]

/-- **An example of the shift map.** For the map $h(S) = \{|i| + 1 : i \in S\}$ on finite sets
of integers, $h(\{-2, 0, 1\}) = \{1, 2, 3\}$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Lemma 2 (the map `h`). -/
theorem typeBShift_example : typeBShift {-2, 0, 1} = {1, 2, 3} := by
  decide

/-- **The doubled word of a singleton.** For every natural number $s$, the doubled word of the
singleton $\{s\}$ is $f(\{s\}) = s\,s$, the word of length two whose letters are both $s$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Lemma 3 (the map `f`). -/
theorem doubledWord_singleton (s : ℕ) : doubledWord {s} = [s, s] := by
  simp [doubledWord]

/-- **Length of the doubled word.** For every finite set $S$ of natural numbers with elements
$s_1 < \dots < s_k$, the doubled word $f(S) = s_1 s_1 s_2 s_2 \cdots s_k s_k$ has length $2|S|$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Lemma 3 (the map `f`). -/
theorem length_doubledWord (S : Finset ℕ) : (doubledWord S).length = 2 * S.card := by
  simp [doubledWord, List.length_flatMap, mul_comm]

/-- **Wrapped word of the empty set.** The wrapped word $g(\emptyset)$ of the empty set is the
empty word.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Lemma 3 (the map `g`). -/
theorem wrappedWord_empty : wrappedWord ∅ = [] := by
  simp [wrappedWord]

/-- **Wrapped word of a singleton.** For every natural number $s$, the wrapped word of the
singleton $\{s\}$ is $g(\{s\}) = s\,s$, the word of length two both of whose letters are $s$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Lemma 3 (the map `g`). -/
theorem wrappedWord_singleton (s : ℕ) : wrappedWord {s} = [s, s] := by
  simp [wrappedWord]

/-- **Length of the wrapped word.** For every finite set $S$ of natural numbers with elements
$s_1 < \dots < s_k$, the wrapped word $g(S) = s_1 s_2 s_2 \cdots s_k s_k s_1$ (the empty word when
$S = \emptyset$) has length $2|S|$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Lemma 3 (the map `g`). -/
theorem length_wrappedWord (S : Finset ℕ) : (wrappedWord S).length = 2 * S.card := by
  rw [← Finset.length_sort (· ≤ ·) (s := S)]
  unfold wrappedWord
  split <;> simp_all [List.length_flatMap]
  omega

/-- **Adler block labels.** Let $n$ be a natural number and $P$ a set partition of the integer
interval $\{-n, \dots, n\}$; for $x$ in this interval write $P(x)$ for the block of $P$
containing $x$. The Adler block labels of $P$ are the integers $p$ with $1 \le p \le n$ such
that $p \le q$ for every positive $q \in P(p)$ and $p < -q$ for every negative $q \in P(p)$;
that is, $p$ is the least positive element of its block and is smaller than the absolute value
of every negative element of that block.

For a type $B$ set partition the block containing $0$ is never labelled, and from each pair of
blocks $\beta \ne -\beta$ exactly the block containing the element of least absolute value as a
positive element is labelled, by its least positive element; sorting the labels orders these
kept blocks as $\beta_1, \dots, \beta_m$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Notation 2.3 (arXiv:2306.13034). -/
def adlerBlockLabels {n : ℕ} (P : Finpartition (Finset.Icc (-(n : ℤ)) n)) : Finset ℤ :=
  (Finset.Icc 1 (n : ℤ)).filter fun p =>
    ∀ q ∈ P.part p, (0 < q → p ≤ q) ∧ (q < 0 → p < -q)

/-- **Membership in the Adler block labels.** For a partition `P` of `[-n, n]`, an integer `p`
is an Adler label exactly when `1 ≤ p ≤ n`, `p` is the least positive member of its block, and
`p` is strictly smaller than the magnitude of every negative member of that block. -/
theorem mem_adlerBlockLabels {n : ℕ} {P : Finpartition (Finset.Icc (-(n : ℤ)) n)} {p : ℤ} :
    p ∈ adlerBlockLabels P ↔ p ∈ Finset.Icc 1 (n : ℤ) ∧
      ∀ q ∈ P.part p, (0 < q → p ≤ q) ∧ (q < 0 → p < -q) := Finset.mem_filter

/-- **Adler labels lie in the signed interval.** An Adler label of a partition of `[-n, n]`
belongs to `[-n, n]`, so it belongs to the interval being partitioned. -/
theorem mem_Icc_of_mem_adlerBlockLabels {n : ℕ} {P : Finpartition (Finset.Icc (-(n : ℤ)) n)}
    {p : ℤ} (hp : p ∈ adlerBlockLabels P) : p ∈ Finset.Icc (-(n : ℤ)) n := by
  have := Finset.mem_Icc.mp (mem_adlerBlockLabels.mp hp).1
  simp only [Finset.mem_Icc]
  omega

/-- **Adler labels lie in $\{1, \dots, n\}$.** For every natural number $n$ and every set
partition $P$ of $\{-n, \dots, n\}$, every Adler block label $p$ of $P$ is an integer with
$1 \le p \le n$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Notation 2.3. -/
theorem adlerBlockLabels_subset {n : ℕ} (P : Finpartition (Finset.Icc (-(n : ℤ)) n)) :
    adlerBlockLabels P ⊆ Finset.Icc 1 (n : ℤ) :=
  Finset.filter_subset _ _

/-- **The word of a set partition of $[-n, n]$, as a list.** Let $n$ be a natural number and let
$P$ be a set partition of $[-n, n] = \{-n, \dots, n\}$. For a finite set $S$ of integers let
$h(S) = \{|i| + 1 : i \in S\}$, and for a finite set $T$ of natural numbers with elements
$t_1 < \dots < t_k$ let $f(T) = t_1 t_1 t_2 t_2 \cdots t_k t_k$ and
$g(T) = t_1 t_2 t_2 \cdots t_k t_k t_1$ (both empty when $T = \emptyset$). Let $P_0$ be the set of
nonnegative elements of the block of $P$ containing $0$. Let $p_1 < \dots < p_m$ be the integers $p$
with $1 \le p \le n$ such that every positive element of the block of $P$ containing $p$ is at
least $p$ and every negative element $q$ of that block satisfies $p < -q$, and let $N_i$ and $P_i$
be the sets of negative and of positive elements of the block containing $p_i$. The list of $P$ is
the list of natural numbers
$$g(h(P_0))\, f(h(N_1))\, g(h(P_1)) \cdots f(h(N_m))\, g(h(P_m)).$$

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Proposition 1 (map `φ`), with
Definition 2. -/
def typeBFlattenedWordList {n : ℕ} (P : Finpartition (Finset.Icc (-(n : ℤ)) n)) :
    List ℕ :=
  wrappedWord (typeBShift ((P.part 0).filter (0 ≤ ·))) ++
    ((adlerBlockLabels P).sort (· ≤ ·)).flatMap fun p =>
      doubledWord (typeBShift ((P.part p).filter (· < 0))) ++
        wrappedWord (typeBShift ((P.part p).filter (0 < ·)))

/-- **The word of a set partition of $[-n, n]$.** For a natural number $n$ and a set partition
$P$ of $[-n, n] = \{-n, \dots, n\}$, let $L(P)$ be the list of $P$: the list of natural numbers
built from the blocks of $P$ (via the shift map and the doubled and wrapped words). The word
$\varphi(P) = w_1 w_2 \cdots w_{2(n+1)}$ has $w_i$ equal to the $i$-th entry of $L(P)$ when $L(P)$
has at least $i$ entries, and $w_i = 0$ otherwise.

Restricted to type $B$ set partitions, this is the map $\varphi$ of Proposition 1.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Proposition 1 (map `φ`). -/
def typeBFlattenedWord {n : ℕ} (P : Finpartition (Finset.Icc (-(n : ℤ)) n)) :
    Fin (2 * (n + 1)) → ℕ :=
  fun i => (typeBFlattenedWordList P).getD i 0

/-- **Comparison of descent targets in a flattened word.** Suppose `i` and `j` are in that order
in a flattened word `w`, and each immediately follows a larger letter. Then `w i ≤ w j`. -/
theorem IsFlattenedWord.le_of_descents {m : ℕ} {w : Fin m → ℕ} (hw : IsFlattenedWord w)
    {i i' j j' : Fin m} (hij : i < j) (hi : i'.val + 1 = i.val) (hj : j'.val + 1 = j.val)
    (hwi : w i < w i') (hwj : w j < w j') : w i ≤ w j :=
  hw i j hij (Or.inr ⟨i', hi, hwi⟩) (Or.inr ⟨j', hj, hwj⟩)

/-- **The first letter of a nonempty flattened word is minimal.** Every letter of a flattened
word of length `m + 1` is at least its first letter. -/
theorem IsFlattenedWord.first_le {m : ℕ} {w : Fin (m + 1) → ℕ} (hw : IsFlattenedWord w)
    (i : Fin (m + 1)) : w 0 ≤ w i := by
  induction i using Fin.induction with
  | zero => exact le_rfl
  | succ i ih =>
    by_cases h : w i.castSucc ≤ w i.succ
    · exact ih.trans h
    · exact hw 0 i.succ (Fin.succ_pos _) (Or.inl rfl)
        (Or.inr ⟨i.castSucc, rfl, lt_of_not_ge h⟩)

/-- **Type $B$ partitions by negation and zero.** A partition of `[-n, n]` is of type $B$ if and
only if it is closed under negating blocks and every self-negative block contains zero. The
block containing zero is self-negative whenever the partition is closed under negation. -/
theorem isTypeBSetPartition_iff_neg_closed_and_zero_mem {n : ℕ}
    {P : Finpartition (Finset.Icc (-(n : ℤ)) n)} : IsTypeBSetPartition P ↔
      (∀ s ∈ P.parts, s.image (fun x => -x) ∈ P.parts) ∧
        ∀ s ∈ P.parts, s.image (fun x => -x) = s → 0 ∈ s := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := by simp
  have hp0 : P.part 0 ∈ P.parts := P.part_mem.mpr h0
  have hz : (0 : ℤ) ∈ P.part 0 := P.mem_part h0
  have fixed (h : ∀ s ∈ P.parts, s.image (fun x => -x) ∈ P.parts) :
      (P.part 0).image (fun x => -x) = P.part 0 :=
    (P.part_eq_of_mem (h _ hp0) (Finset.mem_image.mpr ⟨0, hz, neg_zero⟩)).symm
  constructor
  · intro h
    refine ⟨h.1, fun s hs hf => ?_⟩
    exact h.2.unique ⟨hp0, fixed h.1⟩ ⟨hs, hf⟩ ▸ hz
  · rintro ⟨h, hzero⟩
    exact ⟨h, P.part 0, ⟨hp0, fixed h⟩, fun s hs =>
      (P.part_eq_of_mem hs.1 (hzero s hs.1 hs.2)).symm⟩

/-- **Membership in the shifted set.** For a finite set `S` of integers, a natural number `a`
belongs to the shifted set of `S` exactly when `a = |x| + 1` for some `x ∈ S`. -/
theorem mem_typeBShift {s : Finset ℤ} {a : ℕ} : a ∈ typeBShift s ↔
    ∃ x ∈ s, x.natAbs + 1 = a := Finset.mem_image

private theorem count_double (x : ℕ) {l : List ℕ} (h : l.Nodup) :
    (l.flatMap fun a => [a, a]).count x = if x ∈ l then 2 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    by_cases hx : x = a
    · subst x
      simp [ih hl, ha]
    · simp [ih hl, hx, Ne.symm hx]

/-- **Letter multiplicities in a doubled word.** The doubled word of a finite set `S` of
natural numbers contains each member of `S` exactly twice and no other letters. -/
theorem count_doubledWord (s : Finset ℕ) (x : ℕ) :
    (doubledWord s).count x = if x ∈ s then 2 else 0 := by
  rw [doubledWord, count_double _ (Finset.sort_nodup _ _)]
  simp

/-- **Order of a doubled word.** The doubled word of any finite set of natural numbers is
weakly increasing. -/
theorem sortedLE_doubledWord (s : Finset ℕ) : (doubledWord s).SortedLE := by
  have hs := (Finset.sortedLT_sort s).sortedLE.pairwise
  rw [doubledWord]
  generalize s.sort (· ≤ ·) = l at *
  apply List.sortedLE_iff_pairwise.mpr
  induction l with
  | nil => simp
  | cons a l ih =>
    have ⟨ha, hl⟩ := List.pairwise_cons.mp hs
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.pairwise_cons,
      List.mem_cons, List.mem_flatMap]
    refine ⟨fun x hx => ?_, fun x ⟨b, hb, h⟩ => ?_, ih hl⟩
    · rcases hx with rfl | ⟨b, hb, h⟩
      · exact le_rfl
      · have e : x = b := by simpa using h
        exact e.symm ▸ ha _ hb
    · have e : x = b := by simpa using h
      exact e.symm ▸ ha _ hb

/-- **Wrapped word from its sorted enumeration.** If the increasing list of a finite set of
natural numbers is `a :: as`, its wrapped word has `a` at both ends and the entries of `as`
listed twice each, in order, in between. -/
theorem wrappedWord_eq_of_sort_eq {s : Finset ℕ} {a : ℕ} {as : List ℕ}
    (h : s.sort (· ≤ ·) = a :: as) :
    wrappedWord s = a :: as.flatMap (fun x => [x, x]) ++ [a] := by
  simp [wrappedWord, h]

/-- **Wrapping an inserted minimum.** If `a` is strictly smaller than every member of a finite
set `S` of natural numbers, the wrapped word of `insert a S` consists of the doubled word of `S`
with `a` added at both ends. -/
theorem wrappedWord_insert_of_lt {s : Finset ℕ} {a : ℕ} (ha : ∀ b ∈ s, a < b) :
    wrappedWord (insert a s) = a :: doubledWord s ++ [a] := by
  have hn : a ∉ s := fun h => (ha a h).false
  rw [wrappedWord_eq_of_sort_eq (Finset.sort_insert (· ≤ ·) (fun b hb => (ha b hb).le) hn),
    doubledWord]

/-- **Right-to-left word of a signed partition.** First replace each entry `x` of each part by
`|x| + 1`. The reversal of the word list of a partition of `[-n, n]` concatenates, in decreasing
Adler label order, the reversals of the positive wrapped word and negative doubled word of each
labelled block. It ends with the reversal of the wrapped word of the nonnegative elements of the
block containing zero. -/
theorem reverse_typeBFlattenedWordList {n : ℕ} (P : Finpartition (Finset.Icc (-(n : ℤ)) n)) :
    (typeBFlattenedWordList P).reverse =
      ((adlerBlockLabels P).sort (· ≤ ·)).reverse.flatMap (fun p =>
        (wrappedWord (typeBShift ((P.part p).filter (0 < ·)))).reverse ++
          (doubledWord (typeBShift ((P.part p).filter (· < 0)))).reverse) ++
      (wrappedWord (typeBShift ((P.part 0).filter (0 ≤ ·)))).reverse := by
  simp [typeBFlattenedWordList, List.reverse_append, List.reverse_flatMap, Function.comp_def]

/-- **Agreement of the indexed word and its list.** For a partition of `[-n, n]` whose word list
has length `2 * (n + 1)`, listing the indexed word gives back the entire word list, with no
truncation or padding. -/
theorem ofFn_typeBFlattenedWord_of_length_eq {n : ℕ}
    (P : Finpartition (Finset.Icc (-(n : ℤ)) n))
    (h : (typeBFlattenedWordList P).length = 2 * (n + 1)) :
    List.ofFn (typeBFlattenedWord P) = typeBFlattenedWordList P := by
  apply List.ext_getElem (by simp only [List.length_ofFn, h])
  intro i hi hi'
  rw [List.getElem_ofFn, typeBFlattenedWord, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some]

end


namespace FlattenedStirlingMaximumRuns

private theorem fin_lt_iff_val_lt {l : ℕ} {i j : Fin l} : i < j ↔ i.val < j.val := Iff.rfl

-- A position carrying a letter has a different position with the same letter.
private theorem has_other_occurrence {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (i : Fin (2 * n)) :
    ∃ j, j ≠ i ∧ w j = w i := by
  let s : Finset (Fin (2 * n)) := Finset.univ.filter (fun j => w j = w i)
  have hs : s.card = 2 := hw.2.1 _ (hw.1 i)
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hs
  have hi : i ∈ s := by simp [s]
  rw [he, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · refine ⟨b, hab.symm, ?_⟩
    have h : b ∈ s := by rw [he]; simp
    exact (Finset.mem_filter.mp h).2
  · refine ⟨a, hab, ?_⟩
    have h : a ∈ s := by rw [he]; simp
    exact (Finset.mem_filter.mp h).2

-- A lone peak with two strictly smaller immediate neighbors cannot have its required mate.
private theorem no_isolated_peak {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) {i p j : Fin (2 * n)}
    (hip : i.val + 1 = p.val) (hpj : p.val + 1 = j.val)
    (hleft : w i < w p) (hright : w j < w p) : False := by
  obtain ⟨q, hqp, hq⟩ := has_other_occurrence hw p
  have hqi : q ≠ i := fun e => hleft.ne (e ▸ hq)
  have hqj : q ≠ j := fun e => hright.ne (e ▸ hq)
  rcases lt_or_gt_of_ne hqp with hlt | hgt
  · have hqiv : q.val ≠ i.val := fun e => hqi (Fin.ext e)
    have hqi' : q < i := fin_lt_iff_val_lt.mpr (by
      have := fin_lt_iff_val_lt.mp hlt
      omega)
    have hbad := hw.lt_of_eq_of_between hqi'
      (show i < p from fin_lt_iff_val_lt.mpr (by omega)) hq
    exact hleft.not_gt (by simpa only [hq] using hbad)
  · have hqjv : q.val ≠ j.val := fun e => hqj (Fin.ext e)
    have hjq : j < q := fin_lt_iff_val_lt.mpr (by
      have := fin_lt_iff_val_lt.mp hgt
      omega)
    exact hright.not_gt (hw.lt_of_eq_of_between
      (fin_lt_iff_val_lt.mpr (by omega)) hjq hq.symm)

private theorem not_adjacent_run_starts {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hf : IsFlattenedWord w) {i j : Fin (2 * n)}
    (hi : wordRunStart w i) (hj : wordRunStart w j) (hij : i.val + 1 = j.val) : False := by
  have hle := hf i j (fin_lt_iff_val_lt.mpr (by omega)) hi hj
  rcases hj with hj | ⟨p, hp, hpw⟩
  · omega
  · have hpi : p = i := Fin.ext (by omega)
    exact hpw.not_ge (hpi ▸ hle)

private theorem run_starts_separated {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hf : IsFlattenedWord w) {i j : Fin (2 * n)}
    (hi : wordRunStart w i) (hj : wordRunStart w j) (hij : i < j) : i.val + 3 ≤ j.val := by
  have hlt := fin_lt_iff_val_lt.mp hij
  by_contra h
  by_cases h1 : i.val + 1 = j.val
  · exact not_adjacent_run_starts hf hi hj h1
  have h2 : i.val + 2 = j.val := by omega
  have hle := hf i j hij hi hj
  rcases hj with hz | ⟨p, hp, hwp⟩
  · omega
  · have hip : i.val + 1 = p.val := by omega
    exact no_isolated_peak hw hip hp (hle.trans_lt hwp) hwp

private theorem ceil_two_mul_div_three (n : ℕ) (hn : 1 ≤ n) :
    ⌈(2 * n : ℚ) / 3⌉₊ = (2 * n - 1) / 3 + 1 := by
  apply (Nat.ceil_eq_iff (by omega)).2
  have hl : (2 * n - 1) / 3 * 3 < 2 * n := by omega
  have hu : 2 * n ≤ ((2 * n - 1) / 3 + 1) * 3 := by omega
  have hlq : (((2 * n - 1) / 3 : ℕ) : ℚ) * 3 < 2 * n := by exact_mod_cast hl
  have huq : (2 * n : ℚ) ≤ ((((2 * n - 1) / 3 + 1 : ℕ)) : ℚ) * 3 := by exact_mod_cast hu
  refine ⟨(lt_div_iff₀ (by norm_num)).2 ?_, (div_le_iff₀ (by norm_num)).2 huq⟩
  simpa only [Nat.add_sub_cancel] using hlq

private theorem run_count_upper {n : ℕ} {w : Fin (2 * n) → ℕ} (hn : 1 ≤ n)
    (hw : IsStirlingPermutation n w) (hf : IsFlattenedWord w) :
    wordRunCount w ≤ ⌈(2 * n : ℚ) / 3⌉₊ := by
  rw [ceil_two_mul_div_three n hn, wordRunCount, ← Finset.card_range ((2 * n - 1) / 3 + 1)]
  refine Finset.card_le_card_of_injOn (fun i : Fin (2 * n) => i.val / 3) ?_ ?_
  · intro i _
    apply Finset.mem_range.mpr
    change i.val / 3 < (2 * n - 1) / 3 + 1
    have := i.isLt
    omega
  · intro i hi j hj he
    have hi' : wordRunStart w i := (Finset.mem_filter.mp hi).2
    have hj' : wordRunStart w j := (Finset.mem_filter.mp hj).2
    change i.val / 3 = j.val / 3 at he
    rcases lt_trichotomy i j with h | h | h
    · have := run_starts_separated hw hf hi' hj' h
      omega
    · exact h
    · have := run_starts_separated hw hf hj' hi' h
      omega

-- Put the right alphabet strictly above the left alphabet.
private def joinWords {m k : ℕ} (u : Fin (2 * m) → ℕ) (v : Fin (2 * k) → ℕ) :
    Fin (2 * (m + k)) → ℕ :=
  fun i => Fin.append u (fun j => m + v j) (Fin.cast (by omega) i)

private def leftPos {m k : ℕ} (i : Fin (2 * m)) : Fin (2 * (m + k)) :=
  (Fin.castAdd (2 * k) i).cast (by omega)

private def rightPos {m k : ℕ} (i : Fin (2 * k)) : Fin (2 * (m + k)) :=
  (Fin.natAdd (2 * m) i).cast (by omega)

@[simp] private theorem val_leftPos {m k : ℕ} (i : Fin (2 * m)) :
    (leftPos (k := k) i).val = i.val := rfl

@[simp] private theorem val_rightPos {m k : ℕ} (i : Fin (2 * k)) :
    (rightPos (m := m) i).val = 2 * m + i.val := rfl

@[simp] private theorem joinWords_left {m k : ℕ}
    (u : Fin (2 * m) → ℕ) (v : Fin (2 * k) → ℕ) (i : Fin (2 * m)) :
    joinWords u v (leftPos i) = u i := by
  simp [joinWords, leftPos]

@[simp] private theorem joinWords_right {m k : ℕ}
    (u : Fin (2 * m) → ℕ) (v : Fin (2 * k) → ℕ) (i : Fin (2 * k)) :
    joinWords u v (rightPos i) = m + v i := by
  simp [joinWords, rightPos]

private theorem join_cases {m k : ℕ} (motive : Fin (2 * (m + k)) → Prop)
    (left : ∀ i, motive (leftPos i)) (right : ∀ i, motive (rightPos i))
    (i : Fin (2 * (m + k))) : motive i := by
  have h : 2 * (m + k) = 2 * m + 2 * k := Nat.mul_add 2 m k
  have hi : (i.cast h).cast h.symm = i := Fin.ext rfl
  simpa only [hi] using
    (@Fin.addCases (2 * m) (2 * k) (fun j => motive (j.cast h.symm)) left right (i.cast h))

private theorem sum_join_domain {m k : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin (2 * (m + k)) → α) :
    (∑ i, f i) = (∑ i, f (leftPos i)) + ∑ i, f (rightPos i) := by
  let e : Fin (2 * (m + k)) ≃ Fin (2 * m + 2 * k) := finCongr (by omega)
  calc
    (∑ i, f i) = ∑ j, f (e.symm j) := Fintype.sum_equiv e _ _ (by simp)
    _ = _ := Fin.sum_univ_add _

private theorem left_alphabet_lt_right {m k : ℕ}
    {u : Fin (2 * m) → ℕ} {v : Fin (2 * k) → ℕ}
    (hu : IsStirlingPermutation m u) (hv : IsStirlingPermutation k v) (i) (j) :
    u i < m + v j := by
  have hi := (Finset.mem_Icc.mp (hu.1 i)).2
  have hj := (Finset.mem_Icc.mp (hv.1 j)).1
  omega

private theorem join_stirling {m k : ℕ} {u : Fin (2 * m) → ℕ} {v : Fin (2 * k) → ℕ}
    (hu : IsStirlingPermutation m u) (hv : IsStirlingPermutation k v) :
    IsStirlingPermutation (m + k) (joinWords u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    induction i using join_cases with
    | left i =>
      have h := Finset.mem_Icc.mp (hu.1 i)
      rw [joinWords_left, Finset.mem_Icc]
      omega
    | right i =>
      have h := Finset.mem_Icc.mp (hv.1 i)
      rw [joinWords_right, Finset.mem_Icc]
      omega
  · intro x hx
    have hxx := Finset.mem_Icc.mp hx
    simp only [Finset.card_filter, sum_join_domain, joinWords_left, joinWords_right]
    by_cases hxm : x ≤ m
    · have hcard : (∑ i : Fin (2 * m), if u i = x then (1 : ℕ) else 0) = 2 := by
        simpa only [Finset.card_filter] using hu.2.1 x (Finset.mem_Icc.mpr ⟨hxx.1, hxm⟩)
      rw [hcard]
      have hz : (∑ i : Fin (2 * k), if m + v i = x then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
        have hi := (Finset.mem_Icc.mp (hv.1 i)).1
        omega
      rw [hz, add_zero]
    · have hy : x - m ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr (by omega)
      have hz : (∑ i : Fin (2 * m), if u i = x then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
        have hi := (Finset.mem_Icc.mp (hu.1 i)).2
        omega
      rw [hz, zero_add]
      have hcard : (∑ i : Fin (2 * k), if v i = x - m then (1 : ℕ) else 0) = 2 := by
        simpa only [Finset.card_filter] using hv.2.1 (x - m) hy
      calc
        (∑ i : Fin (2 * k), if m + v i = x then (1 : ℕ) else 0) =
            ∑ i : Fin (2 * k), if v i = x - m then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi : m + v i = x ↔ v i = x - m := by omega
          simp only [hi]
        _ = 2 := hcard
  · intro x _ i j l hij hjl hi hl
    induction i using join_cases with
    | left i =>
      induction l using join_cases with
      | left l =>
        induction j using join_cases with
        | left j =>
          simp only [fin_lt_iff_val_lt, val_leftPos] at hij hjl
          simp only [joinWords_left] at hi hl ⊢
          simpa only [hi] using hu.lt_of_eq_of_between hij hjl (hi.trans hl.symm)
        | right j =>
          simp only [fin_lt_iff_val_lt, val_rightPos, val_leftPos] at hjl
          have := l.isLt
          omega
      | right l =>
        have h := left_alphabet_lt_right hu hv i l
        simp only [joinWords_left, joinWords_right] at hi hl
        omega
    | right i =>
      induction l using join_cases with
      | left l =>
        simp only [fin_lt_iff_val_lt, val_rightPos, val_leftPos] at hij hjl
        have := l.isLt
        omega
      | right l =>
        induction j using join_cases with
        | left j =>
          simp only [fin_lt_iff_val_lt, val_rightPos, val_leftPos] at hij
          have := j.isLt
          omega
        | right j =>
          simp only [fin_lt_iff_val_lt, val_rightPos] at hij hjl
          simp only [joinWords_right] at hi hl ⊢
          have heq : v i = v l := by omega
          have h := hv.lt_of_eq_of_between (show i < j by omega) (show j < l by omega) heq
          omega

-- Translating indices within either block preserves the local descent test.
private theorem join_start_left {m k : ℕ} {u : Fin (2 * m) → ℕ} {v : Fin (2 * k) → ℕ}
    (i : Fin (2 * m)) : wordRunStart (joinWords u v) (leftPos i) ↔ wordRunStart u i := by
  constructor
  · rintro (h | ⟨j, hj, hd⟩)
    · exact Or.inl h
    · induction j using join_cases with
      | left j => exact Or.inr ⟨j, hj, by simpa only [joinWords_left] using hd⟩
      | right j =>
        simp only [val_leftPos, val_rightPos] at hj
        have := i.isLt
        omega
  · rintro (h | ⟨j, hj, hd⟩)
    · exact Or.inl h
    · exact Or.inr ⟨leftPos j, hj, by simpa only [joinWords_left] using hd⟩

private theorem join_start_right {m k : ℕ} {u : Fin (2 * m) → ℕ} {v : Fin (2 * k) → ℕ}
    (hm : 1 ≤ m) (hu : IsStirlingPermutation m u) (hv : IsStirlingPermutation k v)
    (i : Fin (2 * k)) :
    wordRunStart (joinWords u v) (rightPos i) ↔ i.val ≠ 0 ∧ wordRunStart v i := by
  constructor
  · rintro (h | ⟨j, hj, hd⟩)
    · simp only [val_rightPos] at h
      omega
    · induction j using join_cases with
      | left j =>
        have h := left_alphabet_lt_right hu hv j i
        simp only [joinWords_left, joinWords_right] at hd
        omega
      | right j =>
        simp only [val_rightPos] at hj
        simp only [joinWords_right] at hd
        have hji : j.val + 1 = i.val := by omega
        exact ⟨by omega, Or.inr ⟨j, hji, by omega⟩⟩
  · rintro ⟨hi, h0 | ⟨j, hj, hd⟩⟩
    · exact (hi h0).elim
    · refine Or.inr ⟨rightPos j, ?_, ?_⟩
      · simp only [val_rightPos]
        omega
      · simp only [joinWords_right]
        omega

private def NoninitialStartsIncreasing {l : ℕ} (v : Fin l → ℕ) : Prop :=
  ∀ i j, i < j → i.val ≠ 0 → wordRunStart v i → wordRunStart v j → v i ≤ v j

private theorem join_flat {m k : ℕ} {u : Fin (2 * m) → ℕ} {v : Fin (2 * k) → ℕ}
    (hm : 1 ≤ m) (hu : IsStirlingPermutation m u) (hv : IsStirlingPermutation k v)
    (hfu : IsFlattenedWord u) (hfv : NoninitialStartsIncreasing v) :
    IsFlattenedWord (joinWords u v) := by
  intro i j hij hi hj
  induction i using join_cases <;> induction j using join_cases
  · simp only [fin_lt_iff_val_lt, val_leftPos] at hij
    simpa only [joinWords_left] using
      hfu _ _ hij ((join_start_left _).1 hi) ((join_start_left _).1 hj)
  · simpa only [joinWords_left, joinWords_right] using (left_alphabet_lt_right hu hv _ _).le
  · rename_i j
    simp only [fin_lt_iff_val_lt, val_rightPos, val_leftPos] at hij
    have := j.isLt
    omega
  · simp only [fin_lt_iff_val_lt, val_rightPos] at hij
    obtain ⟨hne, hi'⟩ := (join_start_right hm hu hv _).1 hi
    have hj' := ((join_start_right hm hu hv _).1 hj).2
    simp only [joinWords_right]
    exact Nat.add_le_add_left (hfv _ _ (by omega) hne hi' hj') _

private theorem join_runs {m k : ℕ} {u : Fin (2 * m) → ℕ} {v : Fin (2 * k) → ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hu : IsStirlingPermutation m u)
    (hv : IsStirlingPermutation k v) :
    wordRunCount (joinWords u v) = wordRunCount u + (wordRunCount v - 1) := by
  let z : Fin (2 * k) := ⟨0, by omega⟩
  let s := Finset.univ.filter (wordRunStart v)
  have hz : z ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have heq : s.erase z = Finset.univ.filter (fun i => i.val ≠ 0 ∧ wordRunStart v i) := by
    ext i
    simp [s, z, Fin.ext_iff]
  simp only [wordRunCount, Finset.card_filter, sum_join_domain, join_start_left,
    join_start_right hm hu hv]
  rw [← Finset.card_filter (p := fun i => i.val ≠ 0 ∧ wordRunStart v i), ← heq,
    Finset.card_erase_of_mem hz]
  simp only [s, Finset.card_filter]

-- These shapes are the initial wrapped pair, and the three possible appended groups.
private def wrappedPair : Fin (2 * 2) → ℕ := ![1, 2, 2, 1]
private def runTriple : Fin (2 * 3) → ℕ := ![2, 2, 1, 3, 3, 1]
private def pairedOne : Fin (2 * 1) → ℕ := ![1, 1]

private theorem wrappedPair_stirling : IsStirlingPermutation 2 wrappedPair := by decide +kernel
private theorem wrappedPair_flat : IsFlattenedWord wrappedPair := by decide +kernel
private theorem wrappedPair_tail : NoninitialStartsIncreasing wrappedPair := by
  unfold NoninitialStartsIncreasing
  decide +kernel
private theorem wrappedPair_runs : wordRunCount wrappedPair = 2 := by decide +kernel
private theorem runTriple_stirling : IsStirlingPermutation 3 runTriple := by decide +kernel
private theorem runTriple_tail : NoninitialStartsIncreasing runTriple := by
  unfold NoninitialStartsIncreasing
  decide +kernel
private theorem runTriple_runs : wordRunCount runTriple = 3 := by decide +kernel
private theorem pairedOne_stirling : IsStirlingPermutation 1 pairedOne := by decide +kernel
private theorem pairedOne_flat : IsFlattenedWord pairedOne := by decide +kernel
private theorem pairedOne_tail : NoninitialStartsIncreasing pairedOne := by
  unfold NoninitialStartsIncreasing
  decide +kernel
private theorem pairedOne_runs : wordRunCount pairedOne = 1 := by decide +kernel

-- Every triple supplies two new runs: neither the initial join nor the internal rise is a descent.
private theorem exists_base_and_triples (q : ℕ) :
    ∃ w : Fin (2 * (2 + 3 * q)) → ℕ,
      IsStirlingPermutation (2 + 3 * q) w ∧ IsFlattenedWord w ∧ wordRunCount w = 2 + 2 * q := by
  induction q with
  | zero => exact ⟨wrappedPair, wrappedPair_stirling, wrappedPair_flat, wrappedPair_runs⟩
  | succ q ih =>
    obtain ⟨u, hu, hfu, hru⟩ := ih
    have hpos : 1 ≤ 2 + 3 * q := by omega
    have heq : 2 + 3 * (q + 1) = 2 + 3 * q + 3 := by omega
    rw [heq]
    refine ⟨joinWords u runTriple, join_stirling hu runTriple_stirling,
      join_flat hpos hu runTriple_stirling hfu runTriple_tail, ?_⟩
    rw [join_runs hpos (by decide) hu runTriple_stirling, hru, runTriple_runs]
    omega

private theorem exists_maximal_runs (n : ℕ) (hn : 1 ≤ n) :
    ∃ w : Fin (2 * n) → ℕ,
      IsStirlingPermutation n w ∧ IsFlattenedWord w ∧ wordRunCount w = (2 * n - 1) / 3 + 1 := by
  by_cases h : n = 1
  · subst n
    exact ⟨pairedOne, pairedOne_stirling, pairedOne_flat, pairedOne_runs⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 2 + 3 * q + r :=
    ⟨(n - 2) / 3, (n - 2) % 3, by omega, by omega⟩
  obtain ⟨u, hu, hfu, hru⟩ := exists_base_and_triples q
  have hpos : 1 ≤ 2 + 3 * q := by omega
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · refine ⟨u, hu, hfu, hru.trans ?_⟩
    omega
  · refine ⟨joinWords u pairedOne, join_stirling hu pairedOne_stirling,
      join_flat hpos hu pairedOne_stirling hfu pairedOne_tail, ?_⟩
    rw [join_runs hpos (by decide) hu pairedOne_stirling, hru, pairedOne_runs]
    omega
  · refine ⟨joinWords u wrappedPair, join_stirling hu wrappedPair_stirling,
      join_flat hpos hu wrappedPair_stirling hfu wrappedPair_tail, ?_⟩
    rw [join_runs hpos (by decide) hu wrappedPair_stirling, hru, wrappedPair_runs]
    omega

end FlattenedStirlingMaximumRuns

open FlattenedStirlingMaximumRuns in
/-- **Maximum number of runs of a flattened Stirling permutation.** For every natural number
$n \ge 1$, some flattened Stirling permutation of order $n$ has exactly
$\lceil 2n/3 \rceil$ runs, and no flattened Stirling permutation of order $n$ has more.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Lemma 5. -/
public theorem isGreatest_flattenedStirling_runCount (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {r : ℕ | ∃ w : Fin (2 * n) → ℕ,
        IsStirlingPermutation n w ∧ IsFlattenedWord w ∧ wordRunCount w = r}
      ⌈(2 * n : ℚ) / 3⌉₊ := by
  constructor
  · obtain ⟨w, hw, hf, hr⟩ := exists_maximal_runs n hn
    exact ⟨w, hw, hf, hr.trans (ceil_two_mul_div_three n hn).symm⟩
  · rintro r ⟨w, hw, hf, rfl⟩
    exact run_count_upper hn hw hf

end MetaMathlibExt
