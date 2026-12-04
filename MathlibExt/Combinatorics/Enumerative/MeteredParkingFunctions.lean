/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Enumerative.ParkingFunction
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Metered parking functions

Cars park in order. When a car arrives, only the previous `t` cars can still occupy spots.
Spots and preferences are numbered from zero.

For a tail of length `m - 1`, with `1 ≤ m ≤ n` and `1 ≤ k ≤ n`, the admissible first
preferences on `n` spots are exactly the zero-based preferences below `k` if and only if
that tail is a parking-function shuffle with parameter `k`.

In a successful `t`-metered parking run on `n` spots, each window of `t + 1` consecutive cars
has at most `n - i` cars preferring spots above the one-based threshold `1 ≤ i ≤ n`. The
window bound also covers `t = 0`, when each window contains one car.

For `2 ≤ m`, `2 ≤ n` and `t ≤ m - 1`, the all-lucky count is a falling factorial for the first
`t` preferences times a fixed power for the remaining preferences.

## References

* Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking Functions*,
  INTEGERS 25 (2025), Article A73, pp. 1–37, Section 2, Proposition 1 (p. 7), and Section 4,
  Definitions 5–6 and Theorem 3; Section 6, Proposition 8, Equation (13) (p. 32),
  https://math.colgate.edu/~integers/z73/z73.pdf.
* Persi Diaconis and Angela Hicks, *Probabilizing parking functions*, Advances in Applied
  Mathematics 89 (2017), pp. 125–155, p. 129 and Theorem 1 (the square parking shuffle).
* Richard Kenyon and Mei Yin, *Parking Functions: From Combinatorics to Probability*, Methodology
  and Computing in Applied Probability 25 (2023), Article 32, pp. 1–30 (partial parking shuffles).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Outcome of the metered parking scheme.** Let $t, n \in \mathbb{N}$, number the $n$ spots
$0, \dots, n-1$, and let $a_0, a_1, \dots, a_{m-1}$ be a list of preferences in $\mathbb{N}$.
Cars arrive in order, and car $i$ parks in the least spot $s$ with $a_i \le s < n$ that is not
taken by one of the previous $t$ cars (cars $\max(0, i - t), \dots, i - 1$) that parked; if
there is no such spot, car $i$ fails. The outcome is the list whose $i$-th entry is the spot of
car $i$, or a failure marker if car $i$ fails. Thus after car $j$ arrives, car $j - t$ leaves,
and only the cars among the last $t$ entries of the outcome so far occupy spots.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Section 1 (definition of the `t`-metered scheme) and
Section 2
(definition of the outcome). -/
public def meteredOutcome (t n : ℕ) (prefs : List ℕ) : List (Option ℕ) :=
  prefs.foldl
    (fun out a => out ++ [(List.range' a (n - a)).find?
      (fun s => decide (s ∉ (out.drop (out.length - t)).filterMap id))])
    []

private theorem foldl_append_singleton_suffix {α β : Type*} (next : List β → α → β)
    (prefs : List α) (out : List β) :
    ∃ tail, prefs.foldl (fun out a => out ++ [next out a]) out = out ++ tail ∧
      tail.length = prefs.length := by
  induction prefs generalizing out with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons a prefs ih =>
    obtain ⟨tail, h, hlen⟩ := ih (out ++ [next out a])
    exact ⟨next out a :: tail, by simpa [List.append_assoc] using h, by simp [hlen]⟩

private theorem getElem?_meteredOutcome {t n i : ℕ} (prefs : List ℕ) (hi : i < prefs.length) :
    let out := meteredOutcome t n (prefs.take i)
    (meteredOutcome t n prefs)[i]? = some ((List.range' prefs[i] (n - prefs[i])).find?
      (fun s => decide (s ∉ (out.drop (out.length - t)).filterMap id))) := by
  dsimp only
  let out := meteredOutcome t n (prefs.take i)
  let next (out : List (Option ℕ)) (a : ℕ) :=
    (List.range' a (n - a)).find? (fun s => decide (s ∉ (out.drop (out.length - t)).filterMap id))
  obtain ⟨tail, hout, hlen⟩ := foldl_append_singleton_suffix next (prefs.take i) []
  have hi' : out.length = i := by
    change out = [] ++ tail at hout
    simpa [hout, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] using hlen
  have hsplit : (prefs.take i ++ [prefs[i]]) ++ prefs.drop (i + 1) = prefs := by
    rw [← List.take_succ_eq_append_getElem hi, List.take_append_drop]
  obtain ⟨rest, hrest, _⟩ :=
    foldl_append_singleton_suffix next (prefs.drop (i + 1)) (out ++ [next out prefs[i]])
  have hwhole : meteredOutcome t n prefs = (out ++ [next out prefs[i]]) ++ rest := by
    conv_lhs => rw [← hsplit]
    simp only [meteredOutcome, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hrest
  change (meteredOutcome t n prefs)[i]? = some (next out prefs[i])
  rw [hwhole, List.append_assoc, List.getElem?_append_right (by omega : out.length ≤ i),
    show i - out.length = 0 by omega]
  rfl

/-- **Displacement bound in the metered scheme.** Let $t$, $m$, $n$ be natural numbers, let
$f : \{0, \dots, m - 1\} \to \{0, \dots, n - 1\}$ be a preference function and let $i < m$ be a
car. Under the $t$-metered parking scheme on $n$ spots, if car $i$ parks in spot $s$ then
$s \le f(i) + t$, that is, its displacement is at most $t$; and if car $i$ fails to park then
$f(i) + t \ge n$.

In the source's one-based numbering, with preference $a_i = f(i) + 1$, a car that fails to park
has $a_i \ge n - t + 1$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Proposition 5 (`integers-2025-A73-prop-5`). -/
public theorem meteredOutcome_displacement_le {m n t : ℕ} (f : Fin m → Fin n) (i : Fin m) :
    (∀ s, (meteredOutcome t n (List.ofFn fun i => (f i : ℕ)))[(i : ℕ)]? = some (some s) →
        s ≤ (f i : ℕ) + t) ∧
      ((meteredOutcome t n (List.ofFn fun i => (f i : ℕ)))[(i : ℕ)]? = some none →
        n ≤ (f i : ℕ) + t) := by
  let a := (f i : ℕ)
  let out := meteredOutcome t n ((List.ofFn fun i => (f i : ℕ)).take i)
  let occupied := (out.drop (out.length - t)).filterMap id
  let free (s : ℕ) := decide (s ∉ occupied)
  have hentry : (meteredOutcome t n (List.ofFn fun i => (f i : ℕ)))[(i : ℕ)]? =
      some ((List.range' a (n - a)).find? free) := by
    simpa [a, out, occupied, free] using getElem?_meteredOutcome (t := t) (n := n)
      (List.ofFn fun i => (f i : ℕ)) (i := (i : ℕ)) (by simp)
  rw [hentry]
  simp only [Option.some.injEq]
  change (∀ s, (List.range' a (n - a)).find? free = some s → s ≤ a + t) ∧
    ((List.range' a (n - a)).find? free = none → n ≤ a + t)
  by_cases h : a + t < n
  · -- If the first `t + 1` spots exist, at least one is free.
    have hcap : occupied.length ≤ t :=
      (List.length_filterMap_le id _).trans (by simp only [List.length_drop]; omega)
    obtain ⟨s, hs⟩ : ∃ s, (List.range' a (t + 1)).find? free = some s := by
      apply Option.ne_none_iff_exists'.mp
      intro hnone
      have hsub : List.range' a (t + 1) ⊆ occupied := by
        intro x hx
        simpa [free] using List.find?_eq_none.mp hnone x hx
      have hlen := (List.nodup_range' 1).length_le_of_subset hsub
      simp only [List.length_range'] at hlen
      omega
    have hpref : List.range' a (t + 1) <+: List.range' a (n - a) := by
      refine ⟨List.range' (a + (t + 1)) (n - a - (t + 1)), ?_⟩
      rw [List.range'_append_1, Nat.add_sub_of_le (by omega : t + 1 ≤ n - a)]
    have hs' := hpref.find?_eq_some hs
    have hmem := List.mem_range'_1.mp (List.mem_of_find?_eq_some hs)
    simp only [hs', Option.some.injEq, reduceCtorEq, false_implies, and_true]
    rintro _ rfl
    omega
  · refine ⟨fun s hs => ?_, fun _ => by omega⟩
    have hmem := List.mem_range'_1.mp (List.mem_of_find?_eq_some hs)
    omega

/-- **A 1-metered example in which every car parks.** In the $1$-metered parking scheme on two
spots $\{0, 1\}$, if three cars arrive all preferring spot $0$, then they park in spots $0$, $1$
and $0$, in that order.

In the source's one-based numbering: preferences $(1, 1, 1)$ give spots $1, 2, 1$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, example after the definition of `t`-metered parking
functions (Section 1). -/
public theorem meteredOutcome_one_two_ones :
    meteredOutcome 1 2 [0, 0, 0] = [some 0, some 1, some 0] := by decide

/-- **A 1-metered example in which the third car fails.** In the $1$-metered parking scheme on
two spots $\{0, 1\}$, if three cars arrive with preferences $0$, $0$, $1$, then the first two
cars park in spots $0$ and $1$ and the third car fails to park.

In the source's one-based numbering: with preferences $(1, 1, 2)$, car $3$ fails.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, example after the definition of `t`-metered parking
functions (Section 1). -/
public theorem meteredOutcome_one_two_fail :
    meteredOutcome 1 2 [0, 0, 1] = [some 0, some 1, none] := by decide

/-- **Metered outcomes of a seven-car example on six spots.** On the six spots
$\{0, \dots, 5\}$, for seven cars with preferences $(2, 2, 2, 2, 3, 4, 5)$, the $2$-metered
parking scheme parks the cars in spots $(2, 3, 4, 2, 3, 4, 5)$, while in the $1$-metered scheme
the first six cars park in spots $(2, 3, 2, 3, 4, 5)$ and the seventh car fails to park.

In the source's one-based notation, where $O^t_n$ is the outcome of the $t$-metered scheme on
$n$ spots and $X$ marks a car that fails to park, $O^2_6(3,3,3,3,4,5,6) = (3,4,5,3,4,5,6)$ and
$O^1_6(3,3,3,3,4,5,6) = (3,4,3,4,5,6,X)$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, example after the definition of the outcome
(Section 2). -/
public theorem meteredOutcome_example_six :
    meteredOutcome 2 6 [2, 2, 2, 2, 3, 4, 5] =
        [some 2, some 3, some 4, some 2, some 3, some 4, some 5] ∧
      meteredOutcome 1 6 [2, 2, 2, 2, 3, 4, 5] =
        [some 2, some 3, some 2, some 3, some 4, some 5, none] := by decide

/-- **Metered parking function.** Let $m, n, t \in \mathbb{N}$, number the $n$ spots
$0, \dots, n-1$, and let $f : \{0, \dots, m-1\} \to \{0, \dots, n-1\}$ give the preferred spot of
each of $m$ cars. In the $t$-metered scheme the cars arrive in the order $0, 1, \dots, m-1$, and
car $i$ parks in the least spot $s$ with $f(i) \le s \le n - 1$ that is not occupied by any of the
(at most $t$) cars that arrived just before car $i$; it fails to park if there is no such spot.
Then $f$ is a $t$-metered parking function if every car parks.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Section 1 (definition of `t`-metered parking
functions). -/
public def IsMeteredParkingFunction {m n : ℕ} (t : ℕ) (f : Fin m → Fin n) : Prop :=
  ∀ o ∈ meteredOutcome t n (List.ofFn fun i => (f i : ℕ)), o ≠ none

/-- Decidability of `IsMeteredParkingFunction` (a finite check of the outcome list).

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Section 1 (definition of `t`-metered parking
functions). -/
public instance instDecidableIsMeteredParkingFunction {m n : ℕ} (t : ℕ) (f : Fin m → Fin n) :
    Decidable (IsMeteredParkingFunction t f) := by
  unfold IsMeteredParkingFunction
  infer_instance

/-- **Success is absence of failure from the history.** A preference word is `t`-metered
exactly when none of its outcome entries is a failure marker. -/
public theorem isMeteredParkingFunction_iff_none_notMem_meteredOutcome {m n t : ℕ}
    (f : Fin m → Fin n) :
    IsMeteredParkingFunction t f ↔
      none ∉ meteredOutcome t n (List.ofFn fun i => (f i : ℕ)) :=
  ⟨fun h hm => h none hm rfl, fun h _ ho he => h (he ▸ ho)⟩

-- A car parks at or above its preference, and its spot differs from those of the
-- preceding `t` cars, whose outcomes are still in the occupied suffix.
private theorem meteredOutcome_spot_spec {t n b s : ℕ} {prefs : List ℕ} (hb : b < prefs.length)
    (hs : (meteredOutcome t n prefs)[b]? = some (some s)) :
    prefs[b] ≤ s ∧ s < n ∧
      ∀ a, a < b → b ≤ a + t → (meteredOutcome t n prefs)[a]? ≠ some (some s) := by
  let out := meteredOutcome t n (prefs.take b)
  let next (hist : List (Option ℕ)) (a : ℕ) :=
    (List.range' a (n - a)).find? (fun x => decide (x ∉ (hist.drop (hist.length - t)).filterMap id))
  have hfind : next out prefs[b] = some s :=
    Option.some.inj ((getElem?_meteredOutcome (t := t) (n := n) prefs hb).symm.trans hs)
  obtain ⟨hlo, hhi⟩ := List.mem_range'_1.mp (List.mem_of_find?_eq_some hfind)
  have hfresh : s ∉ (out.drop (out.length - t)).filterMap id := by
    have hpass := List.find?_some hfind
    exact of_decide_eq_true hpass
  refine ⟨hlo, by omega, ?_⟩
  intro a hab htab ha
  obtain ⟨tail, hout, hlen⟩ := foldl_append_singleton_suffix next (prefs.take b) []
  change out = [] ++ tail at hout
  have houtlen : out.length = b := by
    simpa only [hout, List.nil_append, List.length_take, Nat.min_eq_left hb.le] using hlen
  obtain ⟨rest, hrest, _⟩ := foldl_append_singleton_suffix next (prefs.drop b) out
  have hfull : meteredOutcome t n prefs = out ++ rest := by
    conv_lhs => rw [← List.take_append_drop b prefs]
    simpa only [meteredOutcome, out, List.foldl_append, next] using hrest
  rw [hfull, List.getElem?_append_left (by omega : a < out.length)] at ha
  have hrecent : (out.drop (out.length - t))[a - (out.length - t)]? = some (some s) := by
    simpa only [List.getElem?_drop, Nat.add_sub_of_le (by omega : out.length - t ≤ a)] using ha
  exact hfresh (List.mem_filterMap.mpr ⟨some s, List.mem_of_getElem? hrecent, rfl⟩)

/-- **Window condition for metered parking functions.** Number the cars $1, \dots, m$ and the
spots $1, \dots, n$, and let $a_k$ be the preferred spot of car $k$. If $(a_1, \dots, a_m)$ is a
$t$-metered $(m, n)$-parking function, then for every $i$ with $1 \le i \le n$ and every $j$ with
$1 \le j \le m - t$ (truncated subtraction, so there is no such $j$ when $m \le t$),
$$t + 1 + i \le \#\{k : j \le k \le j + t,\ a_k \le i\} + n,$$
that is, at least $t + 1 - n + i$ of the cars $j, \dots, j + t$ prefer one of the spots
$1, \dots, i$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Proposition 1 (`integers-2025-A73-prop-1`). -/
public theorem metered_window_count_ge {m n t : ℕ} {f : Fin m → Fin n}
    (hf : IsMeteredParkingFunction t f) (i j : ℕ) (hi : i ∈ Finset.Icc 1 n)
    (hj : j ∈ Finset.Icc 1 (m - t)) :
    t + 1 + i ≤
      (Finset.univ.filter fun k : Fin m =>
          j ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j + t ∧ (f k : ℕ) + 1 ≤ i).card + n := by
  obtain ⟨_, hin⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hjpos, hjend⟩ := Finset.mem_Icc.mp hj
  let window := Finset.univ.filter fun k : Fin m => j ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j + t
  have hcard : window.card = t + 1 := by
    calc
      window.card = (Finset.Icc j (j + t)).card := by
        refine Finset.card_bij (fun k _ => (k : ℕ) + 1) ?_ ?_ ?_
        · intro k hk
          exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2
        · intro a _ b _ h
          exact Fin.ext (Nat.add_right_cancel h)
        · intro k hk
          obtain ⟨hjk, hkt⟩ := Finset.mem_Icc.mp hk
          refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp; omega⟩
          simp only [window, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      _ = t + 1 := by rw [Nat.card_Icc]; omega
  let low (k : Fin m) := (f k : ℕ) + 1 ≤ i
  suffices h : t + 1 + i ≤ (window.filter low).card + n by
    simpa only [window, low, Finset.filter_filter, and_assoc] using h
  by_cases ht : t = 0
  · -- In a singleton window the bound is nontrivial only at the last threshold.
    by_cases hi' : i = n
    · have hall : window.filter low = window := Finset.filter_eq_self.mpr fun k _ => by
        simpa only [low, hi'] using Nat.succ_le_of_lt (f k).isLt
      rw [hall, hcard, hi']
    · omega
  let prefs := List.ofFn fun k => (f k : ℕ)
  have hindex (k : Fin m) : (k : ℕ) < prefs.length := by simp [prefs]
  have hsuccess (k : Fin m) : ∃ s, (meteredOutcome t n prefs)[(k : ℕ)]? = some (some s) := by
    have hsome : ((meteredOutcome t n prefs)[(k : ℕ)]?).isSome := by
      rw [getElem?_meteredOutcome prefs (hindex k)]
      rfl
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (hf o (List.mem_of_getElem? ho))
    exact ⟨s, ho.trans (congrArg some hs)⟩
  choose spot hspot using hsuccess
  have hspec (k : Fin m) := meteredOutcome_spot_spec (hindex k) (hspot k)
  have hne {a b : Fin m} (ha : a ∈ window) (hb : b ∈ window) (hab : (a : ℕ) < b) :
      spot a ≠ spot b := by
    have hja := (Finset.mem_filter.mp ha).2.1
    have hbt := (Finset.mem_filter.mp hb).2.2
    intro heq
    exact (hspec b).2.2 a hab (by omega) (heq ▸ hspot a)
  -- The high-preference cars inject into the zero-based spots in `[i, n)`.
  have hhigh : (window.filter fun k => ¬ low k).card ≤ (Finset.Ico i n).card := by
    refine Finset.card_le_card_of_injOn spot ?_ ?_
    · intro k hk
      have hnot := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
      have hle : (f k : ℕ) ≤ spot k := by simpa [prefs] using (hspec k).1
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by dsimp [low] at hnot; omega, (hspec k).2.1⟩)
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
      rcases lt_trichotomy (a : ℕ) (b : ℕ) with hab | hab | hab
      · exact (hne ha' hb' hab heq).elim
      · exact Fin.ext hab
      · exact (hne hb' ha' hab heq.symm).elim
  rw [Nat.card_Ico] at hhigh
  have hsplit := Finset.card_filter_add_card_filter_not (s := window) low
  omega

/-- **Number of metered parking functions.** For natural numbers $t$, $m$ and $n$,
$\mathrm{mpf}_{m,n}(t)$ is the number of $t$-metered $(m, n)$-parking functions, that is, of maps
$f$ from the $m$ cars $\{0, \dots, m-1\}$ to the $n$ spots $\{0, \dots, n-1\}$ under which every
car parks in the $t$-metered parking scheme.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Section 1 (definition and the notation
`mpf_{m,n}(t)`). -/
public def meteredParkingCount (t m n : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin m → Fin n => IsMeteredParkingFunction t f).card

/-- **1-metered parking functions with two cars and two spots.** The number of $1$-metered
$(2, 2)$-parking functions is $\mathrm{mpf}_{2,2}(1) = 3$.

This is an entry of the source's Table 1.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Table 1. -/
public theorem meteredParkingCount_one_two_two : meteredParkingCount 1 2 2 = 3 := by decide

namespace meteredParkingCount_eq_zero

-- Before a spot can be reused, all successful outcomes are distinct. The meter remembers
-- the whole history if it covers either the street or all preceding arrivals.
private theorem successful_spots {n t : ℕ} (prefs : List ℕ) (hmem : n ≤ t ∨ prefs.length ≤ t + 1)
    (hsuccess : none ∉ meteredOutcome t n prefs) :
    ∃ spots : List ℕ, meteredOutcome t n prefs = spots.map some ∧
      spots.length = prefs.length ∧ spots.Nodup ∧ spots ⊆ List.range n := by
  induction prefs using List.reverseRecOn with
  | nil => exact ⟨[], rfl, rfl, List.nodup_nil, by simp⟩
  | append_singleton prefs a ih =>
    let out := meteredOutcome t n prefs
    let next := (List.range' a (n - a)).find?
      (fun s => decide (s ∉ (out.drop (out.length - t)).filterMap id))
    have hstep : meteredOutcome t n (prefs ++ [a]) = out ++ [next] := by
      simp [meteredOutcome, List.foldl_append, out, next]
    rw [hstep] at hsuccess ⊢
    have hmem' : n ≤ t ∨ prefs.length ≤ t := by
      simpa only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using hmem
    obtain ⟨spots, hspots, hlen, hnodup, hsub⟩ :=
      ih (hmem'.imp_right (·.trans (Nat.le_succ t))) fun h => hsuccess (List.mem_append_left _ h)
    have hcap : spots.length ≤ n := by simpa using hnodup.length_le_of_subset hsub
    have hdrop : spots.length - t = 0 := by omega
    have hnext : next ≠ none := fun h => hsuccess (by simp [h])
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hnext
    have hfresh : s ∉ spots := by
      simpa [hdrop, out, hspots, List.filterMap_map] using List.find?_some hs
    have hrange := List.mem_range'_1.mp (List.mem_of_find?_eq_some hs)
    refine ⟨spots ++ [s], ?_, by simp [hlen], ?_, ?_⟩
    · simp [out, hspots, hs]
    · simpa [List.nodup_append, hnodup] using fun x hx => ne_of_mem_of_not_mem hx hfresh
    · exact List.append_subset.mpr ⟨hsub, by simpa using (show s < n by omega)⟩

end meteredParkingCount_eq_zero

/-- Until the first meter expires, a successful parking history lists distinct spots on the
street, one for each arrival. -/
public theorem meteredOutcome_distinct_of_length_le {n t : ℕ} (prefs : List ℕ)
    (hlen : prefs.length ≤ t + 1) (hs : none ∉ meteredOutcome t n prefs) :
    ∃ spots : List ℕ, meteredOutcome t n prefs = spots.map some ∧
      spots.length = prefs.length ∧ spots.Nodup ∧ spots ⊆ List.range n :=
  meteredParkingCount_eq_zero.successful_spots prefs (Or.inr hlen) hs

/-- **Vanishing of metered parking counts.** Let $m, n, t$ be natural numbers with $m > n$ and
$t \ge n$. Then there are no $t$-metered $(m, n)$-parking functions, that is,
$\mathrm{mpf}_{m,n}(t) = 0$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Proposition 2 (`integers-2025-A73-prop-2`). -/
public theorem meteredParkingCount_eq_zero {m n t : ℕ} (hmn : n < m) (htn : n ≤ t) :
    meteredParkingCount t m n = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro f _ hf
  obtain ⟨spots, _, hlen, hnodup, hsub⟩ :=
    meteredParkingCount_eq_zero.successful_spots _ (Or.inl htn) (fun h => hf none h rfl)
  have hcap := hnodup.length_le_of_subset hsub
  simp only [List.length_range, List.length_ofFn] at hcap hlen
  omega

/-- **Lucky cars in the metered scheme.** For natural numbers $t$, $m$, $n$ and a preference
function $f : \{0, \dots, m - 1\} \to \{0, \dots, n - 1\}$ (car $i$ prefers spot $f(i)$), the
lucky count of $f$ under the $t$-metered parking scheme on $n$ spots is the number of cars $i$
that park in their preferred spot $f(i)$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Section 2 (`lucky(α)`). -/
public def meteredLuckyCount {m n : ℕ} (t : ℕ) (f : Fin m → Fin n) : ℕ :=
  ((List.ofFn fun i => (f i : ℕ)).zip (meteredOutcome t n (List.ofFn fun i => (f i : ℕ)))).countP
    fun p => decide (p.2 = some p.1)

private theorem length_meteredOutcome (t n : ℕ) (prefs : List ℕ) :
    (meteredOutcome t n prefs).length = prefs.length := by
  obtain ⟨tail, htail, hlen⟩ := foldl_append_singleton_suffix
    (fun (out : List (Option ℕ)) a => (List.range' a (n - a)).find?
      (fun s => decide (s ∉ (out.drop (out.length - t)).filterMap id))) prefs []
  simpa only [meteredOutcome, htail, List.nil_append] using hlen

/-- **Metered outcomes on a prefix.** If `i` is at most the number of preferences, the outcome
of the first `i` arrivals agrees with the prefix of length `i` of the full outcome. -/
public theorem meteredOutcome_take (t n i : ℕ) (prefs : List ℕ) (hi : i ≤ prefs.length) :
    meteredOutcome t n (prefs.take i) = (meteredOutcome t n prefs).take i := by
  let out := meteredOutcome t n (prefs.take i)
  obtain ⟨tail, htail, _⟩ := foldl_append_singleton_suffix
    (fun (hist : List (Option ℕ)) a => (List.range' a (n - a)).find?
      (fun s => decide (s ∉ (hist.drop (hist.length - t)).filterMap id))) (prefs.drop i) out
  have hfull : meteredOutcome t n prefs = out ++ tail := by
    conv_lhs => rw [← List.take_append_drop i prefs]
    simpa only [meteredOutcome, List.foldl_append, out] using htail
  have hlen : out.length = i := by
    simp only [out, length_meteredOutcome, List.length_take, min_eq_left hi]
  change out = (meteredOutcome t n prefs).take i
  rw [hfull, ← hlen, List.take_append_of_le_length le_rfl, List.take_length]

private theorem meteredLuckyCount_eq_iff {m n t : ℕ} (f : Fin m → Fin n) :
    meteredLuckyCount t f = m ↔
      ∀ i : Fin m, (meteredOutcome t n (List.ofFn fun j => (f j).val))[i.val]? =
        some (some (f i).val) := by
  let prefs := List.ofFn fun i => (f i).val
  let out := meteredOutcome t n prefs
  have hpref (i : Fin m) : prefs[i.val]? = some (f i).val := by
    simp [prefs, i.isLt]
  have hlen : (prefs.zip out).length = m := by
    simp [out, prefs, length_meteredOutcome]
  calc
    meteredLuckyCount t f = m ↔
        (prefs.zip out).countP (fun p => decide (p.2 = some p.1)) = (prefs.zip out).length := by
      rw [hlen, meteredLuckyCount]
    _ ↔ _ := by
      rw [List.countP_eq_length]
      constructor
      · intro h i
        have hi : i.val < out.length := by simp [out, prefs, length_meteredOutcome]
        have hget : (prefs.zip out)[i.val]? = some ((f i).val, out[i.val]) :=
          List.getElem?_zip_eq_some.mpr ⟨hpref i, List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩⟩
        exact List.getElem?_eq_some_iff.mpr
          ⟨hi, of_decide_eq_true (h _ (List.mem_of_getElem? hget))⟩
      · intro h p hp
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
        obtain ⟨hleft, hright⟩ := List.getElem?_zip_eq_some.mp hj
        obtain ⟨hjlt, _⟩ := List.getElem?_eq_some_iff.mp hleft
        let i : Fin m := ⟨j, by simpa [prefs] using hjlt⟩
        have ha := Option.some.inj (hleft.symm.trans (hpref i))
        have hb := Option.some.inj (hright.symm.trans (h i))
        exact decide_eq_true (hb.trans (congrArg some ha.symm))

/-- **All cars are lucky exactly when nearby preferences differ.** For natural numbers $t$, $m$,
$n$ and a preference map on $m$ cars and $n$ spots, every car parks in its preferred spot in the
$t$-metered scheme if and only if cars at a positive index distance of at most $t$ have different
preferences. -/
public theorem metered_all_lucky_iff {m n t : ℕ} (f : Fin m → Fin n) :
    (IsMeteredParkingFunction t f ∧ meteredLuckyCount t f = m) ↔
      ∀ i j : Fin m, i.val < j.val → j.val ≤ i.val + t → f i ≠ f j := by
  let prefs := List.ofFn fun i => (f i).val
  have hlen : prefs.length = m := List.length_ofFn
  constructor
  · rintro ⟨_, h⟩ i j hij hdist heq
    have hall := (meteredLuckyCount_eq_iff f).mp h
    have hj : j.val < prefs.length := by rw [hlen]; exact j.isLt
    exact (meteredOutcome_spot_spec hj (hall j)).2.2 i.val hij hdist (heq ▸ hall i)
  · intro h
    have steps (j : ℕ) (hj : j < m) :
        (meteredOutcome t n prefs)[j]? = some (some (f ⟨j, hj⟩).val) := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        let out := meteredOutcome t n (prefs.take j)
        have hj' : j < prefs.length := hlen ▸ hj
        have outlen : out.length = j := by
          simp only [out, length_meteredOutcome, List.length_take, min_eq_left hj'.le]
        have free : (f ⟨j, hj⟩).val ∉ (out.drop (out.length - t)).filterMap id := by
          intro hmem
          obtain ⟨o, ho, heq⟩ := List.mem_filterMap.mp hmem
          obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp ho
          rw [List.getElem?_drop, outlen] at ha
          let i := j - t + a
          obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp ha
          have hij : i < j := by simpa only [outlen] using hi
          have him : i < m := hij.trans hj
          have hout : out[i]? = some o := ha
          change (meteredOutcome t n (prefs.take j))[i]? = some o at hout
          rw [meteredOutcome_take t n j prefs hj'.le, List.getElem?_take_of_lt hij] at hout
          have hslot := Option.some.inj (hout.symm.trans (ih i hij him))
          have hp : f ⟨i, him⟩ = f ⟨j, hj⟩ := Fin.ext (Option.some.inj (hslot.symm.trans heq))
          exact h ⟨i, him⟩ ⟨j, hj⟩ hij (by dsimp [i]; omega) hp
        rw [getElem?_meteredOutcome prefs hj']
        have hp : prefs[j] = (f ⟨j, hj⟩).val := by simp [prefs]
        rw [hp, Option.some.injEq, List.find?_range'_eq_some]
        refine ⟨decide_eq_true free, List.mem_range'_1.mpr ⟨le_rfl, ?_⟩, fun a ha hab => ?_⟩
        · have := (f ⟨j, hj⟩).isLt
          omega
        · exact (not_lt_of_ge ha hab).elim
    refine ⟨?_, (meteredLuckyCount_eq_iff f).mpr fun i => steps i.val i.isLt⟩
    intro o ho
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ho
    obtain ⟨hjm, _⟩ := List.getElem?_eq_some_iff.mp hj
    have hjm' : j < m := by simpa only [length_meteredOutcome, List.length_ofFn] using hjm
    rw [Option.some.inj (hj.symm.trans (steps j hjm'))]
    exact Option.some_ne_none _

private def MeterSeparated {m n : ℕ} (t : ℕ) (f : Fin m → Fin n) : Prop :=
  ∀ i j : Fin m, i.val < j.val → j.val ≤ i.val + t → f i ≠ f j

private instance {m n : ℕ} (t : ℕ) (f : Fin m → Fin n) : Decidable (MeterSeparated t f) := by
  unfold MeterSeparated
  infer_instance

private def recentIndex (m t : ℕ) (j : Fin (min m t)) : Fin m :=
  ⟨m - t + j.val, by have := j.isLt; omega⟩

private def recentPreferences {m n : ℕ} (t : ℕ) (f : Fin m → Fin n) : Finset (Fin n) :=
  Finset.univ.image fun j => f (recentIndex m t j)

private theorem card_recentPreferences {m n t : ℕ} {f : Fin m → Fin n}
    (h : MeterSeparated t f) : (recentPreferences t f).card = min m t := by
  unfold recentPreferences
  rw [Finset.card_image_of_injective _, Finset.card_univ, Fintype.card_fin]
  intro i j heq
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact (h (recentIndex m t i) (recentIndex m t j) (by dsimp [recentIndex]; omega)
      (by dsimp [recentIndex]; omega) heq).elim
  · exact hij
  · exact (h (recentIndex m t j) (recentIndex m t i) (by dsimp [recentIndex]; omega)
      (by dsimp [recentIndex]; omega) heq.symm).elim

private theorem meterSeparated_snoc_iff {m n t : ℕ} (f : Fin m → Fin n) (b : Fin n) :
    MeterSeparated t (Fin.snoc f b) ↔ MeterSeparated t f ∧ b ∉ recentPreferences t f := by
  constructor
  · intro h
    refine ⟨fun i j hij hdist => ?_, ?_⟩
    · simpa using h i.castSucc j.castSucc hij hdist
    · intro hb
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
      have hd := j.isLt
      have hne := h (recentIndex m t j).castSucc (Fin.last m)
        (recentIndex m t j).isLt (by simp [recentIndex]; omega)
      exact hne (by simpa using hj)
  · rintro ⟨h, hb⟩ i j
    let g : Fin (m + 1) → Fin n := Fin.snoc f b
    refine Fin.lastCases (motive := fun j => i.val < j.val → j.val ≤ i.val + t →
      g i ≠ g j) ?_ (fun j => ?_) j
    · intro hlt hdist heq
      have hlt' : i.val < m := hlt
      let x : Fin (min m t) := ⟨i.val - (m - t), by change m ≤ i.val + t at hdist; omega⟩
      have hix : (recentIndex m t x).castSucc = i := by
        apply Fin.ext
        change m ≤ i.val + t at hdist
        dsimp [recentIndex, x]
        omega
      apply hb
      refine Finset.mem_image.mpr ⟨x, Finset.mem_univ _, ?_⟩
      rw [← hix] at heq
      simpa [g] using heq
    · intro hlt hdist
      have hi : i.val < m := hlt.trans j.isLt
      let a : Fin m := ⟨i.val, hi⟩
      have ha : a.castSucc = i := Fin.ext rfl
      rw [← ha]
      simpa [g] using h a j hlt hdist

private theorem card_meterSeparated_succ (m n t : ℕ) :
    Fintype.card {f : Fin (m + 1) → Fin n // MeterSeparated t f} =
      Fintype.card {f : Fin m → Fin n // MeterSeparated t f} * (n - min m t) := by
  classical
  let S := {f : Fin m → Fin n // MeterSeparated t f}
  let B (f : S) := {b : Fin n // b ∉ recentPreferences t f.val}
  let assemble (p : Σ f : S, B f) : {f : Fin (m + 1) → Fin n // MeterSeparated t f} :=
    ⟨Fin.snoc p.1.val p.2.val, (meterSeparated_snoc_iff _ _).mpr ⟨p.1.property, p.2.property⟩⟩
  have hinj : Function.Injective assemble := by
    rintro ⟨f, b⟩ ⟨g, c⟩ h
    have hs := congrArg Subtype.val h
    have hfg : f = g := Subtype.ext (by
      simpa only [assemble, Fin.init_snoc] using
        (congrArg (fun k : Fin (m + 1) → Fin n => Fin.init k) hs))
    subst g
    have hbc : b = c := Subtype.ext (by
      simpa only [assemble, Fin.snoc_last] using congrFun hs (Fin.last m))
    subst c
    rfl
  have hsurj : Function.Surjective assemble := by
    intro f
    have h := (meterSeparated_snoc_iff (Fin.init f.val) (f.val (Fin.last m))).mp
      (by rw [Fin.snoc_init_self]; exact f.property)
    exact ⟨⟨⟨Fin.init f.val, h.1⟩, ⟨f.val (Fin.last m), h.2⟩⟩,
      Subtype.ext (Fin.snoc_init_self f.val)⟩
  let e := Equiv.ofBijective assemble ⟨hinj, hsurj⟩
  have hB (f : S) : Fintype.card (B f) = n - min m t := by
    rw [Fintype.card_subtype, Finset.filter_notMem_eq_sdiff,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_recentPreferences f.property]
  rw [Fintype.card_congr e.symm, Fintype.card_sigma]
  simp only [hB, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  congr 1

private theorem card_meterSeparated_add (r n t : ℕ) :
    Fintype.card {f : Fin (t + r) → Fin n // MeterSeparated t f} =
      n.descFactorial t * (n - t) ^ r := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, pow_zero, mul_one]
    let e : {f : Fin t → Fin n // MeterSeparated t f} ≃ (Fin t ↪ Fin n) :=
      { toFun := fun f => ⟨f.val, by
          intro i j heq
          rcases lt_trichotomy i.val j.val with h | h | h
          · exact (f.property i j h (by have := j.isLt; omega) heq).elim
          · exact Fin.ext h
          · exact (f.property j i h (by have := i.isLt; omega) heq.symm).elim⟩
        invFun := fun f =>
          ⟨f, fun i j hij _ heq => (ne_of_lt hij) (congrArg Fin.val (f.injective heq))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  | succ r ih =>
    rw [← Nat.add_assoc, card_meterSeparated_succ, ih, min_eq_right (by omega : t ≤ t + r),
      pow_succ, mul_assoc]

/-- **Metered parking functions in which every car is lucky.** Let $m \ge 2$, $n \ge 2$ and
$t \le m - 1$. The number of $t$-metered $(m, n)$-parking functions in which every car parks in
its preferred spot is $n(n-1)\cdots(n-t+1) \cdot (n-t)^{m-t}$, where the falling factorial
$n(n-1)\cdots(n-t+1)$ has $t$ factors (it equals $1$ for $t = 0$ and $0$ for $t > n$).

The source's companion formula (12) for exactly one lucky car is not stated: it is false as
printed when $m > n + 1$ (for $n = 2$, $m = 4$, $t = 1$ the count is $0$, while the formula
$(t-1)!\,(n-m+1)\,t^{m-t}$ gives $-1$).

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Proposition 8, Equation (13)
(`integers-2025-A73-prop-8`). -/
public theorem metered_all_lucky_card {m n t : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (ht : t ≤ m - 1) :
    (Finset.univ.filter fun f : Fin m → Fin n =>
        IsMeteredParkingFunction t f ∧ meteredLuckyCount t f = m).card =
      n.descFactorial t * (n - t) ^ (m - t) := by
  classical
  -- The count works for every `n`; retain the lower bound in the source statement.
  have _ := hn
  have htm : t ≤ m := by omega
  rw [← Fintype.card_subtype]
  let e : {f : Fin m → Fin n // IsMeteredParkingFunction t f ∧ meteredLuckyCount t f = m} ≃
      {f : Fin m → Fin n // MeterSeparated t f} :=
    Equiv.subtypeEquivRight fun f => metered_all_lucky_iff f
  rw [Fintype.card_congr e]
  have h := card_meterSeparated_add (m - t) n t
  rw [Nat.add_sub_of_le htm] at h
  exact h

/-- **One step of the lace decomposition.** Given a list of blocks (each a list of natural
numbers) and a natural number $a$: if the last block is $(p)$ with $a = p$, or the last block has
at least two entries and ends with $e$ where $a = e + 1$, then $a$ is appended to the last block;
otherwise, including when there is no block, a new block $(a)$ is added at the end.

Applied to a list of laces, where a lace is $(p)$ or $(p, p, p+1, \dots, p+\ell-2)$ for some
natural number $p$ and some length $\ell \ge 2$, this extends the last lace exactly when the
result is again a lace.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Section 3 (definitions of a lace and of the lace
decomposition). -/
public def laceStep (acc : List (List ℕ)) (a : ℕ) : List (List ℕ) :=
  match acc.getLast? with
  | some [p] => if a = p then acc.dropLast ++ [[p, a]] else acc ++ [[a]]
  | some l@(_ :: _ :: _) =>
      if a = l.getLastD 0 + 1 then acc.dropLast ++ [l ++ [a]] else acc ++ [[a]]
  | _ => acc ++ [[a]]

/-- **Lace decomposition.** A lace is a sequence of natural numbers of the form $(p)$ or
$(p, p, p+1, \dots, p+\ell-2)$ for some natural number $p$ and some length $\ell \ge 2$. The lace
decomposition of a finite sequence $(a_1, \dots, a_k)$ of natural numbers is its partition into
blocks of consecutive entries built greedily from left to right: starting with no blocks, each
entry $a_i$ in turn is appended to the last block if the result is again a lace, and otherwise
starts a new block $(a_i)$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Section 3 (definitions of a lace and of the lace
decomposition). -/
public def laceDecomposition (l : List ℕ) : List (List ℕ) :=
  l.foldl laceStep []

/-- **Examples of lace decompositions.** The lace decomposition of $(3, 3, 3, 3, 4, 6)$ is
$((3, 3), (3, 3, 4), (6))$, and the lace decomposition of $(4, 1, 2, 2, 3, 4, 5, 5, 1, 2)$ is
$((4), (1), (2, 2, 3, 4, 5), (5), (1), (2))$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Section 3, example after the definition of the lace
decomposition. -/
public theorem laceDecomposition_examples :
    laceDecomposition [3, 3, 3, 3, 4, 6] = [[3, 3], [3, 3, 4], [6]] ∧
      laceDecomposition [4, 1, 2, 2, 3, 4, 5, 5, 1, 2] =
        [[4], [1], [2, 2, 3, 4, 5], [5], [1], [2]] := by decide

/-- **Parking-function shuffles.** Let $m'$, $n$, $k$ be natural numbers and let
$\pi : \{0, \dots, m' - 1\} \to \{0, \dots, n - 1\}$, with one-based letters $w_i = \pi(i) + 1$.
Then $\pi$ is a parking-function shuffle with parameters $(m', n, k)$ when all of the following
hold: no letter $w_i$ equals $k$; exactly $\max(m' + k - n, 0)$ letters satisfy $w_i < k$;
exactly $\max(n - k, 0)$ letters satisfy $w_i > k$; for every $s$ with $1 \le s \le k - 1$, at
most $k - s$ letters satisfy $s \le w_i \le k - 1$; and for every $s$ with $k + 1 \le s \le n$, at
most $n + 1 - s$ letters satisfy $w_i \ge s$.

With $m = m' + 1$, the word $(w_0, \dots, w_{m'-1})$ plays the role of the source's
$(\pi_2, \dots, \pi_m)$, and the conditions express membership in the source's set
$\mathrm{Sh}_m(k - 1, n - k)$ of shuffles of a parking function of $m - n + k - 1$ cars on
$k - 1$ spots (the letters below $k$) with a parking function of length $n - k$ shifted up by
$k$ (the letters above $k$): parking-function membership does not depend on the order of the
letters, and the last two conditions are the usual counting criterion for every car to park.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Section 4, Definition of `(m, n)`-parking function
shuffles (`Sh_m(k - 1, n - k)`). -/
public def IsParkingShuffle (m' n k : ℕ) (π : Fin m' → Fin n) : Prop :=
  (∀ i, (π i : ℕ) + 1 ≠ k) ∧
    (Finset.univ.filter fun i => (π i : ℕ) + 1 < k).card = m' + 1 + k - n - 1 ∧
    (Finset.univ.filter fun i => k < (π i : ℕ) + 1).card = n - k ∧
    (∀ j < k - 1, (Finset.univ.filter fun i => j ≤ (π i : ℕ) ∧ (π i : ℕ) < k - 1).card ≤
      k - 1 - j) ∧
    ∀ j ∈ Finset.Ico k n, (Finset.univ.filter fun i => j ≤ (π i : ℕ)).card ≤ n - j

/-- Membership in the parking-function shuffle set is decidable.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Section 4 (`Sh_m(k - 1, n - k)`). -/
public instance instDecidableIsParkingShuffle (m' n k : ℕ) (π : Fin m' → Fin n) :
    Decidable (IsParkingShuffle m' n k π) := by
  unfold IsParkingShuffle
  infer_instance

/-- **An example of a parking-function shuffle.** The word $(2, 6, 1, 0, 6, 1)$ with entries
in $\{0, \dots, 7\}$, which is $(3, 7, 2, 1, 7, 2)$ in one-based values, is a
$(7, 8)$-parking-function shuffle with parameter $k = 6$, that is, it lies in
$\mathrm{Sh}_7(5, 2)$. In one-based values it is a shuffle of the parking function
$(3, 2, 1, 2)$ with $4$ cars and $5$ spots and of $(7, 7) = (1, 1) + (6, 6)$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Section 4, Example 5. -/
public theorem isParkingShuffle_example :
    IsParkingShuffle 6 8 6 ![2, 6, 1, 0, 6, 1] := by
  unfold IsParkingShuffle
  decide

/-- **Parking-function shuffles and the first entry.** Let $1 \le m \le n$ and $1 \le k \le n$,
and let $w = (w_1, \dots, w_{m-1})$ be a word with entries in $\{0, \dots, n-1\}$. Then the set
of spots $j \in \{0, \dots, n-1\}$ for which $(j, w_1, \dots, w_{m-1})$ is a partial parking
function with $m$ cars and $n$ spots equals $\{0, \dots, k-1\}$ if and only if $w$ lies in the
set $\mathrm{Sh}_m(k - 1, n - k)$ of $(m, n)$-parking-function shuffles with parameter $k$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Theorem 3 (`integers-2025-A73-thm-3`), with
Definition 6 (the sets `A^n`). -/
public theorem firstEntrySet_eq_iff_isParkingShuffle {m' n k : ℕ} (hmn : m' + 1 ≤ n)
    (hk : k ∈ Finset.Icc 1 n) (π : Fin m' → Fin n) :
    (Finset.univ.filter fun j : Fin n => IsPartialParkingFunction (m' + 1) n (Fin.cons j π)) =
        Finset.univ.filter (fun j : Fin n => (j : ℕ) < k) ↔
      IsParkingShuffle m' n k π := by
  obtain ⟨hkpos, hkn⟩ := Finset.mem_Icc.mp hk
  let tailCount (t : ℕ) := (Finset.univ.filter fun i => t ≤ (π i : ℕ)).card
  have tailCount_zero : tailCount 0 = m' := by simp [tailCount]
  -- If no letter equals `k - 1`, the letters at least `t` split across that spot.
  have split (hgap : ∀ i, (π i : ℕ) + 1 ≠ k) (t : ℕ) (ht : t ≤ k - 1) :
      tailCount t =
        (Finset.univ.filter fun i => t ≤ (π i : ℕ) ∧ (π i : ℕ) < k - 1).card +
          tailCount k := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i => t ≤ (π i : ℕ)) (fun i => (π i : ℕ) < k - 1)
    simp only [Finset.filter_filter] at h
    have hhigh :
        (Finset.univ.filter fun i => t ≤ (π i : ℕ) ∧ ¬(π i : ℕ) < k - 1) =
          Finset.univ.filter (fun i => k ≤ (π i : ℕ)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hgap i
      omega
    rw [hhigh] at h
    exact h.symm
  rw [Finset.ext_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPartialParkingFunction_cons_iff,
    Fin.le_def]
  change ((∀ j : Fin n,
    (∀ t : Fin n, (if (t : ℕ) ≤ (j : ℕ) then 1 else 0) + tailCount t ≤ n - (t : ℕ)) ↔
      (j : ℕ) < k) ↔ _)
  constructor
  · intro h
    let last : Fin n := ⟨k - 1, by omega⟩
    have hlast := (h last).mpr (by change k - 1 < k; omega)
    -- When `k < n`, moving the first preference from `k - 1` to `k` changes
    -- only the inequality at threshold `k`, so that bound must be tight.
    have htight : tailCount k = n - k := by
      by_cases hlt : k < n
      · let next : Fin n := ⟨k, hlt⟩
        have hbound := hlast next
        change (if k ≤ k - 1 then 1 else 0) + tailCount k ≤ n - k at hbound
        simp only [ite_eq_right (show ¬k ≤ k - 1 by omega), zero_add] at hbound
        by_contra hne
        have hnext : (next : ℕ) < k := (h next).mp (by
          intro t
          change (if (t : ℕ) ≤ k then 1 else 0) + tailCount t ≤ n - (t : ℕ)
          by_cases ht : (t : ℕ) = k
          · simp only [ht, le_refl, ite_true]
            omega
          · have hsame : ((t : ℕ) ≤ k) ↔ ((t : ℕ) ≤ k - 1) := by omega
            simpa only [hsame] using hlast t)
        exact (lt_irrefl k) hnext
      · have hempty : (Finset.univ.filter fun i => k ≤ (π i : ℕ)) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun i _ hi => ?_
          have := (π i).isLt
          omega
        simp [tailCount, hempty, Nat.sub_eq_zero_of_le (le_of_not_gt hlt)]
    -- The threshold at `k - 1` has room for the prepended letter but no equal tail letter.
    have hprev : tailCount (k - 1) ≤ tailCount k := by
      have hbound := hlast last
      change (if k - 1 ≤ k - 1 then 1 else 0) + tailCount (k - 1) ≤ n - (k - 1) at hbound
      simp only [le_refl, ite_true] at hbound
      omega
    have hsubset : (Finset.univ.filter fun i => k ≤ (π i : ℕ)) ⊆
        Finset.univ.filter (fun i => k - 1 ≤ (π i : ℕ)) :=
      Finset.monotone_filter_right _ fun _ _ hi => (Nat.sub_le k 1).trans hi
    have heq := Finset.eq_of_subset_of_card_le hsubset hprev
    have hgap (i : Fin m') (hi : (π i : ℕ) + 1 = k) : False := by
      have hmem : i ∈ Finset.univ.filter (fun i => k - 1 ≤ (π i : ℕ)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [← heq] at hmem
      have := (Finset.mem_filter.mp hmem).2
      omega
    refine ⟨hgap, ?_, ?_, ?_, ?_⟩
    · have hsum := split hgap 0 (Nat.zero_le _)
      simp only [tailCount_zero, Nat.zero_le, true_and] at hsum
      have hlo (i : Fin m') : (π i : ℕ) + 1 < k ↔ (π i : ℕ) < k - 1 := by omega
      simp only [hlo]
      omega
    · simpa only [Nat.lt_succ_iff] using htight
    · intro t ht
      have hbound := hlast ⟨t, by omega⟩
      change (if t ≤ k - 1 then 1 else 0) + tailCount t ≤ n - t at hbound
      rw [ite_eq_left ht.le, split hgap t ht.le] at hbound
      omega
    · intro t ht
      obtain ⟨htk, htn⟩ := Finset.mem_Ico.mp ht
      have hbound := hlast ⟨t, htn⟩
      change (if t ≤ k - 1 then 1 else 0) + tailCount t ≤ n - t at hbound
      simpa only [ite_eq_right (show ¬t ≤ k - 1 by omega), zero_add] using hbound
  · rintro ⟨hgap, _, htight, hlow, hhigh⟩ j
    have hcount : tailCount k = n - k := by simpa only [Nat.lt_succ_iff] using htight
    constructor
    · intro hj
      by_contra! hkj
      have hbound := hj ⟨k, hkj.trans_lt j.isLt⟩
      change (if k ≤ (j : ℕ) then 1 else 0) + tailCount k ≤ n - k at hbound
      rw [ite_eq_left hkj, hcount] at hbound
      omega
    · intro hj t
      by_cases ht : k ≤ (t : ℕ)
      · simp only [ite_eq_right (show ¬(t : ℕ) ≤ (j : ℕ) by omega), zero_add]
        exact hhigh t (Finset.mem_Ico.mpr ⟨ht, t.isLt⟩)
      · have hfirst : (if (t : ℕ) ≤ (j : ℕ) then 1 else 0) ≤ 1 := by split <;> simp
        by_cases ht0 : (t : ℕ) = 0
        · simpa only [ht0, tailCount_zero, Nat.zero_le, ite_true, Nat.sub_zero, Nat.add_comm]
            using hmn
        have hsplit := split hgap t (by omega)
        by_cases htk : (t : ℕ) < k - 1
        · have := hlow t htk
          omega
        · have hempty : (Finset.univ.filter
              fun i => (t : ℕ) ≤ (π i : ℕ) ∧ (π i : ℕ) < k - 1).card = 0 := by
            rw [Finset.card_eq_zero]
            exact Finset.filter_eq_empty_iff.mpr fun _ _ hi => htk (hi.1.trans_lt hi.2)
          omega

end

end MetaMathlibExt
