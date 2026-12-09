/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import MathlibExt.Combinatorics.Enumerative.AntiBonacci
import Mathlib.Data.List.Infix

/-!
# Anti-Fibonacci numbers and the period-doubling word

The greedy construction takes two successive least unused positive integers and marks their
sum as used. The anti-Bonacci block construction describes the summands by omitting one
position from each interval of five. At block size two, the omitted positions satisfy the
same even/odd recursion as the complemented period-doubling word.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Iterates of the period-doubling substitution.** Write the period-doubling substitution
$a \mapsto ab$, $b \mapsto aa$ over the letters $a = 1$ and $b = 0$, so that it sends $1$ to $10$
and $0$ to $11$. The $n$-th period-doubling iterate is the word obtained by applying this
substitution $n$ times to the one-letter word $1$; the iterates begin $1$, $10$, $1011$,
$10111010$, and their limit is the period-doubling word (Walnut's PD).

The source's prose takes $a = 0$ and $b = 1$, but its Walnut definition `antifib`
(`PD[k]=@1` gives $9 + 10k$) and its displayed anti-Fibonacci numbers $0, 3, 9, 13, \ldots$ need
the first letter of PD to be $1$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public def periodDoublingWord : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => (periodDoublingWord n).flatMap fun c => if c = 1 then [1, 0] else [1, 1]

/-- **The period-doubling word.** For a natural number $k$, the letter at index $k$ (indices start
at $0$) of the period-doubling word is the letter at index $k$ of the word obtained by applying
the period-doubling substitution $1 \mapsto 10$, $0 \mapsto 11$ to the one-letter word $1$ a total
of $\lfloor \log_2 k \rfloor + 1$ times, where $\lfloor \log_2 0 \rfloor$ is taken to be $0$.
That word has length $2^{\lfloor \log_2 k \rfloor + 1}$, and
$k < 2^{\lfloor \log_2 k \rfloor + 1}$, so index $k$ is in bounds.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public def periodDoubling (k : ℕ) : ℕ := (periodDoublingWord (Nat.log 2 k + 1)).getD k 0

/-- **Length of the period-doubling iterates.** For every natural number $n$, the word obtained by
applying the period-doubling substitution $1 \mapsto 10$, $0 \mapsto 11$ to the one-letter word
$1$ a total of $n$ times has length $2^n$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public theorem length_periodDoublingWord (n : ℕ) : (periodDoublingWord n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∀ L : List ℕ, (L.flatMap fun c => if c = 1 then [1, 0] else [1, 1]).length =
        2 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons c L ihL =>
        simp only [List.flatMap_cons, List.length_append, ihL, List.length_cons]
        split_ifs <;> simp <;> omega
    rw [periodDoublingWord, h, ih, Nat.pow_succ, Nat.mul_comm]

private theorem periodDoublingWord_prefix_succ (n : ℕ) :
    periodDoublingWord n <+: periodDoublingWord (n + 1) := by
  induction n with
  | zero => exact ⟨[0], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t.flatMap fun c => if c = 1 then [1, 0] else [1, 1], ?_⟩
    change (periodDoublingWord n).flatMap (fun c => if c = 1 then [1, 0] else [1, 1]) ++ _ =
      (periodDoublingWord (n + 1)).flatMap (fun c => if c = 1 then [1, 0] else [1, 1])
    rw [← ht, List.flatMap_append]

private theorem periodDoublingWord_prefix {n m : ℕ} (h : n ≤ m) :
    periodDoublingWord n <+: periodDoublingWord m := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (periodDoublingWord_prefix_succ _)

/-- **Letters of the period-doubling iterates.** Let $w_m$ be the word obtained by applying the
period-doubling substitution $1 \mapsto 10$, $0 \mapsto 11$ to the one-letter word $1$ a total of
$m$ times. For all natural numbers $m$ and $k$ with $k < 2^m$, the letter of $w_m$ at index $k$
(indices start at $0$) equals the letter of the period-doubling word at index $k$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public theorem periodDoublingWord_getD {m k : ℕ} (hk : k < 2 ^ m) :
    (periodDoublingWord m).getD k 0 = periodDoubling k := by
  have hk' : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
  unfold periodDoubling
  have key : ∀ {a b : ℕ}, a ≤ b → k < 2 ^ a →
      (periodDoublingWord a).getD k 0 = (periodDoublingWord b).getD k 0 := by
    intro a b hab hka
    have hp := periodDoublingWord_prefix hab
    have hla : k < (periodDoublingWord a).length := by
      rw [length_periodDoublingWord]; exact hka
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hla,
      List.getElem?_eq_getElem (lt_of_lt_of_le hla hp.length_le), Option.getD_some]
    exact hp.getElem hla
  rcases le_total m (Nat.log 2 k + 1) with h | h
  · exact key h hk
  · exact (key h hk').symm

/-- **First letters of the period-doubling word.** The letters at indices $0, 1, \ldots, 7$ of the
period-doubling word (the fixed point of $1 \mapsto 10$, $0 \mapsto 11$ that starts with $1$) are
$1, 0, 1, 1, 1, 0, 1, 0$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public theorem periodDoubling_small :
    (List.range 8).map periodDoubling = [1, 0, 1, 1, 1, 0, 1, 0] := by
  decide +kernel

/-- **The anti-Fibonacci construction.** For each $n \ge 0$, entry $n$ of the construction is the
triple $(A_{n+1}, B_{n+1}, C_{n+1})$ of natural numbers together with the finite set $U_{n+1}$ of
values used so far. Entry $0$ is $(1, 2, 3)$ with $U_1 = \{1, 2, 3\}$. For $n \ge 1$, $A_{n+1}$ is
the least positive integer not in $U_n$, $B_{n+1}$ is the least positive integer not in
$U_n \cup \{A_{n+1}\}$, $C_{n+1} = A_{n+1} + B_{n+1}$, and
$U_{n+1} = U_n \cup \{A_{n+1}, B_{n+1}, C_{n+1}\}$.

The $C_n$ are the anti-Fibonacci numbers (OEIS A075326 without its initial $0$) and the missing
numbers $A_1, B_1, A_2, B_2, \dots$ are the non-anti-Fibonacci numbers $Y_1, Y_2, \dots$
(OEIS A249031).

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public def antiFibonacciState : ℕ → (ℕ × ℕ × ℕ) × Finset ℕ
  | 0 => ((1, 2, 3), {1, 2, 3})
  | n + 1 =>
    let s := (antiFibonacciState n).2
    let a := antiTribonacciMex s
    let b := antiTribonacciMex (insert a s)
    ((a, b, a + b), insert (a + b) (insert b (insert a s)))

/-- **First summands of the anti-Fibonacci construction.** For $n \ge 1$, $A_n$ is the first
entry of the $n$-th triple $(A_n, B_n, C_n)$ of the anti-Fibonacci construction: $A_1 = 1$, and
for $n \ge 2$, $A_n$ is the least positive integer that is not among the values $A_k$, $B_k$,
$C_k$ with $1 \le k < n$. At $n = 0$ the definition gives $A_0 = A_1 = 1$.

In the source's notation $A_n = Y_{2n-1}$, where $Y_1 < Y_2 < \dots$ are the non-anti-Fibonacci
numbers.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public def antiFibonacciA (n : ℕ) : ℕ := (antiFibonacciState (n - 1)).1.1

/-- **Second summands of the anti-Fibonacci construction.** For $n \ge 1$, $B_n$ is the second
entry of the $n$-th triple $(A_n, B_n, C_n)$ of the anti-Fibonacci construction: $B_1 = 2$, and
for $n \ge 2$, $B_n$ is the second smallest positive integer that is not among the values $A_k$,
$B_k$, $C_k$ with $1 \le k < n$. At $n = 0$ the definition gives $B_0 = B_1 = 2$.

In the source's notation $B_n = Y_{2n}$, where $Y_1 < Y_2 < \dots$ are the non-anti-Fibonacci
numbers.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public def antiFibonacciB (n : ℕ) : ℕ := (antiFibonacciState (n - 1)).1.2.1

/-- **Anti-Fibonacci numbers.** For $n \ge 1$, the anti-Fibonacci number $X_n = C_n$ is the third
entry of the $n$-th triple $(A_n, B_n, C_n)$ of the anti-Fibonacci construction, so
$C_n = A_n + B_n$ and $C_1 = 3$. At $n = 0$ the definition gives $C_0 = C_1 = 3$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public def antiFibonacciC (n : ℕ) : ℕ := (antiFibonacciState (n - 1)).1.2.2

/-- **First anti-Fibonacci and non-anti-Fibonacci numbers.** In the anti-Fibonacci construction
with triples $(A_n, B_n, C_n)$, the first four anti-Fibonacci numbers are $C_1 = 3$, $C_2 = 9$,
$C_3 = 13$ and $C_4 = 18$, and $(A_1, B_1) = (1, 2)$, $(A_2, B_2) = (4, 5)$,
$(A_3, B_3) = (6, 7)$ and $(A_4, B_4) = (8, 10)$.

Since $A_1, B_1, A_2, B_2, \dots$ are the non-anti-Fibonacci numbers, the first eight
non-anti-Fibonacci numbers are $1, 2, 4, 5, 6, 7, 8, 10$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Section 4. -/
public theorem antiFibonacci_small :
    (List.range 4).map (fun n => antiFibonacciC (n + 1)) = [3, 9, 13, 18] ∧
      (List.range 4).map (fun n => (antiFibonacciA (n + 1), antiFibonacciB (n + 1))) =
        [(1, 2), (4, 5), (6, 7), (8, 10)] := by
  decide +kernel

namespace zaslavsky_antiFibonacci

private theorem expanded_get (w : List ℕ) (j : ℕ) (hj : j < w.length) :
    (w.flatMap fun c => if c = 1 then [1, 0] else [1, 1]).getD (2 * j) 0 = 1 ∧
      (w.flatMap fun c => if c = 1 then [1, 0] else [1, 1]).getD (2 * j + 1) 0 =
        (if w.getD j 0 = 1 then 0 else 1) := by
  induction w generalizing j with
  | nil => simp at hj
  | cons x w ih =>
    cases j with
    | zero =>
      by_cases hx : x = 1 <;> simp [List.flatMap_cons, hx, List.getD]
    | succ j =>
      simp only [List.length_cons] at hj
      have h := ih j (by omega)
      by_cases hx : x = 1
      · simp only [List.flatMap_cons, if_pos hx]
        exact h
      · simp only [List.flatMap_cons, if_neg hx]
        exact h

-- Each letter gives a 1 in the even place and its complement in the odd place.
private theorem doubling_step (j : ℕ) :
    periodDoubling (2 * j) = 1 ∧
      periodDoubling (2 * j + 1) = (if periodDoubling j = 1 then 0 else 1) := by
  let m := Nat.log 2 j + 1
  have hj : j < 2 ^ m := Nat.lt_pow_succ_log_self (by decide) j
  have hodd : 2 * j + 1 < 2 ^ (m + 1) := by rw [pow_succ]; omega
  have h := expanded_get (periodDoublingWord m) j (by rwa [length_periodDoublingWord])
  change (periodDoublingWord (m + 1)).getD (2 * j) 0 = 1 ∧
    (periodDoublingWord (m + 1)).getD (2 * j + 1) 0 =
      (if (periodDoublingWord m).getD j 0 = 1 then 0 else 1) at h
  rw [periodDoublingWord_getD (show 2 * j < 2 ^ (m + 1) by omega),
    periodDoublingWord_getD hodd, periodDoublingWord_getD hj] at h
  exact h

-- The omitted zero-based position in each five-number interval is 2 or 3.
-- At even indices it is 2; at odd indices it swaps 2 and 3 from the parent interval.
private theorem omitted_add_doubling (omitted : ℕ → ℕ)
    (bounds : ∀ q, 2 ≤ omitted q ∧ omitted q < 4)
    (step : ∀ q, omitted q + q % 2 = 2 + min 2 ((q % 2 + 1) * 2 - omitted (q / 2)))
    (k : ℕ) :
    omitted k + periodDoubling k = 3 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let j := k / 2
    obtain ⟨hl, hu⟩ := bounds j
    have hh := step k
    change omitted k + k % 2 =
      2 + min 2 ((k % 2 + 1) * 2 - omitted j) at hh
    by_cases hrem : k % 2 = 0
    · have hk : k = 2 * j := by dsimp [j]; omega
      have hp : periodDoubling k = 1 := by rw [hk]; exact (doubling_step j).1
      have hm : min 2 ((k % 2 + 1) * 2 - omitted j) = 0 := by
        rw [hrem]
        change min 2 (2 - omitted j) = 0
        simp [Nat.sub_eq_zero_of_le hl]
      omega
    · have hrem' : k % 2 = 1 := by omega
      have hk : k = 2 * j + 1 := by dsimp [j]; omega
      have hj : j < k := by dsimp [j]; omega
      have hprev := ih j hj
      have hp : periodDoubling k = (if periodDoubling j = 1 then 0 else 1) := by
        rw [hk]
        exact (doubling_step j).2
      have hm : min 2 ((k % 2 + 1) * 2 - omitted j) =
          4 - omitted j := by
        rw [hrem']
        change min 2 (4 - omitted j) = 4 - omitted j
        exact min_eq_right (by omega)
      rw [hp]
      split <;> omega

-- The named construction begins with the first block already filled.
private theorem state_agrees (t : ℕ) :
    let p := (antiFibonacciState t).1
    [p.1, p.2.1] = (antiRecurrenceState [1, 1] (t + 1)).1 ∧
      p.2.2 = p.1 + p.2.1 ∧
      (antiFibonacciState t).2 = (antiRecurrenceState [1, 1] (t + 1)).2 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    obtain ⟨_, _, hs⟩ := ih
    rw [antiFibonacciState, antiRecurrenceState, hs]
    refine ⟨rfl, rfl, ?_⟩
    have insert_eq (s : Finset ℕ) (a b : ℕ) :
        insert (a + b) (insert b (insert a s)) =
          insert ((List.zipWith (· * ·) [1, 1] [a, b]).sum) (s ∪ [a, b].toFinset) := by
      ext x
      simp [or_assoc, or_left_comm, or_comm]
    exact insert_eq _ _ _

private abbrev greedyEntry (omitted : ℕ → ℕ) (i : ℕ) : ℕ :=
  5 * (i / 4) + (i % 4 + (if omitted (i / 4) ≤ i % 4 then 1 else 0)) + 1

private theorem summands {omitted : ℕ → ℕ}
    (entries : ∀ t, (antiRecurrenceState [1, 1] (t + 1)).1 =
      (List.range' (2 * t) 2).map (greedyEntry omitted)) (t : ℕ) :
    antiFibonacciA (t + 1) = greedyEntry omitted (2 * t) ∧
      antiFibonacciB (t + 1) = greedyEntry omitted (2 * t + 1) ∧
      antiFibonacciC (t + 1) = antiFibonacciA (t + 1) + antiFibonacciB (t + 1) := by
  obtain ⟨hab, hc, _⟩ := state_agrees t
  rw [entries t] at hab
  change _ = [greedyEntry omitted (2 * t), greedyEntry omitted (2 * t + 1)] at hab
  simp only [List.cons.injEq, and_true] at hab
  exact ⟨by simpa only [antiFibonacciA, Nat.add_sub_cancel] using hab.1,
    by simpa only [antiFibonacciB, Nat.add_sub_cancel] using hab.2,
    by simpa only [antiFibonacciA, antiFibonacciB, antiFibonacciC, Nat.add_sub_cancel] using hc⟩

private theorem entry_at_four (omitted : ℕ → ℕ) (k s : ℕ) (hs : s < 4) :
    greedyEntry omitted (4 * k + s) =
      5 * k + s + (if omitted k ≤ s then 1 else 0) + 1 := by
  simp only [greedyEntry, show (4 * k + s) / 4 = k by omega,
    show (4 * k + s) % 4 = s by omega, Nat.add_assoc]

end zaslavsky_antiFibonacci

open zaslavsky_antiFibonacci in
/-- **Zaslavsky's formulas for the anti-Fibonacci numbers.** Let $A_1 = 1$, $B_1 = 2$,
$C_1 = 3$, and for $n \ge 1$ let $A_{n+1} < B_{n+1}$ be the two smallest positive integers not
among $A_1, B_1, C_1, \ldots, A_n, B_n, C_n$ and $C_{n+1} = A_{n+1} + B_{n+1}$. Let
$\mathrm{PD}[0], \mathrm{PD}[1], \ldots$ be the letters of the period-doubling word, the fixed
point of $1 \mapsto 10$, $0 \mapsto 11$ starting with $1$. Then for every $k \ge 0$,
$C_{2k+1} = 10k + 3$, $C_{2k+2} = 10k + 8 + \mathrm{PD}[k]$, $A_{2k+1} = 5k + 1$,
$B_{2k+1} = 5k + 2$, $A_{2k+2} = 5k + 3 + \mathrm{PD}[k]$, and $B_{2k+2} = 5(k + 1)$.

In the source's notation the anti-Fibonacci numbers are $X_n = C_n$ and the
non-anti-Fibonacci numbers are $Y_{2n-1} = A_n$ and $Y_{2n} = B_n$, so the formulas read
$X_{2k+1} = 10k + 3$, $X_{2k+2} = 10k + 8 + \mathrm{PD}[k]$, $Y_{4k+1} = 5k + 1$,
$Y_{4k+2} = 5k + 2$, $Y_{4k+3} = 5k + 3 + \mathrm{PD}[k]$ and $Y_{4k+4} = 5(k + 1)$ (the
source's $Y_{4k} = 5k$ for $k \ge 1$). The source's prose writes the period-doubling word
over letters $a, b$ with $a = 0$, but its Walnut code and its values $X_2 = 9$ and $Y_3 = 4$
need $\mathrm{PD}[0] = 1$.

Source: Bosma, Bruin, Fokkink, Grube, Reuijl, and Tromp, *Using Walnut to Solve
Problems from the OEIS*, Journal of Integer Sequences 28 (2025), Article 25.3.8,
Theorem 11 (`jis-2025-25.3.8-thm-11`), due to Zaslavsky. -/
public theorem zaslavsky_antiFibonacci (k : ℕ) :
    antiFibonacciC (2 * k + 1) = 3 + 10 * k ∧
      antiFibonacciC (2 * k + 2) = 8 + 10 * k + periodDoubling k ∧
      antiFibonacciA (2 * k + 1) = 5 * k + 1 ∧ antiFibonacciB (2 * k + 1) = 5 * k + 2 ∧
      antiFibonacciA (2 * k + 2) = 5 * k + 3 + periodDoubling k ∧
      antiFibonacciB (2 * k + 2) = 5 * (k + 1) := by
  obtain ⟨omitted, bounds, step, entries⟩ := antiBonacci_two_omitted_positions
  obtain ⟨ha₀, hb₀, hc₀⟩ := summands (omitted := omitted) entries (2 * k)
  obtain ⟨ha₁, hb₁, hc₁⟩ := summands (omitted := omitted) entries (2 * k + 1)
  rw [show 2 * (2 * k) = 4 * k + 0 by omega, entry_at_four omitted k 0 (by decide)] at ha₀
  rw [show 2 * (2 * k) + 1 = 4 * k + 1 by omega, entry_at_four omitted k 1 (by decide)] at hb₀
  rw [show 2 * (2 * k + 1) = 4 * k + 2 by omega, entry_at_four omitted k 2 (by decide)] at ha₁
  rw [show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega, entry_at_four omitted k 3 (by decide)] at hb₁
  obtain ⟨hl, hu⟩ := bounds k
  have hp := omitted_add_doubling omitted bounds step k
  rw [if_neg (by omega : ¬ omitted k ≤ 0)] at ha₀
  rw [if_neg (by omega : ¬ omitted k ≤ 1)] at hb₀
  rw [if_pos (by omega : omitted k ≤ 3)] at hb₁
  split at ha₁ <;> exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end

end MetaMathlibExt
