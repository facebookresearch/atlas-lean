/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.DisjunctiveRadoNegative
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disjunctive Rado numbers for two very negative right-hand sides

For natural numbers $a \ge 3$ and $m \ge 4$ of the same parity, $a' = a + m - 3$, and integers
$c_2 \le c_1 < -(a'+3)(a-2)$, the least $R$ such that every two-colouring of $[1, R]$ has a
monochromatic solution of $x_1 + \dots + x_{m-2} + a x_{m-1} - x_m = c_j$ for $j = 1$ or $j = 2$
takes the four values of Dwivedi and Tripathi's Theorem 6 (`isLeast_disjRadoSet_pair`, stated
with `disjRadoSet` from `MathlibExt.Combinatorics.DisjunctiveRado`).

## Implementation notes

Write $d_j = a' - c_j$, so $d_1 \le d_2$. In the cases (4a) $d_2 \le d_1 + a'$ and (4d)
$d_2 \ge (a'+3) d_1$, the value is $(a'+3) d_1 + 1$: it bounds the number above as the Rado number
of the first equation alone (`isLeast_disjRadoSet_single`), and the three-block colouring of
`isLeast_disjRadoSet_single` avoids both equations on $[1, (a'+3) d_1]$. In case (4b),
$d_1 + a' < d_2 \le (a'+2) d_1$, the value is $(a'+2) d_1 + 1$, and the colouring that gives
$[d_1 + 1, (a'+2) d_1]$ one colour avoids both equations below it; in case (4c),
$(a'+2) d_1 < d_2 < (a'+3) d_1$, the value is $d_2 + 1$, and the three-block colouring
restricted to $[1, d_2]$ avoids both.

For the upper bounds of (4b) and (4c), every variable is shifted down by one, as in
`isLeast_disjRadoSet_single`, and a colouring of $[0, M]$ with no monochromatic solution of either
translated equation is shown impossible, where $M = (a'+2) d_1$ in (4b) and $M = d_2$ in (4c):

* the colours at $d_1$, $(a'+1) d_1$ and $(a'+2) d_1$ (the paper's Table 1), the case in which
  $1$ does not have the colour of $0$, and the claim that $1, \dots, \lfloor 2 d_1 / a' \rfloor$
  have the colour of $0$ follow the paper's proof;
* let $s + 1$ be the least value of the other colour. The first equation alone then forces a
  monochromatic solution unless $a'(s+1) > (a'-1) d_1$: the values $2 d_1$,
  $2 d_1 + a'(s+1)$ and $3 d_1 + a'(s+1)$ are forced, and the last two with zeros form a
  solution of one colour. So $d_1 \le 2s + 1$;
* in case (4b), the solution of the first equation with every variable $s + 1$ forces the colour
  of $0$ at $(a'+1)(s+1) + d_1$. If $d_2 \le (a'+1)(s+1) + d_1$, that value, and otherwise
  $(a'+2) d_1$, is $d_2$ plus a sum of the second equation's left-hand side with variables in
  $[0, s]$ (Proposition 4 of the paper, `exists_bounded_rep`), so the second equation has a
  monochromatic solution;
* in case (4c), the first equation forces the colour of $0$ at $d_2 - (a'+1) d_1$, which lies in
  $(d_1, 2 d_1)$, and that value is $d_1$ plus such a sum, so the first equation has a
  monochromatic solution.

The paper's proof of Theorem 6 ends case (4c) with the second equation and the interval
$[d_2, d_2 + (a'+1) K]$, which does not contain $d_2 - (a'+1) d_1$; the first equation, as above,
completes it. In case (4b) it shows that $0, \dots, d_1 - 1$ have one colour: when $s + 1 < d_1$,
it places $(a'+1)(s+1) + d_1$, which has the colour of $0$, among the values of $w$ in solutions
of the second equation with variables in $[0, s]$. For a fixed $d_2$ these values form
$[d_2, d_2 + (a'+1) s]$, which contains that point only when $d_2 \le (a'+1)(s+1) + d_1$. The
argument here, with the bound $a'(s+1) > (a'-1) d_1$ and the value $(a'+2) d_1$, replaces that step.
Nothing in it uses $m \le a$.

Helpers are private and undocumented.

## References

* S. Dwivedi and A. Tripathi, "On the Two-Color Disjunctive Rado Number for the Equations
  $\sum_{i=1}^{m-2} x_i + a x_{m-1} - x_m = c_j$, $j = 1, 2$", INTEGERS 25 (2025), Article A108:
  p. 4, Proposition 4 and Theorem 6, and pp. 4–9, the proof of Theorem 6.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.DisjunctiveRadoWanted

open Finset

/-! ### Forced colours on `[0, (a + k + 2) d]` -/

-- A solution with `x₁ = p` and every other variable equal to `q`.
private theorem two {k a d M : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d M χ) {p q w : ℕ}
    (hw : w = p + (a + k) * q + d) (hp : p ≤ M) (hq : q ≤ M) (hwM : w ≤ M) {e : Bool}
    (cp : χ p = e) (cq : χ q = e) (cw : χ w = e) : False :=
  hV.false_of_template (s₁ := 1) (s₂ := 0) (r := k) (p₁ := p) (p₂ := q) (q := q) (v := q)
    (w := w) (by omega) (by rw [hw]; ring) hp hq hq hq hwM cp cq cq cq cw

-- With the colour of `0` on all of `[0, s]`, where `a - 1 ≤ s`, a value `w ≥ d` of that colour
-- with `w - d ≤ s (a + n)` gives a monochromatic solution (Dwivedi and Tripathi's Proposition 4).
private theorem false_of_low {n a d M : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono n a d M χ)
    (ha : 3 ≤ a) (hn : 1 ≤ n) {s : ℕ} (hs : a - 1 ≤ s) (hsM : s ≤ M)
    (hlow : ∀ t ≤ s, χ t = χ 0) {w : ℕ} (hwM : w ≤ M) (hdw : d ≤ w)
    (hws : w - d ≤ s * (a + n)) (hcw : χ w = χ 0) : False := by
  obtain ⟨x, y, hx, hy, hsum⟩ := exists_bounded_rep a s n (w - d) ha hn hs hws
  refine hV (fun i => x i) y w (fun i => (hx i i.2).trans hsM) (hy.trans hsM) hwM ?_
    (fun i => (hlow _ (hx i i.2)).trans hcw.symm) ((hlow _ hy).trans hcw.symm)
  rw [Fin.sum_univ_eq_sum_range (fun i => x i) n]
  omega

-- The colours that Dwivedi and Tripathi's Table 1 records.
private theorem table1 {k a d M : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d M χ)
    (hM : (a + k + 2) * d ≤ M) :
    χ d = !χ 0 ∧ χ ((a + k + 2) * d) = χ 0 ∧ χ ((a + k + 1) * d) = !χ 0 := by
  have hj : ∀ j, j ≤ a + k + 2 → j * d ≤ M := fun j hj => (Nat.mul_le_mul_right d hj).trans hM
  have hd : d ≤ M := by simpa using hj 1 (by omega)
  have T1 : χ d = !χ 0 := Bool.eq_not_iff.2 fun h =>
    two hV (p := 0) (q := 0) (w := d) (by ring) (Nat.zero_le _) (Nat.zero_le _) hd rfl rfl h
  have T2 : χ ((a + k + 2) * d) = χ 0 := by
    have := Bool.eq_not_iff.2 fun h => two hV (p := d) (q := d) (w := (a + k + 2) * d)
      (by ring) hd hd (hj _ le_rfl) (e := !χ 0) T1 T1 h
    simpa using this
  have T3 : χ ((a + k + 1) * d) = !χ 0 := Bool.eq_not_iff.2 fun h =>
    two hV (p := (a + k + 1) * d) (q := 0) (w := (a + k + 2) * d) (by ring) (hj _ (by omega))
      (Nat.zero_le _) (hj _ le_rfl) h rfl T2
  exact ⟨T1, T2, T3⟩

-- If `1` does not have the colour of `0`, there is a monochromatic solution (Dwivedi and
-- Tripathi, the case `χ(1) = 1` of their proof of Theorem 6).
private theorem false_of_one {k a d M : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d M χ)
    (hM : (a + k + 2) * d ≤ M) (hd : a + k + 1 ≤ d) (hodd : (a + k) % 2 = 1)
    (h1 : χ 1 = !χ 0) : False := by
  obtain ⟨T1, T2, T3⟩ := table1 hV hM
  obtain ⟨e, he⟩ : ∃ e, d = e + (a + k) := ⟨d - (a + k), by omega⟩
  have hj : ∀ j, j ≤ a + k + 2 → j * d ≤ M := fun j hj => (Nat.mul_le_mul_right d hj).trans hM
  have hdM : d ≤ M := by simpa using hj 1 (by omega)
  have hjd : ∀ j, j ≤ a + k + 1 → j * d + e ≤ M := fun j hjle => by
    have := hj (j + 1) (by omega); nlinarith
  have h1M : 1 ≤ M := le_trans (by omega : 1 ≤ d) hdM
  -- `χ (j d + e)` alternates, from `j = a + k - 1` down to `0`
  obtain ⟨h, hh⟩ : ∃ h, a + k = 2 * h + 1 := ⟨(a + k) / 2, by omega⟩
  have start : χ ((2 * h) * d + e) = χ 0 := by
    have := Bool.eq_not_iff.2 fun hc => two hV (p := 2 * h * d + e) (q := 1)
      (w := (a + k + 1) * d) (by rw [he, hh]; ring) (hjd _ (by omega)) h1M (hj _ (by omega))
      (e := !χ 0) hc h1 T3
    simpa using this
  have down : ∀ i, i + 2 ≤ a + k → χ ((i + 2) * d + e) = χ 0 → χ (i * d + e) = χ 0 := by
    intro i hi hb
    have c1 : χ ((i + 1) * d + e) = !χ 0 := Bool.eq_not_iff.2 fun hc =>
      two hV (p := (i + 1) * d + e) (q := 0) (w := (i + 2) * d + e) (by ring)
        (hjd _ (by omega)) (Nat.zero_le _) (hjd _ (by omega)) hc rfl hb
    have c2 : χ ((i + 3) * d) = χ 0 := by
      have := Bool.eq_not_iff.2 fun hc => two hV (p := (i + 1) * d + e) (q := 1)
        (w := (i + 3) * d) (by rw [he]; ring) (hjd _ (by omega)) h1M (hj _ (by omega))
        (e := !χ 0) c1 h1 hc
      simpa using this
    have c3 : χ ((i + 2) * d) = !χ 0 := Bool.eq_not_iff.2 fun hc =>
      two hV (p := (i + 2) * d) (q := 0) (w := (i + 3) * d) (by ring) (hj _ (by omega))
        (Nat.zero_le _) (hj _ (by omega)) hc rfl c2
    have := Bool.eq_not_iff.2 fun hc => two hV (p := i * d + e) (q := 1) (w := (i + 2) * d)
      (by rw [he]; ring) (hjd _ (by omega)) h1M (hj _ (by omega)) (e := !χ 0) hc h1 c3
    simpa using this
  have key : ∀ t, t ≤ h → χ (2 * (h - t) * d + e) = χ 0 := by
    intro t
    induction t with
    | zero => intro _; simpa using start
    | succ t ih =>
      intro ht
      have := down (2 * (h - (t + 1))) (by omega)
        (by rw [show 2 * (h - (t + 1)) + 2 = 2 * (h - t) by omega]; exact ih (by omega))
      exact this
  have he0 : χ e = χ 0 := by simpa using key h le_rfl
  -- the last four steps
  have s1 : χ (d + 1) = !χ 0 := Bool.eq_not_iff.2 fun hc =>
    two hV (p := e) (q := d + 1) (w := (a + k + 2) * d) (by rw [he]; ring)
      (le_trans (by omega : e ≤ d) hdM) (by nlinarith) (hj _ le_rfl) he0 hc T2
  have s2 : χ (2 * d + (a + k) + 1) = χ 0 := by
    have := Bool.eq_not_iff.2 fun hc => two hV (p := d + 1) (q := 1) (w := 2 * d + (a + k) + 1)
      (by ring) (by nlinarith) h1M (by nlinarith) (e := !χ 0) s1 h1 hc
    simpa using this
  have s3 : χ (d + (a + k) + 1) = !χ 0 := Bool.eq_not_iff.2 fun hc =>
    two hV (p := d + (a + k) + 1) (q := 0) (w := 2 * d + (a + k) + 1) (by ring) (by nlinarith)
      (Nat.zero_le _) (by nlinarith) hc rfl s2
  exact two hV (p := 1) (q := 1) (w := d + (a + k) + 1) (by ring) h1M h1M (by nlinarith) h1 h1 s3

-- A value `n ≥ 1` of colour `!χ 0` with `(a + k) n ≤ 2 d` gives a monochromatic solution
-- (Dwivedi and Tripathi's claim (5)).
private theorem false_of_small {k a d M : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d M χ)
    (hM : (a + k + 2) * d ≤ M) (ha : 3 ≤ a) (hodd : (a + k) % 2 = 1) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : (a + k) * n ≤ 2 * d) (hcn : χ n = !χ 0) : False := by
  obtain ⟨T1, -, T3⟩ := table1 hV hM
  have hj : ∀ j, j ≤ a + k + 2 → j * d ≤ M := fun j hj => (Nat.mul_le_mul_right d hj).trans hM
  have hnd : n ≤ d := by nlinarith
  have hnM : n ≤ M := hnd.trans (by simpa using hj 1 (by omega))
  obtain ⟨h, hh⟩ : ∃ h, a + k = 2 * h + 1 := ⟨(a + k) / 2, by omega⟩
  -- the odd multiples of `d` up to `(a + k) d` have colour `!χ 0`
  have odd : ∀ i, 2 * i + 1 ≤ a + k → χ ((2 * i + 1) * d) = !χ 0 := by
    intro i
    induction i with
    | zero => intro _; simpa using T1
    | succ i ih =>
      intro hi
      have hb := ih (by omega)
      have hw : (2 * i + 3) * d + (a + k) * n ≤ M := by nlinarith
      have c1 : χ ((2 * i + 2) * d + (a + k) * n) = χ 0 := by
        have := Bool.eq_not_iff.2 fun hc => two hV (p := (2 * i + 1) * d) (q := n)
          (w := (2 * i + 2) * d + (a + k) * n) (by ring) (hj _ (by omega)) hnM (by nlinarith)
          (e := !χ 0) hb hcn hc
        simpa using this
      have c2 : χ ((2 * i + 3) * d + (a + k) * n) = !χ 0 := Bool.eq_not_iff.2 fun hc =>
        two hV (p := (2 * i + 2) * d + (a + k) * n) (q := 0)
          (w := (2 * i + 3) * d + (a + k) * n) (by ring) (by nlinarith) (Nat.zero_le _) hw c1
          rfl hc
      have c3 : χ ((2 * i + 2) * d) = χ 0 := by
        have := Bool.eq_not_iff.2 fun hc => two hV (p := (2 * i + 2) * d) (q := n)
          (w := (2 * i + 3) * d + (a + k) * n) (by ring) (hj _ (by omega)) hnM hw (e := !χ 0)
          hc hcn c2
        simpa using this
      have := Bool.eq_not_iff.2 fun hc => two hV (p := (2 * i + 2) * d) (q := 0)
        (w := (2 * i + 3) * d) (by ring) (hj _ (by omega)) (Nat.zero_le _) (hj _ (by omega))
        c3 rfl hc
      rwa [show 2 * (i + 1) + 1 = 2 * i + 3 by ring]
  have hA : χ ((a + k) * d) = !χ 0 := by
    have := odd h (by omega); rwa [← hh] at this
  obtain ⟨r, hr⟩ : ∃ r, d = r + n := ⟨d - n, by omega⟩
  have c1 : χ ((a + k) * r) = χ 0 := by
    have := Bool.eq_not_iff.2 fun hc => two hV (p := (a + k) * r) (q := n)
      (w := (a + k + 1) * d) (by rw [hr]; ring) (by nlinarith) hnM (hj _ (by omega)) (e := !χ 0)
      hc hcn T3
    simpa using this
  have hge : d ≤ (a + k) * r := by
    nlinarith [Nat.mul_le_mul_right n (show 3 ≤ a + k by omega),
      Nat.mul_le_mul_right r (show 3 ≤ a + k by omega)]
  obtain ⟨r', hr'⟩ : ∃ r', (a + k) * r = r' + d := ⟨(a + k) * r - d, (Nat.sub_add_cancel hge).symm⟩
  have c2 : χ r' = !χ 0 := Bool.eq_not_iff.2 fun hc =>
    two hV (p := r') (q := 0) (w := (a + k) * r) (by omega) (by nlinarith) (Nat.zero_le _)
      (by nlinarith) hc rfl c1
  exact two hV (p := r') (q := n) (w := (a + k) * d) (by rw [hr]; nlinarith) (by nlinarith) hnM
    (hj _ (by omega)) c2 hcn hA

-- With the colour of `0` on `[0, s]` and the other colour at `s + 1`, there is a monochromatic
-- solution as soon as `(a + k)(s + 1) + 3 d ≤ M`.
private theorem false_of_gap {k a d M : ℕ} {χ : ℕ → Bool} (hV : RadoNoMono (k + 1) a d M χ)
    (ha : 3 ≤ a) {s : ℕ} (hs : a - 1 ≤ s) (hds : d ≤ (a + k + 1) * s)
    (hlow : ∀ t ≤ s, χ t = χ 0) (hs1 : χ (s + 1) = !χ 0)
    (hM : (a + k) * (s + 1) + 3 * d ≤ M) : False := by
  have hd : d ≤ M := by nlinarith
  have hsM : s + 1 ≤ M := by nlinarith
  have T1 : χ d = !χ 0 := Bool.eq_not_iff.2 fun h =>
    two hV (p := 0) (q := 0) (w := d) (by ring) (Nat.zero_le _) (Nat.zero_le _) hd rfl rfl h
  have c0 : χ (2 * d) = !χ 0 := Bool.eq_not_iff.2 fun hc =>
    false_of_low hV ha (by omega) hs (by omega) hlow (by omega) (by omega)
      (by rw [show 2 * d - d = d by omega]; nlinarith) hc
  have c1 : χ (2 * d + (a + k) * (s + 1)) = χ 0 := by
    have := Bool.eq_not_iff.2 fun hc => two hV (p := d) (q := s + 1)
      (w := 2 * d + (a + k) * (s + 1)) (by ring) hd hsM (by omega) (e := !χ 0) T1 hs1 hc
    simpa using this
  have c2 : χ (3 * d + (a + k) * (s + 1)) = χ 0 := by
    have := Bool.eq_not_iff.2 fun hc => two hV (p := 2 * d) (q := s + 1)
      (w := 3 * d + (a + k) * (s + 1)) (by ring) (by omega) hsM (by omega) (e := !χ 0) c0 hs1 hc
    simpa using this
  exact two hV (p := 2 * d + (a + k) * (s + 1)) (q := 0) (w := 3 * d + (a + k) * (s + 1))
    (by ring) (by omega) (Nat.zero_le _) (by omega) c1 rfl c2

-- The least value of colour `!χ 0`, which is at most `d` when `d` has that colour.
private theorem exists_first {χ : ℕ → Bool} {d : ℕ} (hd : χ d = !χ 0) :
    ∃ s, s + 1 ≤ d ∧ (∀ t ≤ s, χ t = χ 0) ∧ χ (s + 1) = !χ 0 := by
  classical
  have hex : ∃ n, χ n = !χ 0 := ⟨d, hd⟩
  have h0 : Nat.find hex ≠ 0 := fun h => by
    have := Nat.find_spec hex
    rw [h] at this
    revert this
    cases χ 0 <;> decide
  refine ⟨Nat.find hex - 1, by have := Nat.find_min' hex hd; omega, fun t ht => ?_, ?_⟩
  · have := Nat.find_min hex (show t < Nat.find hex by omega)
    revert this
    cases χ t <;> cases χ 0 <;> decide
  · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    exact Nat.find_spec hex

-- The upper bounds of cases (4b) and (4c): no colouring of `[0, M]` avoids monochromatic
-- solutions of both translated equations.
private theorem false_of_pair {k a d₁ d₂ M : ℕ} {χ : ℕ → Bool}
    (hV₁ : RadoNoMono (k + 1) a d₁ M χ) (hV₂ : RadoNoMono (k + 1) a d₂ M χ) (ha : 3 ≤ a)
    (hodd : (a + k) % 2 = 1) (hdA : (a + k) * a < 2 * d₁)
    (hcase : (M = (a + k + 2) * d₁ ∧ d₁ + (a + k) + 1 ≤ d₂ ∧ d₂ ≤ M) ∨
      (M = d₂ ∧ (a + k + 2) * d₁ < d₂ ∧ d₂ < (a + k + 3) * d₁)) : False := by
  have hM : (a + k + 2) * d₁ ≤ M := by
    rcases hcase with ⟨rfl, -⟩ | ⟨rfl, h, -⟩
    · exact le_rfl
    · exact h.le
  have hdk : a + k + 1 ≤ d₁ := by
    have : (a + k) * 3 ≤ (a + k) * a := Nat.mul_le_mul_left _ ha
    omega
  obtain ⟨T1, T2, -⟩ := table1 hV₁ hM
  have h1 : χ 1 = χ 0 := by
    by_contra h
    exact false_of_one hV₁ hM hdk hodd (Bool.eq_not_iff.2 h)
  obtain ⟨s, hsd, hlow, hs1⟩ := exists_first T1
  have hbig : 2 * d₁ < (a + k) * (s + 1) := by
    by_contra h
    exact false_of_small hV₁ hM ha hodd (Nat.le_add_left 1 s) (by omega) hs1
  have hs : a - 1 ≤ s := by
    by_contra h
    have : (a + k) * (s + 1) ≤ (a + k) * a := Nat.mul_le_mul_left _ (by omega)
    omega
  have e1 : (a + k) * (s + 1) = (a + k) * s + (a + k) := by ring
  have e1' : (a + k + 1) * s = (a + k) * s + s := by ring
  have hds : d₁ ≤ (a + k + 1) * s := by omega
  have hdM : d₁ ≤ M := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hM
  have hsM : s ≤ M := by omega
  have e2 : s * (a + (k + 1)) = (a + k + 1) * s := by ring
  rcases hcase with ⟨rfl, h2lo, h2hi⟩ | ⟨hMd, h2lo, h2hi⟩
  · -- case (4b)
    have hgap : (a + k + 2) * d₁ < (a + k) * (s + 1) + 3 * d₁ := by
      by_contra h
      exact false_of_gap hV₁ ha hs hds hlow hs1 (by omega)
    have e4 : (a + k + 2) * d₁ = (a + k) * d₁ + 2 * d₁ := by ring
    have e5 : (a + k) * (2 * s + 2) = 2 * ((a + k) * (s + 1)) := by ring
    have h3d : 3 * d₁ ≤ (a + k) * d₁ := Nat.mul_le_mul_right _ (by omega)
    have h2s : d₁ ≤ 2 * s + 1 := by
      by_contra h
      have : (a + k) * (2 * s + 2) ≤ (a + k) * d₁ := Nat.mul_le_mul_left _ (by omega)
      omega
    have e3 : (a + k + 1) * (s + 1) = (a + k + 1) * s + (a + k + 1) := by ring
    have e6 : (a + k + 2) * d₁ = (a + k + 1) * d₁ + d₁ := by ring
    have h7 : (a + k + 1) * (s + 1) ≤ (a + k + 1) * d₁ := Nat.mul_le_mul_left _ hsd
    have hw0M : (a + k + 1) * (s + 1) + d₁ ≤ (a + k + 2) * d₁ := by omega
    have w0 : χ ((a + k + 1) * (s + 1) + d₁) = χ 0 := by
      have := Bool.eq_not_iff.2 fun hc => two hV₁ (p := s + 1) (q := s + 1)
        (w := (a + k + 1) * (s + 1) + d₁) (by ring) (by omega) (by omega) hw0M
        (e := !χ 0) hs1 hs1 hc
      simpa using this
    by_cases hw : d₂ ≤ (a + k + 1) * (s + 1) + d₁
    · exact false_of_low hV₂ ha (by omega) hs hsM hlow hw0M hw (by omega) w0
    · have : (a + k + 1) * d₁ ≤ (a + k + 1) * (2 * s + 1) := Nat.mul_le_mul_left _ h2s
      have e7 : (a + k + 1) * (2 * s + 1) = 2 * ((a + k + 1) * s) + (a + k + 1) := by ring
      exact false_of_low hV₂ ha (by omega) hs hsM hlow le_rfl h2hi (by omega) T2
  · -- case (4c)
    subst M
    have hd2 : χ d₂ = !χ 0 := Bool.eq_not_iff.2 fun h =>
      two hV₂ (p := 0) (q := 0) (w := d₂) (by ring) (Nat.zero_le _) (Nat.zero_le _) le_rfl rfl
        rfl h
    have e6 : (a + k + 2) * d₁ = (a + k + 1) * d₁ + d₁ := by ring
    have e8 : (a + k + 3) * d₁ = (a + k + 1) * d₁ + 2 * d₁ := by ring
    obtain ⟨p, hp⟩ : ∃ p, d₂ = p + (a + k + 1) * d₁ := ⟨d₂ - (a + k + 1) * d₁, by omega⟩
    have hp1 : d₁ ≤ p := by omega
    have hp2 : p < 2 * d₁ := by omega
    have cp : χ p = χ 0 := by
      have := Bool.eq_not_iff.2 fun hc => two hV₁ (p := p) (q := d₁) (w := d₂)
        (by rw [hp]; ring) (by omega) (by omega) le_rfl (e := !χ 0) hc T1 hd2
      simpa using this
    exact false_of_low hV₁ ha (by omega) hs hsM hlow (by omega) hp1 (by omega) cp

-- The translation of the upper bounds of cases (4b) and (4c).
private theorem radoGood_pair {m a d₁ d₂ M : ℕ} {c₁ c₂ : ℤ} (hm : 2 ≤ m)
    (hc₁ : c₁ = (a : ℤ) + m - 3 - d₁) (hc₂ : c₂ = (a : ℤ) + m - 3 - d₂)
    (h : ∀ χ : ℕ → Bool, RadoNoMono (m - 2) a d₁ M χ → RadoNoMono (m - 2) a d₂ M χ → False) :
    radoGood m a {c₁, c₂} (M + 1) := by
  intro col
  by_contra hcon
  exact h _ (RadoNoMono.of_not_solution hm hc₁ fun x y z hx hy hz hxc hzc he =>
      hcon ⟨c₁, by simp, x, y, z, hx, hy, hz, hxc, hzc, he⟩)
    (RadoNoMono.of_not_solution hm hc₂ fun x y z hx hy hz hxc hzc he =>
      hcon ⟨c₂, by simp, x, y, z, hx, hy, hz, hxc, hzc, he⟩)

/-! ### Lower bounds -/

-- A colouring with no monochromatic solution on `[1, R]` shows that `R` is too small.
private theorem not_radoGood_of {m : ℕ} {a : ℤ} {cs : Finset ℤ} {R : ℕ} (col : ℕ → Bool)
    (h : ∀ c ∈ cs, ∀ (x : Fin (m - 2) → ℕ) (y z : ℕ), (∀ i, x i ∈ Icc 1 R) → y ∈ Icc 1 R →
      z ∈ Icc 1 R → (∀ i, col (x i) = col y) → col z = col y → ∑ i, (x i : ℤ) + a * y - z = c →
      False) : ¬ radoGood m a cs R := fun hg => by
  obtain ⟨c, hc, x, y, z, hx, hy, hz, hxc, hzc, he⟩ := hg col
  exact h c hc x y z hx hy hz hxc hzc he

-- The three-block colouring of `[1, R]`, `R ≤ (a + m) D`, which gives `[D + 1, (a + m - 1) D]`
-- one colour, has no monochromatic solution of the equation with `d = a + m - 3 - c ≥ D`, if
-- `d ≤ D + (a + m - 3)` or `R ≤ d`.
private theorem block3 {m a D d R : ℕ} {c : ℤ} (hm : 3 ≤ m) (ha : 2 ≤ a) (hD : 1 ≤ D)
    (hDd : D ≤ d) (hc : (d : ℤ) = a + m - 3 - c) (hR : R ≤ (a + m) * D)
    (hcase : d ≤ D + (a + m - 3) ∨ R ≤ d) (x : Fin (m - 2) → ℕ) (y z : ℕ)
    (hx : ∀ i, x i ∈ Icc 1 R) (hy : y ∈ Icc 1 R) (hz : z ∈ Icc 1 R)
    (hxc : ∀ i, decide (D < x i ∧ x i ≤ (a + m - 1) * D) =
      decide (D < y ∧ y ≤ (a + m - 1) * D))
    (hzc : decide (D < z ∧ z ≤ (a + m - 1) * D) = decide (D < y ∧ y ≤ (a + m - 1) * D))
    (he : ∑ i, (x i : ℤ) + a * y - z = c) : False := by
  simp only [mem_Icc] at hx hy hz
  have hLz : (((a + m - 1) * D : ℕ) : ℤ) = ((a : ℤ) + m - 1) * D := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ a + m)]
    ring
  have hRz : (R : ℤ) ≤ ((a : ℤ) + m) * D := by exact_mod_cast hR
  have hm2 : (((m - 2 : ℕ)) : ℤ) = (m : ℤ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hz' : (z : ℤ) = ∑ i, (x i : ℤ) + a * y + d - (a + m - 3) := by linarith
  have hya : (a : ℤ) * 1 ≤ a * y :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hy.1) (Int.natCast_nonneg _)
  have hsum1 : ((m : ℤ) - 2) * 1 ≤ ∑ i, (x i : ℤ) := by
    have hlo : ∀ i, (1 : ℤ) ≤ (x i : ℤ) := fun i => by exact_mod_cast (hx i).1
    have := card_nsmul_le_sum univ (fun i => (x i : ℤ)) 1 (fun i _ => hlo i)
    rw [← hm2]; simpa [nsmul_eq_mul] using this
  have hDz : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have hDdz : (D : ℤ) ≤ d := by exact_mod_cast hDd
  have hzd : (d : ℤ) + 1 ≤ z := by linarith
  cases hcol : decide (D < y ∧ y ≤ (a + m - 1) * D) with
  | true =>
    have hyB := of_decide_eq_true hcol
    have hxB : ∀ i, D < x i := fun i => (of_decide_eq_true ((hxc i).trans hcol)).1
    have hzB := of_decide_eq_true (hzc.trans hcol)
    have hs : ((m : ℤ) - 2) * (D + 1) ≤ ∑ i, (x i : ℤ) := by
      have hlo : ∀ i, (D + 1 : ℤ) ≤ (x i : ℤ) := fun i => by exact_mod_cast hxB i
      have := card_nsmul_le_sum univ (fun i => (x i : ℤ)) (D + 1) (fun i _ => hlo i)
      rw [← hm2]; simpa [nsmul_eq_mul] using this
    have hay : (a : ℤ) * (D + 1) ≤ a * y :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hyB.1) (Int.natCast_nonneg _)
    have : (z : ℤ) ≤ ((a : ℤ) + m - 1) * D := by rw [← hLz]; exact_mod_cast hzB.2
    nlinarith
  | false =>
    have hzA := of_decide_eq_false (hzc.trans hcol)
    have hxA : ∀ i, ¬ (D < x i ∧ x i ≤ (a + m - 1) * D) :=
      fun i => of_decide_eq_false ((hxc i).trans hcol)
    have hyA := of_decide_eq_false hcol
    have hzC : ((a : ℤ) + m - 1) * D < z := by
      rw [← hLz]
      have : D < z := by exact_mod_cast (show (D : ℤ) < z by linarith)
      exact_mod_cast (show (a + m - 1) * D < z by omega)
    have hzR : (z : ℤ) ≤ R := by exact_mod_cast hz.2
    by_cases hyC : (a + m - 1) * D < y
    · have hyC' : ((a : ℤ) + m - 1) * D + 1 ≤ y := by rw [← hLz]; exact_mod_cast hyC
      have : (2 : ℤ) * y ≤ a * y :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (Int.natCast_nonneg _)
      nlinarith
    · have hyd : y ≤ D := by omega
      by_cases hxC : ∃ j, (a + m - 1) * D < x j
      · obtain ⟨j, hj⟩ := hxC
        have hj' : ((a : ℤ) + m - 1) * D + 1 ≤ x j := by rw [← hLz]; exact_mod_cast hj
        have := sum_ge_single x (fun i => (hx i).1) j
        rw [hm2] at this
        nlinarith
      · simp only [not_exists, not_lt] at hxC
        have hxd : ∀ i, (x i : ℤ) ≤ D := fun i => by
          have := hxA i; have := hxC i; exact_mod_cast (show x i ≤ D by omega)
        have hs : ∑ i, (x i : ℤ) ≤ ((m - 2 : ℕ) : ℤ) * D := by
          have := sum_le_card_nsmul univ (fun i => (x i : ℤ)) D (fun i _ => hxd i)
          simpa [nsmul_eq_mul] using this
        rw [hm2] at hs
        have hay : (a : ℤ) * y ≤ a * D :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hyd) (Int.natCast_nonneg _)
        rcases hcase with hcase | hcase
        · have h3 : ((d + 3 : ℕ) : ℤ) ≤ ((D + (a + m) : ℕ) : ℤ) := by
            exact_mod_cast (by omega : d + 3 ≤ D + (a + m))
          push_cast at h3
          nlinarith
        · have : (R : ℤ) ≤ d := by exact_mod_cast hcase
          linarith

-- The two-block colouring of `[1, R]`, `R ≤ (a + m - 1) D`, which gives `[D + 1, R]` one colour,
-- has no monochromatic solution of the equation with `d = a + m - 3 - c ≥ D`.
private theorem block2 {m a D d R : ℕ} {c : ℤ} (hm : 3 ≤ m) (hD : 1 ≤ D) (hDd : D ≤ d)
    (hc : (d : ℤ) = a + m - 3 - c) (hR : R ≤ (a + m - 1) * D) (x : Fin (m - 2) → ℕ) (y z : ℕ)
    (hx : ∀ i, x i ∈ Icc 1 R) (hy : y ∈ Icc 1 R) (hz : z ∈ Icc 1 R)
    (hxc : ∀ i, decide (D < x i) = decide (D < y)) (hzc : decide (D < z) = decide (D < y))
    (he : ∑ i, (x i : ℤ) + a * y - z = c) : False := by
  simp only [mem_Icc] at hx hy hz
  have hRz : (R : ℤ) ≤ ((a : ℤ) + m - 1) * D := by
    have : ((R : ℕ) : ℤ) ≤ (((a + m - 1) * D : ℕ) : ℤ) := by exact_mod_cast hR
    push_cast [Nat.cast_sub (by omega : 1 ≤ a + m)] at this
    linarith
  have hm2 : (((m - 2 : ℕ)) : ℤ) = (m : ℤ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hz' : (z : ℤ) = ∑ i, (x i : ℤ) + a * y + d - (a + m - 3) := by linarith
  have hDz : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have hDdz : (D : ℤ) ≤ d := by exact_mod_cast hDd
  cases hcol : decide (D < y) with
  | true =>
    have hyB := of_decide_eq_true hcol
    have hxB : ∀ i, D < x i := fun i => of_decide_eq_true ((hxc i).trans hcol)
    have hs : ((m : ℤ) - 2) * (D + 1) ≤ ∑ i, (x i : ℤ) := by
      have hlo : ∀ i, (D + 1 : ℤ) ≤ (x i : ℤ) := fun i => by exact_mod_cast hxB i
      have := card_nsmul_le_sum univ (fun i => (x i : ℤ)) (D + 1) (fun i _ => hlo i)
      rw [← hm2]; simpa [nsmul_eq_mul] using this
    have hay : (a : ℤ) * (D + 1) ≤ a * y :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hyB) (Int.natCast_nonneg _)
    have hzR : (z : ℤ) ≤ R := by exact_mod_cast hz.2
    nlinarith
  | false =>
    have hzA := of_decide_eq_false (hzc.trans hcol)
    have hya : (a : ℤ) * 1 ≤ a * y :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hy.1) (Int.natCast_nonneg _)
    have hsum1 : ((m : ℤ) - 2) * 1 ≤ ∑ i, (x i : ℤ) := by
      have hlo : ∀ i, (1 : ℤ) ≤ (x i : ℤ) := fun i => by exact_mod_cast (hx i).1
      have := card_nsmul_le_sum univ (fun i => (x i : ℤ)) 1 (fun i _ => hlo i)
      rw [← hm2]; simpa [nsmul_eq_mul] using this
    have : (z : ℤ) ≤ D := by exact_mod_cast (show z ≤ D by omega)
    linarith

/-- **Theorem 6**: let `a ≥ 3`, `m ≥ 4` have the same parity, `a' = a + m - 3` and
`c₁ < -(a' + 3)(a - 2)`. For `c₂ ≤ c₁` (the range covered by the paper's four
cases),
(4a) `R(c₁, c₂) = (a' + 3)(a' - c₁) + 1` if `c₁ - a' ≤ c₂`;
(4b) `(a' + 2)(a' - c₁) + 1` if `(a' + 2)c₁ - a'(a' + 1) ≤ c₂ < c₁ - a'`;
(4c) `(a' - c₂) + 1` if `(a' + 3)c₁ - a'(a' + 2) < c₂ < (a' + 2)c₁ - a'(a' + 1)`;
(4d) `(a' + 3)(a' - c₁) + 1` if `c₂ ≤ (a' + 3)c₁ - a'(a' + 2)`.

Source: Srashti Dwivedi and Amitabha Tripathi, "On the Two-Color Disjunctive
Rado Number for the Equations `∑_{i=1}^{m-2} x_i + a x_{m-1} - x_m = c_j`,
`j = 1, 2`", INTEGERS 25 (2025), Article A108, Theorem 6. -/
theorem isLeast_disjRadoSet_pair (a m : ℕ) (c₁ c₂ : ℤ) (ha : 3 ≤ a) (hm : 4 ≤ m)
    (hpar : a % 2 = m % 2) (hc₁ : c₁ < -(((a : ℤ) + m - 3 + 3) * (a - 2))) (hc₂ : c₂ ≤ c₁) :
    let a' : ℤ := a + m - 3
    (c₁ - a' ≤ c₂ →
        IsLeast (disjRadoSet m a {c₁, c₂}) ((a' + 3) * (a' - c₁) + 1).toNat) ∧
      ((a' + 2) * c₁ - a' * (a' + 1) ≤ c₂ → c₂ < c₁ - a' →
        IsLeast (disjRadoSet m a {c₁, c₂}) ((a' + 2) * (a' - c₁) + 1).toNat) ∧
      ((a' + 3) * c₁ - a' * (a' + 2) < c₂ → c₂ < (a' + 2) * c₁ - a' * (a' + 1) →
        IsLeast (disjRadoSet m a {c₁, c₂}) (a' - c₂ + 1).toNat) ∧
      (c₂ ≤ (a' + 3) * c₁ - a' * (a' + 2) →
        IsLeast (disjRadoSet m a {c₁, c₂}) ((a' + 3) * (a' - c₁) + 1).toNat) := by
  intro a'
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hk3 : ((k + 3 : ℕ) : ℤ) = k + 3 := by push_cast; ring
  have ha'z : a' = (a : ℤ) + k := by simp only [a', hk3]; ring
  have haz : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have hc₁' : c₁ < -(((a : ℤ) + k + 3) * (a - 2)) := by rw [hk3] at hc₁; linarith
  have hpos : (0 : ℤ) ≤ ((a : ℤ) + k + 3) * (a - 2) := mul_nonneg (by positivity) (by linarith)
  have hc0 : c₁ < 0 := by linarith
  set d₁ : ℕ := ((a : ℤ) + k - c₁).toNat with hd₁
  set d₂ : ℕ := ((a : ℤ) + k - c₂).toNat with hd₂
  have hd₁z : (d₁ : ℤ) = a + k - c₁ := Int.toNat_of_nonneg (by linarith)
  have hd₂z : (d₂ : ℤ) = a + k - c₂ := Int.toNat_of_nonneg (by linarith)
  have hc1z : c₁ = (a : ℤ) + k - d₁ := by linarith
  have hc2z : c₂ = (a : ℤ) + k - d₂ := by linarith
  have hc1d : c₁ = (a : ℤ) + ((k + 3 : ℕ) : ℤ) - 3 - d₁ := by rw [hk3]; linarith
  have hc2d : c₂ = (a : ℤ) + ((k + 3 : ℕ) : ℤ) - 3 - d₂ := by rw [hk3]; linarith
  have hd12 : d₁ ≤ d₂ := by exact_mod_cast (show (d₁ : ℤ) ≤ d₂ by linarith)
  have hdA : (a + k) * a < 2 * d₁ := by
    have hid : 2 * ((a : ℤ) + k) + 2 * (((a : ℤ) + k + 3) * (a - 2)) - ((a : ℤ) + k) * a =
        ((a : ℤ) + k) * (a - 2) + 6 * (a - 2) := by ring
    have hp2 : (0 : ℤ) ≤ ((a : ℤ) + k) * (a - 2) := mul_nonneg (by positivity) (by linarith)
    have : (((a + k) * a : ℕ) : ℤ) < ((2 * d₁ : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hd1 : 1 ≤ d₁ := by
    have : (a + k) * 3 ≤ (a + k) * a := Nat.mul_le_mul_left _ ha
    omega
  have hodd : (a + k) % 2 = 1 := by omega
  -- the admissible bounds of the single equation
  have upper : radoGood (k + 3) a {c₁, c₂} ((a + k + 3) * d₁ + 1) := by
    have h := (isLeast_disjRadoSet_single a (k + 3) c₁ ha (by omega) hpar
      (Or.inr ⟨hm, hc₁⟩)).1.2
    have hN : (((a : ℤ) + ((k + 3 : ℕ) : ℤ) - 3 + 3) * ((a : ℤ) + ((k + 3 : ℕ) : ℤ) - 3 - c₁) +
        1).toNat = (a + k + 3) * d₁ + 1 := by
      have : ((a : ℤ) + ((k + 3 : ℕ) : ℤ) - 3 + 3) * ((a : ℤ) + ((k + 3 : ℕ) : ℤ) - 3 - c₁) +
          1 = (((a + k + 3) * d₁ + 1 : ℕ) : ℤ) := by rw [hk3, hc1z]; push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [hN] at h
    intro col
    obtain ⟨c, hc, rest⟩ := h col
    rw [mem_singleton] at hc
    exact ⟨c, by rw [hc]; exact mem_insert_self _ _, rest⟩
  -- `N + 1` is least when it works and `N` does not
  have least : ∀ N : ℕ, radoGood (k + 3) a {c₁, c₂} (N + 1) → ¬ radoGood (k + 3) a {c₁, c₂} N →
      IsLeast (disjRadoSet (k + 3) a {c₁, c₂}) (N + 1) := fun N h1 h0 =>
    ⟨⟨by omega, h1⟩, fun R hR => by
      by_contra hlt
      exact h0 (radoGood_mono (by omega) hR.2)⟩
  -- the three-block colouring of `[1, R]`
  have lower3 : ∀ R, R ≤ (a + k + 3) * d₁ → (d₂ ≤ d₁ + (a + k) ∨ R ≤ d₂) →
      ¬ radoGood (k + 3) a {c₁, c₂} R := fun R hR hcase => by
    refine not_radoGood_of (fun t => decide (d₁ < t ∧ t ≤ (a + (k + 3) - 1) * d₁)) ?_
    intro c hc x y z hx hy hz hxc hzc he
    rcases mem_insert.1 hc with rfl | hc
    · exact block3 (by omega) (by omega) hd1 le_rfl (by rw [hc1d]; ring)
        (by rw [show a + (k + 3) = a + k + 3 by ring]; exact hR)
        (Or.inl (by omega)) x y z hx hy hz hxc hzc he
    · rw [mem_singleton] at hc
      subst hc
      exact block3 (by omega) (by omega) hd1 hd12 (by rw [hc2d]; ring)
        (by rw [show a + (k + 3) = a + k + 3 by ring]; exact hR)
        (by omega) x y z hx hy hz hxc hzc he
  have hN3 : ((a' + 3) * (a' - c₁) + 1).toNat = (a + k + 3) * d₁ + 1 := by
    have : (a' + 3) * (a' - c₁) + 1 = (((a + k + 3) * d₁ + 1 : ℕ) : ℤ) := by
      rw [ha'z, hc1z]; push_cast; ring
    rw [this, Int.toNat_natCast]
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩
  · -- (4a)
    rw [hN3]
    have h2 : d₂ ≤ d₁ + (a + k) := by
      have : (d₂ : ℤ) ≤ d₁ + (a + k) := by rw [ha'z, hc1z, hc2z] at h; linarith
      exact_mod_cast this
    exact least _ upper (lower3 _ le_rfl (Or.inl h2))
  · -- (4b)
    have key : (a' + 2) * c₁ - a' * (a' + 1) = (a : ℤ) + k - (a + k + 2) * d₁ := by
      rw [ha'z, hc1z]; ring
    rw [key, hc2z] at h
    rw [ha'z, hc1z, hc2z] at h'
    have h2lo : d₁ + (a + k) + 1 ≤ d₂ := by
      exact_mod_cast (show (d₁ : ℤ) + (a + k) + 1 ≤ d₂ by linarith)
    have h2hi : d₂ ≤ (a + k + 2) * d₁ := by
      have : (d₂ : ℤ) ≤ (a + k + 2) * d₁ := by linarith
      exact_mod_cast this
    have hN : ((a' + 2) * (a' - c₁) + 1).toNat = (a + k + 2) * d₁ + 1 := by
      have : (a' + 2) * (a' - c₁) + 1 = (((a + k + 2) * d₁ + 1 : ℕ) : ℤ) := by
        rw [ha'z, hc1z]; push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [hN]
    refine least _ (radoGood_pair (by omega) hc1d hc2d fun χ hV₁ hV₂ => ?_) ?_
    · rw [show k + 3 - 2 = k + 1 by omega] at hV₁ hV₂
      exact false_of_pair hV₁ hV₂ ha hodd hdA (Or.inl ⟨rfl, h2lo, h2hi⟩)
    · refine not_radoGood_of (fun t => decide (d₁ < t)) ?_
      intro c hc x y z hx hy hz hxc hzc he
      rcases mem_insert.1 hc with rfl | hc
      · exact block2 (by omega) hd1 le_rfl (by rw [hc1d]; ring)
          (le_of_eq (by rw [show a + (k + 3) - 1 = a + k + 2 by omega])) x y z hx hy hz hxc hzc he
      · rw [mem_singleton] at hc
        subst hc
        exact block2 (by omega) hd1 hd12 (by rw [hc2d]; ring)
          (le_of_eq (by rw [show a + (k + 3) - 1 = a + k + 2 by omega])) x y z hx hy hz hxc hzc he
  · -- (4c)
    have key1 : (a' + 3) * c₁ - a' * (a' + 2) = (a : ℤ) + k - (a + k + 3) * d₁ := by
      rw [ha'z, hc1z]; ring
    have key2 : (a' + 2) * c₁ - a' * (a' + 1) = (a : ℤ) + k - (a + k + 2) * d₁ := by
      rw [ha'z, hc1z]; ring
    rw [key1, hc2z] at h
    rw [key2, hc2z] at h'
    have h2lo : (a + k + 2) * d₁ < d₂ := by
      have : ((a + k + 2) * d₁ : ℤ) < d₂ := by linarith
      exact_mod_cast this
    have h2hi : d₂ < (a + k + 3) * d₁ := by
      have : (d₂ : ℤ) < (a + k + 3) * d₁ := by linarith
      exact_mod_cast this
    have hN : (a' - c₂ + 1).toNat = d₂ + 1 := by
      have : a' - c₂ + 1 = ((d₂ + 1 : ℕ) : ℤ) := by rw [ha'z, hc2z]; push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [hN]
    refine least _ (radoGood_pair (by omega) hc1d hc2d fun χ hV₁ hV₂ => ?_)
      (lower3 _ h2hi.le (Or.inr le_rfl))
    rw [show k + 3 - 2 = k + 1 by omega] at hV₁ hV₂
    exact false_of_pair hV₁ hV₂ ha hodd hdA (Or.inr ⟨rfl, h2lo, h2hi⟩)
  · -- (4d)
    rw [hN3]
    have key1 : (a' + 3) * c₁ - a' * (a' + 2) = (a : ℤ) + k - (a + k + 3) * d₁ := by
      rw [ha'z, hc1z]; ring
    rw [key1, hc2z] at h
    have h2 : (a + k + 3) * d₁ ≤ d₂ := by
      have : ((a + k + 3) * d₁ : ℤ) ≤ d₂ := by linarith
      exact_mod_cast this
    exact least _ upper (lower3 _ le_rfl (Or.inr h2))

end MathlibExt.Combinatorics.DisjunctiveRadoWanted
