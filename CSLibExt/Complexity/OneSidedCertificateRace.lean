/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Scheduling two one-sided certificate procedures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41. Vadhan asks for the class identity between zero error and opposing
one-sided computations. The finite schedule, sharp costs and cutoff guarantees are proved here,
not a formal complexity-class equality.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace OneSidedCertificateRace

variable {S R : Type} {k : ℕ}

/-- **First-certificate race.** At each scheduled slot, `choose` uses selector coins to pick a
label, and `fire` tests that label using its own private tape. A hit returns its label immediately;
otherwise continue. Return `none` on exhaustion. Charge the selected call even on success, but
charge no subsequent slots. Selector and tape pairs are separate for the different slots.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41, asks for the class identity. This explicit finite scheduling and
charging model is given here. -/
def race (fire : Bool → R → Bool) (fee : Bool → ℕ) :
    (qs : List (S → Bool)) → (Fin qs.length → S × R) → Option Bool × ℕ
  | [], _ => (none, 0)
  | q :: qs, w =>
    let b := q (w 0).1
    if fire b (w 0).2 then (some b, fee b) else
      let res := race fire fee qs (fun i => w i.succ)
      (res.1, fee b + res.2)

/-- **A verdict never certifies the wrong side.** For a fixed unknown truth `b`, assume the
opposite test never fires, on any of its tapes. Every returned verdict is `b`, for every
schedule and every realization, not just with high probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41, asks about zero and one-sided error. This pathwise invariant is proved
for the finite race here. -/
theorem sound (fire : Bool → R → Bool) (fee : Bool → ℕ) (b : Bool) (h : ∀ r, fire (!b) r = false)
    (qs : List (S → Bool)) (w : Fin qs.length → S × R) (v : Bool) :
    (race fire fee qs w).1 = some v → v = b := by
  induction qs with
  | nil => simp [race]
  | cons q qs ih =>
    simp only [race]; split
    · rename_i hit
      intro he
      have hv := Option.some.inj he
      rw [← hv]
      cases b <;> cases e : q (w 0).1 <;> simp_all
    · exact ih _

/-- **Abstention indicator.** Assign one to no verdict and zero to a certificate. Its uniform
mean on a finite tape space is the exact probability of exhausting the schedule without an answer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41. This is a finite probability convention here. -/
def blank (v : Option Bool) : ℚ := if v.isSome then 0 else 1

/-- **Single-slot miss probability.** Average over a uniform selector and an independent
uniform test tape. A fixed-label slot is included by choosing a constant `q`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41. The slot law and private randomness here are part of the quantitative
construction, not specified by the exercise. -/
def miss [Fintype S] [Fintype R] (fire : Bool → R → Bool) (q : S → Bool) : ℚ :=
  𝔼 p : S × R, if fire (q p.1) p.2 then (0 : ℚ) else 1

/-- **Expected charge of a reached slot.** The next label is selected independently of having
reached the slot. Average the charged call price over the selector, without conditioning on
success or failure of the next test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41. Unequal per-side charges are modeled here. -/
def charge [Fintype S] (fee : Bool → ℕ) (q : S → Bool) : ℚ := 𝔼 s, (fee (q s) : ℚ)

/-- **Finite work recurrence.** Pay the mean charge of the first slot plus its miss probability
times the tail work; pay nothing for an empty schedule. In particular, permuting unequal-cost
slots can change the cost even when it does not change the final abstention probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41. This recurrence for the finite race is proved below from actual
stopping on independent tapes. -/
def work [Fintype S] [Fintype R] (fire : Bool → R → Bool) (fee : Bool → ℕ) : List (S → Bool) → ℚ
  | [] => 0
  | q :: qs => charge fee q + miss fire q * work fire fee qs

private theorem split_tapes {X : Type} [Fintype X] (F : (Fin (k + 1) → X) → ℚ) :
    (𝔼 w, F w) = 𝔼 a : X, 𝔼 t : Fin k → X, F (Fin.cons a t) := by
  let e := Fin.consEquiv fun _ : Fin (k + 1) => X
  rw [← Fintype.expect_equiv e (fun p => F (e p)) F (fun _ => rfl), ← univ_product_univ,
    expect_product]; rfl

/-- **Exact finite-horizon laws.** For a schedule of label selectors and independent uniform
selector/tape pairs, the probability of no verdict is the product of the slot miss rates. The
mean actual stopped charge equals `work`, not the sum of the full schedule's prices. These
identities require no independence between a slot's own cost and whether that slot succeeds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41, asks for the class equality. These exact probability and cost formulas
are additional finite results proved here. -/
theorem laws [Fintype S] [Nonempty S] [Fintype R] [Nonempty R] (fire : Bool → R → Bool)
    (fee : Bool → ℕ) (qs : List (S → Bool)) :
    (𝔼 w, blank (race fire fee qs w).1) = (qs.map (miss fire)).prod ∧
    (𝔼 w, ((race fire fee qs w).2 : ℚ)) = work fire fee qs := by
  induction qs with
  | nil => simp [race, work, blank]
  | cons q qs ih =>
    let m (p : S × R) : ℚ := if fire (q p.1) p.2 then 0 else 1
    let c (p : S × R) : ℚ := fee (q p.1)
    have step (p : S × R) (t : Fin qs.length → S × R) :
        blank (race fire fee (q :: qs) (Fin.cons p t)).1 = m p * blank (race fire fee qs t).1 ∧
        ((race fire fee (q :: qs) (Fin.cons p t)).2 : ℚ) = c p + m p * (race fire fee qs t).2 := by
      cases h : fire (q p.1) p.2 <;> simp [race, Fin.cons_succ, h, m, c, blank]
    have ec : (𝔼 p, c p) = charge fee q := by
      rw [← univ_product_univ, expect_product]; simp [c, charge]
    constructor
    · refine (split_tapes (k := qs.length) (fun w => blank (race fire fee (q :: qs) w).1)).trans ?_
      simp only [(step _ _).1, ← mul_expect, ih.1, ← expect_mul, List.map_cons,
        List.prod_cons]
      rfl
    · refine (split_tapes (k := qs.length) (fun w => ((race fire fee (q :: qs) w).2 : ℚ))).trans ?_
      simp only [(step _ _).2, expect_add_distrib, Fintype.expect_const,
        ← mul_expect, ih.2, ← expect_mul, ec, work, miss, m]

/-- **Correct-side miss rate of a mixed trial.** Suppose only label `b` can fire and its test
hits with probability `p`. A selector choosing `b` with probability `λ` misses with probability
`1-λp`. In particular a lower bound on the success rate gives an upper bound on this miss rate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41. This explicit mixture formula is derived here. -/
theorem miss_side [Fintype S] [Nonempty S] [Fintype R] [Nonempty R] (fire : Bool → R → Bool)
    (q : S → Bool) (b : Bool) (h : ∀ r, fire (!b) r = false) :
    miss fire q = 1 - (𝔼 s, if q s = b then (1 : ℚ) else 0) *
      𝔼 r, if fire b r then (1 : ℚ) else 0 := by
  let sel (s : S) : ℚ := if q s = b then 1 else 0
  let win (r : R) : ℚ := if fire b r then 1 else 0
  have he (s : S) (r : R) : (if fire (q s) r then (0 : ℚ) else 1) = 1 - sel s * win r := by
    cases b <;> cases hs : q s <;> cases hf : fire false r <;> cases ht : fire true r <;>
      simp_all [sel, win]
  rw [miss, ← univ_product_univ, expect_product]
  simp only [he, expect_sub_distrib, Fintype.expect_const, ← mul_expect, ← expect_mul, sel, win]

/-- **Repeated mixed slots.** With the same selector in each of `N` independent slots, let `a`
be its miss rate and `c` its mean charge. No verdict has probability `a^N`; the stopped mean
cost is $c\sum_{j<N}a^j$. This polynomial identity includes a never-firing trial (`a=1`).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41. These finite-horizon formulas are proved here. -/
theorem iid_laws [Fintype S] [Nonempty S] [Fintype R] [Nonempty R] (fire : Bool → R → Bool)
    (fee : Bool → ℕ) (q : S → Bool) (N : ℕ) :
    let qs := List.replicate N q
    (𝔼 w, blank (race fire fee qs w).1) = (miss fire q) ^ N ∧
    (𝔼 w, ((race fire fee qs w).2 : ℚ)) = charge fee q * ∑ j ∈ range N, (miss fire q) ^ j := by
  obtain ⟨hp, hc⟩ := laws fire fee (List.replicate N q)
  refine ⟨by simpa using hp, hc.trans ?_⟩
  clear hp hc
  induction N with
  | zero => simp [work]
  | succ N ih =>
    rw [List.replicate_succ, work, ih, sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]; ring

/-- **Optimal iid mix for unknown truth.**
A true-label call succeeds at rate at least `p` on true instances and a false-label call at rate
at least `q` on false instances, each never firing on the other side. Choose true with
probability `λ`. The guaranteed hit rate is the smaller of `λp` and `(1-λ)q`. The mix
`λ₀=q/(p+q)` maximizes it, equalizing both rates. For positive prices `a,c`, it also minimizes
the mean-charge-per-guaranteed-hit ratio, with optimum `a/p+c/q`. The cost inequality is stated
without division by a possibly zero guaranteed hit rate. These objectives concern iid schedules
and worst-side guarantees, not every adaptive scheduling rule. The hypothesis $0\le\lambda\le1$
is not used by the proof; the displayed identities and inequalities hold for every rational
$\lambda$, and it is kept because $\lambda$ is a probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41, asks only for a class identity. The optimal mix and its unequal-price
guarantee are finite algebraic consequences derived here. -/
theorem optimal_mix (p q a c mix : ℚ) (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (_hmix : mix ∈ Set.Icc (0 : ℚ) 1) :
    let star := q / (p + q)
    let z := p * q / (p + q)
    let v := min (mix * p) ((1 - mix) * q)
    star * p = z ∧ (1 - star) * q = z ∧ v ≤ z ∧
      v * (a / p + c / q) ≤ mix * a + (1 - mix) * c ∧
      z * (a / p + c / q) = star * a + (1 - star) * c := by
  intro u z v
  have hpq : p + q ≠ 0 := by positivity
  have h₁ : v / p ≤ mix := (div_le_iff₀ hp).2 (min_le_left ..)
  have h₂ : v / q ≤ 1 - mix := (div_le_iff₀ hq).2 (min_le_right ..)
  refine ⟨by dsimp [u, z]; ring, by dsimp [u, z]; field_simp; ring, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < p + q)).2
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left (mix * p) ((1 - mix) * q)) hq.le,
      mul_le_mul_of_nonneg_right (min_le_right (mix * p) ((1 - mix) * q)) hp.le]
  · calc
      _ = (v / p) * a + (v / q) * c := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h₁ ha) (mul_le_mul_of_nonneg_right h₂ hc)
  · dsimp [u, z]; field_simp; ring

/-- **Minimax abstention at a fixed horizon.**
Under positive success guarantees `p,q≤1`, no alternative iid mixing probability has a smaller
worst-side `N`-round miss bound than the equalizing choice: its bound is $(1-pq/(p+q))^N$.
Equality is attainable when the active-side success rates equal the stated guarantees. This is a
miss probability, not a wrong verdict. The proof does not use $q\le1$; this bound is retained
because $q$ is a success probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41. This quantitative finite-horizon optimum is not part of the exercise
statement. -/
theorem minimax_horizon (p q mix : ℚ) (hp : 0 < p) (hq : 0 < q) (hp' : p ≤ 1) (_hq' : q ≤ 1)
    (hmix : mix ∈ Set.Icc (0 : ℚ) 1) (N : ℕ) :
    (1 - p * q / (p + q)) ^ N ≤ max ((1 - mix * p) ^ N) ((1 - (1 - mix) * q) ^ N) := by
  have h := (optimal_mix p q 0 0 mix hp hq le_rfl le_rfl hmix).2.2.1
  have hz : p * q / (p + q) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by
    nlinarith [mul_le_mul_of_nonneg_right hp' hq.le])
  rcases le_total (mix * p) ((1 - mix) * q) with hle | hle
  · rw [min_eq_left hle] at h
    exact (pow_le_pow_left₀ (by linarith) (by linarith) N).trans (le_max_left ..)
  · rw [min_eq_right hle] at h
    exact (pow_le_pow_left₀ (by linarith) (by linarith) N).trans (le_max_right ..)

/-- **A budgeted race.** Before making each selected call check its price against the remaining
budget. If it would exceed the budget, return no verdict without invoking that test. Otherwise
pay it, and either return its certificate or continue with the residual budget.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41. This finite monetary/operation cutoff is part of the construction here;
it is not a machine-time statement in the source. -/
def capped (fire : Bool → R → Bool) (fee : Bool → ℕ) :
    (qs : List (S → Bool)) → (Fin qs.length → S × R) → ℕ → Option Bool
  | [], _, _ => none
  | q :: qs, w, B =>
    let b := q (w 0).1
    if fee b ≤ B then
      if fire b (w 0).2 then some b else capped fire fee qs (fun i => w i.succ) (B - fee b)
    else none

private theorem cap_eq (fire : Bool → R → Bool) (fee : Bool → ℕ) (qs : List (S → Bool))
    (w : Fin qs.length → S × R) (B : ℕ) : capped fire fee qs w B =
      if (race fire fee qs w).2 ≤ B then (race fire fee qs w).1 else none := by
  induction qs generalizing B with
  | nil => simp [race, capped]
  | cons q qs ih =>
    let a := fee (q (w 0).1)
    let tail := race fire fee qs (fun i => w i.succ)
    by_cases hp : a ≤ B
    · cases h : fire (q (w 0).1) (w 0).2
      · have iff' : tail.2 ≤ B - a ↔ a + tail.2 ≤ B := by omega
        simp only [race, capped, h, Bool.false_eq_true, ite_false, show fee (q (w 0).1) ≤ B from hp,
          ite_true, ih]; exact if_congr iff' rfl rfl
      · simp [capped, race, h, show fee (q (w 0).1) ≤ B from hp]
    · have ha : ¬ a + tail.2 ≤ B := by omega
      cases h : fire (q (w 0).1) (w 0).2 <;>
        simp [capped, race, h, show ¬fee (q (w 0).1) ≤ B from hp, a, tail] at ha ⊢; omega

/-- **Markov cutoff converse with abstention.** Fix a charged schedule and integer budget `B`.
Its budgeted answer is the original verdict when the stopped cost fits and `none` otherwise;
no new erroneous verdict can arise. The budgeted abstention probability is at most the original
exhaustion probability plus expected stopped charge divided by `B+1`. In particular an always
certifying, sound algorithm of mean charge at most `(B+1)/3` gives one-sided tests with success
at least `2/3` by accepting only the desired certificate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.3, p. 41, asks for both class inclusions. This finite Markov estimate uses actual
stopped costs and allows preexisting abstention. -/
theorem truncation [Fintype S] [Nonempty S] [Fintype R] [Nonempty R] (fire : Bool → R → Bool)
    (fee : Bool → ℕ) (qs : List (S → Bool)) (B : ℕ) :
    (∀ w, capped fire fee qs w B = if (race fire fee qs w).2 ≤ B then (race fire fee qs w).1
      else none) ∧ (𝔼 w, blank (capped fire fee qs w B)) ≤
        (qs.map (miss fire)).prod + work fire fee qs / (B + 1 : ℚ) := by
  refine ⟨fun w => cap_eq .., ?_⟩
  have pos : (0 : ℚ) < B + 1 := by positivity
  have single (w) : blank (capped fire fee qs w B) ≤ blank (race fire fee qs w).1 +
      (race fire fee qs w).2 / (B + 1 : ℚ) := by
    rw [cap_eq]; split_ifs with h
    · linarith [show (0 : ℚ) ≤ (race fire fee qs w).2 / (B + 1 : ℚ) by positivity]
    · have he : (1 : ℚ) ≤ (race fire fee qs w).2 / (B + 1 : ℚ) :=
        (le_div_iff₀ pos).2 (by rw [one_mul]; exact_mod_cast (by omega : B + 1 ≤ _))
      cases (race fire fee qs w).1 <;> simp [blank] <;> linarith
  obtain ⟨hp, hc⟩ := laws fire fee qs
  simpa only [expect_add_distrib, ← expect_div, hp, hc] using
    (expect_le_expect (s := univ) fun w _ => single w)

end OneSidedCertificateRace
