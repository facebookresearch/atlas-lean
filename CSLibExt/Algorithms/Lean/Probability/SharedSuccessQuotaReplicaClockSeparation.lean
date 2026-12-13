/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-! # Comparing shared-quota clocks that have identical single-run readings -/

@[expose] public section
namespace QuotaReplica

/-- **The count register averages a payoff over a fixed number of Bernoulli ticks.**
For a rational speed $p$ in the unit interval, each tick succeeds independently with chance $p$.
A count-dependent payoff is evaluated at the final number of successes. At horizon zero the
count is zero. The same algebraic definition also makes sense for formal rational parameters.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite randomized
computations. The quota-clock register is local. Defined here. -/
def single (p : ℚ) : ℕ → (ℕ → ℚ) → ℚ
  | 0,f => f 0
  | n+1,f => (1-p)*single p n f+p*single p n (fun k => f (k+1))

/-- **Two clocks sharing a hidden quota both finish when its value is at most their smaller count.**
The quota distribution enters through its cumulative mass function $F$ on natural numbers.
Conditional on the quota the two trials use independent Bernoulli ticks of the same rational
speed and the same finite horizon. The result is the raw probability of joint completion when
$F$ is a normalized cumulative law. The expression also permits arbitrary rational payoffs.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random trial
outcomes. The shared-quota joint completion reading is local. Defined here. -/
def paired (p : ℚ) (t : ℕ) (F : ℕ → ℚ) := single p t (fun i => single p t (fun j => F (min i j)))

private theorem mix (p a b : ℚ) (t) (F G : ℕ → ℚ) :
    single p t (fun i => a*F i+b*G i) = a*single p t F+b*single p t G := by
  induction t generalizing F G with
  | zero => rfl
  | succ t ih =>
    simp only [single,ih]; ring

private theorem const (p : ℚ) (t : ℕ) (a : ℚ) : single p t (fun _ => a) = a := by
  induction t with
  | zero => rfl
  | succ t ih => rw [single,ih]; ring

private theorem congrOn (p : ℚ) (n) (F G : ℕ → ℚ) (eq : ∀ i ≤ n, F i = G i) :
    single p n F = single p n G := by
  induction n generalizing F G with
  | zero => exact eq 0 le_rfl
  | succ n ih =>
    simp only [single]; rw [ih F G (fun i h => eq i (by omega)),
      ih (fun j => F (j+1)) (fun j => G (j+1)) (fun j h => eq _ (by omega))]

private theorem lastOnly (p : ℚ) (n) (F G : ℕ → ℚ) (eq : ∀ i < n, F i = G i) :
    single p n F-single p n G = p^n*(F n-G n) := by
  induction n generalizing F G with
  | zero => simp [single]
  | succ n ih =>
    have a:=congrOn p n F G (fun i hi => eq i (by omega))
    have b:=ih (fun j => F (j+1)) (fun j => G (j+1)) (fun j hj => eq _ (by omega))
    simp only [single]; rw [a,pow_succ]; linear_combination p*b

private theorem invert (p : ℚ) (hp : p ≠ 0) (F G : ℕ → ℚ) (T : ℕ)
    (same : ∀ t ≤ T, single p t F = single p t G) : ∀ i ≤ T, F i = G i := by
  intro i; induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro le; have a:=lastOnly p i F G (fun k lt => ih k lt (by omega))
    rw [same i le,sub_self] at a
    exact sub_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_left (pow_ne_zero _ hp))

private theorem thinning (q r : ℚ) (t) (F : ℕ → ℚ) :
    single q t (fun m => single r m F) = single (q*r) t F := by
  induction t generalizing F with
  | zero => rfl
  | succ t ih =>
    change (1-q)*single q t (fun m => single r m F) +
      q*single q t (fun m => (1-r)*single r m F+r*single r m (fun j => F (j+1))) = _
    rw [mix,ih,ih (fun j => F (j+1))]; simp only [single]; ring

private theorem monoOn (p : ℚ) (nn : 0 ≤ p) (ub : p ≤ 1) (t) (F G : ℕ → ℚ)
    (dom : ∀ i ≤ t, F i ≤ G i) : single p t F ≤ single p t G := by
  induction t generalizing F G with
  | zero => exact dom 0 le_rfl
  | succ t ih =>
    simp only [single]; apply add_le_add
    · exact mul_le_mul_of_nonneg_left (ih _ _ (fun i h => dom i (by omega))) (sub_nonneg.mpr ub)
    · exact mul_le_mul_of_nonneg_left (ih _ _ (fun i h => dom _ (by omega))) nn

private theorem ltEnd (p : ℚ) (pos : 0 < p) (ub : p ≤ 1) (t) (F G : ℕ → ℚ)
    (dom : ∀ i ≤ t, F i ≤ G i) (end' : F t < G t) : single p t F < single p t G := by
  induction t generalizing F G with
  | zero => exact end'
  | succ t ih =>
    simp only [single]; apply add_lt_add_of_le_of_lt
    · exact mul_le_mul_of_nonneg_left (monoOn p pos.le ub _ _ _ (fun i h => dom i (by omega)))
        (sub_nonneg.mpr ub)
    · exact mul_lt_mul_of_pos_left (ih _ _ (fun i h => dom _ (by omega)) end') pos

private theorem ltZero (p : ℚ) (nn : 0 ≤ p) (ub : p < 1) (t) (F G : ℕ → ℚ)
    (dom : ∀ i ≤ t, F i ≤ G i) (start : F 0 < G 0) : single p t F < single p t G := by
  induction t generalizing F G with
  | zero => exact start
  | succ t ih =>
    simp only [single]; apply add_lt_add_of_lt_of_le
    · exact mul_lt_mul_of_pos_left (ih _ _ (fun i h => dom i (by omega)) start) (sub_pos.mpr ub)
    · exact mul_le_mul_of_nonneg_left (monoOn p nn ub.le _ _ _ (fun i h => dom _ (by omega))) nn

private theorem commute (p q : ℚ) (n m : ℕ) (f : ℕ → ℕ → ℚ) :
    single p n (fun i => single q m (f i)) = single q m (fun j => single p n (fun i => f i j)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [single,ih,ih (fun i => f (i+1)),←mix]; rfl

private theorem compareCounts (r : ℚ) (pos : 0 < r) (ub : r < 1) (F : ℕ → ℚ) (inc : Monotone F)
    (i j : ℕ) : single r i (fun a => single r j (fun b => F (min a b))) ≤ single r (min i j) F := by
  rcases le_total i j with h|h
  · rw [min_eq_left h]; apply monoOn r pos.le ub.le; intro a _
    rw [←const r j (F a)]; exact monoOn _ pos.le ub.le _ _ _ (fun b _ => inc (min_le_left ..))
  · rw [min_eq_right h,commute]; apply monoOn r pos.le ub.le; intro b _
    rw [←const r i (F b)]; exact monoOn _ pos.le ub.le _ _ _ (fun a _ => inc (min_le_right ..))

private theorem diagonal (r : ℚ) (pos : 0 < r) (ub : r < 1) (F : ℕ → ℚ) (inc : Monotone F)
    (t : ℕ) (live : F 0 < F t) :
    single r t (fun a => single r t (fun b => F (min a b))) < single r t F := by
  apply ltEnd r pos ub.le
  · intro a _; rw [←const r t (F a)]
    exact monoOn _ pos.le ub.le _ _ _ (fun b _ => inc (min_le_left ..))
  · rw [←const r t (F t)]; apply ltZero r pos.le ub
    · intro b _; exact inc (min_le_left ..)
    · simpa using live

/-- **Shared-quota replica readings strictly separate serially equal fits at every live deadline.**
The two rational trial speeds are positive, the faster one at most one.
The slower quota has a nondecreasing cumulative mass profile $F$; the rival
profile $G$ need only be rational. Single-run completion agrees from time
zero through $T$. At each measured deadline $t$ with $F(t)>F(0)$, the slower
clock has strictly smaller joint completion for two replicas that share their
quota but use independent trials. There is no assumption on mass beyond $T$.
On the observable count range, the rival profile is forced to equal the
slower profile averaged under success thinning by the speed ratio.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite randomized
computation. The hidden-quota comparison with shared replicas is local. Proved here. -/
theorem separate (p q : ℚ) (hp : 0 < p) (pq : p < q) (hq : q ≤ 1) (F G : ℕ → ℚ)
    (inc : Monotone F) (T : ℕ) (same : ∀ n ≤ T, single p n F = single q n G) :
    (∀ m ≤ T, G m = single (p/q) m F) ∧
    ∀ t ≤ T, F 0 < F t → paired p t F < paired q t G := by
  let r:=p/q; have qp:=hp.trans pq; have rp : 0 < r := div_pos hp qp
  have low : r < 1 := (div_lt_one qp).mpr pq
  have prod : q*r = p := by dsimp [r]; field_simp
  have live := invert q qp.ne' G (fun m => single r m F) T
    (fun t le => by rw [thinning,prod,←same t le])
  refine ⟨live,?_⟩; intro t le nonzero
  let f:=fun a b => F (min a b)
  let slow:=fun i j => single r i (fun a => single r j (f a))
  have expand : paired p t F = single q t (fun i => single q t (slow i)) := by
    unfold paired; dsimp only [slow,f]; conv_lhs => rw [←prod,←thinning]
    apply congrArg (single q t); funext i
    have exch:=commute r q i t (fun a j => single r j (fun b => F (min a b)))
    rw [←exch]; apply congrArg (single r i); funext a; rw [thinning,prod]
  rw [expand]; unfold paired; apply ltEnd q qp hq
  · intro i hi; apply monoOn q qp.le hq; intro j hj; rw [live _ (by omega)]
    exact compareCounts r rp low F inc i j
  · apply ltEnd q qp hq
    · intro j hj; rw [live _ (by omega)]; exact compareCounts r rp low F inc t j
    · rw [min_self,live t le]; exact diagonal r rp low F inc t nonzero

end QuotaReplica
