/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Time smoothing for a half-lazy walk

A half-lazy walk makes a fair hold-or-move decision at each step. Its endpoint is the endpoint of
the ordinary walk at a binomially distributed time. Smoothing this random clock bounds the effect
of changing the walk length on any endpoint event; no spectral expansion assumption is needed.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, joint draft of
8 January 2007, proof of Claim 18.32, pp. 374–375 and Figure 18.6,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the comparison of endpoint laws,
not the full plurality or gap-amplification claim.
-/

public section

namespace ProbabilityTheory.LazyClock

open Finset

/-- **Average a payoff at the number of heads in fair independent tosses.**
With no tosses the count is zero. Each extra toss either leaves it unchanged or advances it by
one, with equal weight. Rational payoffs can be evaluated exactly; probability statements below
use real payoffs.

Source: Arora and Barak, 8 January 2007 draft, proof of Claim 18.32, p. 374,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The fair binomial clock counts the real
moves, not the visits to distinct vertices. -/
@[expose] def clock {K : Type*} [Field K] : ℕ → (ℕ → K) → K
  | 0, f => f 0
  | n + 1, f => (clock n f + clock n (fun k ↦ f (k + 1))) / 2

private theorem const_clock (n : ℕ) (a : ℝ) : clock n (fun _ ↦ a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [clock, ih]

private theorem linear (n : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    clock n (fun k ↦ a * f k + b * g k) = a * clock n f + b * clock n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change (clock n _ + clock n (fun k ↦ a * f (k + 1) + b * g (k + 1))) / 2 = _
    rw [ih, ih]; simp only [clock]; ring

private theorem mono (n : ℕ) {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) : clock n f ≤ clock n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih => dsimp only [clock]; gcongr
                 · exact ih h
                 · exact ih (fun k ↦ h (k + 1))

private theorem weighted (n : ℕ) (f : ℕ → ℝ) :
    clock (n + 1) (fun k ↦ (k : ℝ) * f k) = (n + 1 : ℝ) / 2 * clock n (fun k ↦ f (k + 1)) := by
  induction n generalizing f with
  | zero => simp [clock]; ring
  | succ n ih =>
    let g (k : ℕ) := f (k + 1)
    have he : clock (n + 1) (fun k ↦ (↑(k + 1 : ℕ) : ℝ) * f (k + 1)) =
        clock (n + 1) (fun k ↦ (k : ℝ) * g k) + clock (n + 1) g := by
      convert linear (n + 1) 1 1 (fun k ↦ (k : ℝ) * g k) g using 1
      · congr 1; funext k; dsimp [g]; push_cast; ring
      · ring
    change (clock (n + 1) (fun k ↦ (k : ℝ) * f k) + _) / 2 = _
    rw [he, ih, ih]; dsimp only [clock, g]; push_cast; ring

private theorem square (n : ℕ) (a : ℝ) :
    clock n (fun k ↦ (2 * (k : ℝ) - n + a) ^ 2) = n + a ^ 2 := by
  induction n generalizing a with
  | zero => simp [clock]
  | succ n ih =>
    have h0 (k : ℕ) : 2 * (k : ℝ) - (n + 1 : ℕ) + a = 2 * k - n + (a - 1) := by push_cast; ring
    have h1 (k : ℕ) : 2 * (↑(k + 1 : ℕ) : ℝ) - (n + 1 : ℕ) + a = 2 * k - n + (a + 1) := by
      push_cast; ring
    rw [clock]; simp_rw [h1, h0]; rw [ih, ih]; push_cast; ring

private theorem step_bound (n : ℕ) (f : ℕ → ℝ) (hf : ∀ k, f k ∈ Set.Icc 0 1) :
    |clock (n + 1) f - clock n f| ≤ 1 / Real.sqrt (n + 1) := by
  let N : ℝ := n + 1
  let z (k : ℕ) : ℝ := 2 * k - N
  have hN : 0 < N := by dsimp [N]; positivity
  have hs := Real.sq_sqrt hN.le
  have hpos := Real.sqrt_pos.mpr hN
  have he : clock (n + 1) (fun k ↦ z k * f k) = N * (clock (n + 1) f - clock n f) := by
    calc
      _ = clock (n + 1) (fun k ↦ 2 * ((k : ℝ) * f k) + (-N) * f k) := by
        congr 1; funext k; dsimp [z]; ring
      _ = _ := by rw [linear, weighted]; dsimp only [N, clock]; ring
  have hsq : clock (n + 1) (fun k ↦ (z k) ^ 2) = N := by simpa [z,N] using square (n + 1) 0
  have cmp (a : ℝ) (ha : |a| ≤ 1) :
      clock (n + 1) (fun k ↦ 2 * Real.sqrt N * a * (z k * f k)) ≤ N + N := by
    have hp (k) : 2 * Real.sqrt N * a * (z k * f k) ≤ (z k) ^ 2 + N := by
      have hb : |a * f k| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (hf k).1]
        exact (mul_le_mul_of_nonneg_right ha (hf k).1).trans (by simpa using (hf k).2)
      have hz := le_abs_self (z k * (a * f k))
      rw [abs_mul] at hz
      have hm := mul_le_mul_of_nonneg_left hb (abs_nonneg (z k))
      nlinarith [sq_nonneg (|z k| - Real.sqrt N), sq_abs (z k),
        mul_le_mul_of_nonneg_left (show z k * (a * f k) ≤ |z k| by nlinarith) hpos.le]
    have hc := mono (n + 1) hp
    calc
      _ ≤ _ := hc
      _ = _ := by
        have H := linear (n + 1) 1 1 (fun k ↦ (z k) ^ 2) (fun _ ↦ N)
        simp only [one_mul, const_clock] at H
        exact H.trans (congrArg (· + N) hsq)
  have scale (a : ℝ) : clock (n + 1) (fun k ↦ 2 * Real.sqrt N * a * (z k * f k)) =
      2 * Real.sqrt N * a * (N * (clock (n + 1) f - clock n f)) := by
    simpa [he] using linear (n + 1) (2 * Real.sqrt N * a) 0 (fun k ↦ z k * f k) (fun _ ↦ 0)
  have hA := cmp 1 (by norm_num); have hB := cmp (-1) (by norm_num)
  rw [scale] at hA hB
  change |clock (n + 1) f - clock n f| ≤ 1 / Real.sqrt N
  rw [le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_le]
  constructor <;> nlinarith [mul_pos hN (show (0 : ℝ)<2 by norm_num)]

/-- **Changing the number of fair tosses changes any event payoff only slowly.**
For every payoff taking values in $[0,1]$, adding $k$ tosses to $t$ fair tosses changes its
expectation by at most $k/\sqrt{t+1}$. The statement includes $t=0$ and $k=0$.

Source: Arora and Barak, 8 January 2007 draft, proof of Claim 18.32, pp. 374–375,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This gives an explicit integer-time bound
for the binomial smoothing used there. The proof here uses a centered second moment. -/
theorem clock_shift (t k : ℕ) (f : ℕ → ℝ) (hf : ∀ j, f j ∈ Set.Icc 0 1) :
    |clock (t + k) f - clock t f| ≤ k / Real.sqrt (t + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := step_bound (t + k) f hf
    have hr : Real.sqrt ((t : ℝ) + 1) ≤ Real.sqrt ((t + k : ℕ) + 1 : ℝ) := by
      gcongr; exact_mod_cast Nat.le_add_right t k
    calc
      _ ≤ |clock (t + k + 1) f - clock (t + k) f| + |clock (t + k) f - clock t f| := abs_sub_le ..
      _ ≤ 1 / Real.sqrt ((t + k : ℕ) + 1 : ℝ) + k / Real.sqrt (t + 1) := add_le_add hs ih
      _ ≤ _ := by
        rw [Nat.cast_succ, add_div]; linarith [one_div_le_one_div_of_le (by positivity) hr]

/-- **Endpoint payoff of the half-lazy labeled walk.**
At each step a fair coin chooses between holding and moving with a uniform, independently
chosen port. The payoff is evaluated at the final vertex. A real port may itself be a loop.
Over the rationals or reals, a nonempty port type gives a probability law.

Source: Arora and Barak, 8 January 2007 draft, proof of Claim 18.32, p. 374,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Holding ports correspond to the source's
half self-loops. No stationarity or undirectedness is needed for this endpoint calculation. -/
@[expose] def endpoint {K V L : Type*} [Field K] [Fintype L] (go : V → L → V) :
    ℕ → (V → K) → V → K
  | 0, f, v => f v
  | t + 1, f, v => (endpoint go t f v + endpoint go t
      (fun a ↦ (∑ l, f (go a l)) / (Fintype.card L : K)) v) / 2

/-- **The half-lazy endpoint is the ordinary walk observed at a binomial time.**
Fix the start vertex $v$, move rule and final payoff $f$. If $P$ averages over the real ports,
the $t$-step lazy endpoint payoff equals the fair binomial average of $(P^j f)(v)$. Each of
the $t$ opportunities holds or moves independently; the nonholding kernel is fixed in time.

Source: Arora and Barak, 8 January 2007 draft, proof of Claim 18.32, p. 374,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the two-stage sampling identity
used there, expressed for the payoff of any final vertex. -/
theorem endpoint_eq_clock {V L : Type*} [Fintype L] (go : V → L → V) (t : ℕ) (f : V → ℝ) (v : V) :
    let P := fun (g : V → ℝ) a ↦ (∑ l, g (go a l)) / (Fintype.card L : ℝ)
    endpoint go t f v = clock t (fun j ↦ (P^[j]) f v) := by
  intro P; induction t generalizing f with
  | zero => rfl
  | succ t ih => rw [endpoint, clock, ih, ih]; rfl

/-- **Perturbing the length changes every endpoint event by at most a square-root-scale error.**
For any start, nonempty finite port type and final payoff in $[0,1]$, the difference between
$t+k$ and $t$ lazy steps is at most $k/\sqrt{t+1}$. In particular this holds for an indicator,
so it bounds the statistical distance of endpoint laws and of any deterministic label read there.

Source: Arora and Barak, 8 January 2007 draft, proof of Claim 18.32, pp. 374–375,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the time comparison in that
argument. Alphabet size and plurality are used only in its later application, not in this bound. -/
theorem endpoint_shift {V L : Type*} [Fintype L] [Nonempty L] (go : V → L → V) (v : V)
    (t k : ℕ) (f : V → ℝ) (hf : ∀ a, f a ∈ Set.Icc 0 1) :
    |endpoint go (t + k) f v - endpoint go t f v| ≤ k / Real.sqrt (t + 1) := by
  let P := fun (g : V → ℝ) a ↦ (∑ l, g (go a l)) / (Fintype.card L : ℝ)
  rw [endpoint_eq_clock, endpoint_eq_clock]; apply clock_shift
  suffices all : ∀ j a, (P^[j]) f a ∈ Set.Icc 0 1 from fun j ↦ all j v
  intro j; induction j with
  | zero => exact hf
  | succ j ih =>
    intro a; rw [Function.iterate_succ_apply']; dsimp only [P]
    constructor
    · exact div_nonneg (sum_nonneg (fun l _ ↦ (ih (go a l)).1)) (Nat.cast_nonneg _)
    · apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
      exact (sum_le_sum (fun l (_ : l ∈ univ) ↦ (ih (go a l)).2)).trans_eq (by simp)

/-- **Independent walks still hit two plurality labels after shifting their lengths.**
Suppose each of two labels has probability at least $1/W$ at time $t$, where $W>0$. Run the
first walk for $t+k$ steps and the second for $t-k$, with $k\le t$. If
$k/\sqrt{t-k+1}\le 1/(4W)$, then the product of the resulting hit probabilities is at least
$1/(2W^2)$. For independent walks the product is their joint probability. The labels can be
chosen as modes of two $W$-symbol distributions, but need not actually maximize them.

Source: Arora and Barak, 8 January 2007 draft, Claim 18.32 and Figure 18.6, pp. 374–375,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This gives the conditional endpoint
estimate. Sampling the central edge uniformly in a regular graph is a separate step. -/
theorem shifted_pair {V L : Type*} [Fintype L] [Nonempty L] (go : V → L → V) (v w : V)
    (f g : V → ℝ) (hf : ∀ a, f a ∈ Set.Icc 0 1) (hg : ∀ a, g a ∈ Set.Icc 0 1)
    {t k W : ℕ} (hk : k ≤ t) (hW : 0 < W) (hu : 1 / (W : ℝ) ≤ endpoint go t f v)
    (hw : 1 / (W : ℝ) ≤ endpoint go t g w)
    (hs : (k : ℝ) / Real.sqrt (((t - k : ℕ) : ℝ) + 1) ≤ 1 / (4 * (W : ℝ))) :
    1 / (2 * (W : ℝ) ^ 2) ≤ endpoint go (t + k) f v * endpoint go (t - k) g w := by
  have a := endpoint_shift go v t k f hf
  have b := endpoint_shift go w (t - k) k g hg
  rw [Nat.sub_add_cancel hk] at b
  have hl : Real.sqrt (((t - k : ℕ) : ℝ) + 1) ≤ Real.sqrt ((t : ℝ) + 1) := by
    gcongr; exact_mod_cast (Nat.sub_le t k)
  have hc := (div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity) hl).trans hs
  have hpos : (0 : ℝ) < W := by exact_mod_cast hW
  have splitW : 3 / (4 * (W : ℝ)) + 1 / (4 * (W : ℝ)) = 1 / (W : ℝ) := by field_simp; ring
  have e1 : 3 / (4 * (W : ℝ)) ≤ endpoint go (t + k) f v := by
    linarith only [(abs_le.mp a).1, hu, hc, splitW]
  have e2 : 3 / (4 * (W : ℝ)) ≤ endpoint go (t - k) g w := by
    linarith only [(abs_le.mp b).2, hw, hs, splitW]
  calc
    _ ≤ (3 / (4 * (W : ℝ))) * (3 / (4 * (W : ℝ))) := by field_simp; nlinarith
    _ ≤ _ := mul_le_mul e1 e2 (by positivity)
      ((by positivity : (0 : ℝ) ≤ 3 / (4 * (W : ℝ))).trans e1)

end ProbabilityTheory.LazyClock
