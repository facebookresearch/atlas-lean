/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # A fixed-budget wager that changes the pool odds -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PoolStakeResponse

/-- **Expected receipt from a two-sided pool.** Other bettors have staked $a,b>0$ on the
two outcomes. A new stake of size $K$ puts $x$ on the first and $K-x$ on the second. The
winning side divides the entire pool in proportion to stakes, without a house deduction.
The first outcome occurs with known probability $p$. Since the total stake is fixed,
maximizing the gross receipt also maximizes the expected net gain.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 2.1.1, p. 34, gives a betting game.
The shared-pool receipts with endogenous odds are defined here. -/
def receipt (p a b K x : ℝ) := (a + b + K) * (p * x / (a + x) + (1 - p) * (K - x) / (b + K - x))

/-- **Optimal stake allocation with price impact.** Set $A=\sqrt{pa}$, $B=\sqrt{(1-p)b}$
and $T=a+b+K$. The unique best stake on the first outcome is $TA/(A+B)-a$ clipped to the
interval $[0,K]$. For every feasible stake, its shortfall from the unconstrained ceiling
$T-(A+B)^2$ is the square of $A(b+K-x)-B(a+x)$ divided by $(a+x)(b+K-x)$. Thus the
ceiling is attained on the budget interval exactly when the unclipped allocation is feasible.
Both outside pools and both outcome probabilities are strictly positive; zero budget is allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 2.1.1, p. 34, uses wagering payoffs.
The optimizing pool split and its square-loss identity are proved here. -/
theorem best (p a b K : ℝ) (prob : p ∈ Set.Ioo 0 1) (pa : 0 < a) (pb : 0 < b) (nk : 0 ≤ K) :
    let T := a + b + K; let A := Real.sqrt (p * a); let B := Real.sqrt ((1 - p) * b)
    let z := T * A / (A + B) - a; let c := max 0 (min K z)
    c ∈ Set.Icc 0 K ∧ (∀ x ∈ Set.Icc 0 K,
      T - (A + B) ^ 2 - receipt p a b K x=
        (A * (b + K - x) - B * (a + x)) ^ 2 / ((a + x) * (b + K - x)) ∧
      receipt p a b K x ≤ receipt p a b K c ∧ (receipt p a b K x=receipt p a b K c ↔ x=c)) ∧
      (receipt p a b K c=T - (A + B) ^ 2 ↔ z ∈ Set.Icc 0 K) := by
  intro T A B z c
  have ha : 0 < A := Real.sqrt_pos.2 (mul_pos prob.1 pa)
  have hb : 0 < B := Real.sqrt_pos.2 (mul_pos (sub_pos.mpr prob.2) pb)
  have A2 : A ^ 2=p * a := Real.sq_sqrt (mul_nonneg prob.1.le pa.le)
  have B2 : B ^ 2=(1 - p) * b := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr prob.2.le) pb.le)
  have hz : (z + a) * (A + B)=T * A := by dsimp [z]; field_simp [(add_pos ha hb).ne']; ring
  have cc : c ∈ Set.Icc 0 K := ⟨le_max_left .., max_le nk (min_le_left ..)⟩
  have bal x : A * (b + K - x) - B * (a + x)=(z - x) * (A + B) := by
    dsimp [T] at hz; linarith only [hz]
  have den x (ok : x ∈ Set.Icc 0 K) : 0 < a + x ∧ 0 < b + K - x := by
    obtain ⟨l, h⟩ := ok; constructor <;> linarith
  have loss x (ok : x ∈ Set.Icc 0 K) : T - (A + B) ^ 2 - receipt p a b K x=
      (A * (b + K - x) - B * (a + x)) ^ 2 / ((a + x) * (b + K - x)) := by
    obtain ⟨u, v⟩ := den x ok; dsimp [receipt, T]; field_simp; ring_nf at A2 B2 ⊢; rw [A2, B2]; ring
  have less x y (fx : x ∈ Set.Icc 0 K) (fy : y ∈ Set.Icc 0 K) (xy : x < y) :
      (y ≤ z → receipt p a b K x < receipt p a b K y) ∧
      (z ≤ x → receipt p a b K y < receipt p a b K x) := by
    obtain ⟨u, v⟩ := den x fx; obtain ⟨w, t⟩ := den y fy
    let Q := A ^ 2 * (b + K - x) * (b + K - y) - B ^ 2 * (a + x) * (a + y)
    have eq : (receipt p a b K y - receipt p a b K x)*
        ((a + x) * (a + y) * (b + K - x) * (b + K - y))=
        T * (y - x) * Q := by dsimp [Q, receipt, T]; rw [A2, B2]; field_simp; ring
    have tp : 0 < T * (y - x) := mul_pos (by dsimp [T]; linarith) (sub_pos.mpr xy)
    have mult := mul_pos (mul_pos (mul_pos u w) v) t
    constructor
    · intro yz; have h := mul_pos (sub_pos.mpr (xy.trans_le yz)) (add_pos ha hb)
      have k := mul_nonneg (sub_nonneg.mpr yz) (add_pos ha hb).le
      rw [← bal] at h k
      have pos : 0 < Q := by
        dsimp [Q]; nlinarith only [mul_pos h (mul_pos ha t), mul_nonneg k (mul_pos hb u).le]
      by_contra! bad; linarith only [eq, mul_pos tp pos,
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) mult.le]
    · intro zx; have h := mul_neg_of_neg_of_pos (sub_neg.mpr (zx.trans_lt xy)) (add_pos ha hb)
      have k := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr zx) (add_pos ha hb).le
      rw [← bal] at h k
      have neg : Q < 0 := by
        dsimp [Q]; nlinarith only [mul_neg_of_neg_of_pos h (mul_pos hb u),
          mul_nonpos_of_nonpos_of_nonneg k (mul_pos ha t).le]
      by_contra! bad; linarith only [eq, mul_neg_of_pos_of_neg tp neg,
        mul_nonneg (sub_nonneg.mpr bad) mult.le]
  refine ⟨cc, ?_, ?_⟩
  · intro x fx; refine ⟨loss x fx, ?_⟩; rcases lt_trichotomy x c with h|rfl|h
    · have yz : c ≤ z := by dsimp [c] at *; rcases fx with ⟨l, r⟩; grind
      have lt := (less x c fx cc h).1 yz; exact ⟨lt.le, by grind⟩
    · simp
    · have zx : z ≤ c := by dsimp [c] at *; rcases fx with ⟨l, r⟩; grind
      have lt := (less c x cc fx h).2 zx; exact ⟨lt.le, by grind⟩
  · have l := loss c cc; rw [bal] at l
    constructor
    · intro e; rw [e, sub_self] at l; have h := (div_eq_zero_iff.mp l.symm)
      have t := (den c cc); have v := h.resolve_right (mul_pos t.1 t.2).ne'
      have base : (z - c) * (A + B)=0 := by nlinarith only [v]
      have eq := (mul_eq_zero.mp base).resolve_right (add_pos ha hb).ne'
      rwa [sub_eq_zero.mp eq]
    · rintro ⟨lo, hi⟩; have e : c=z := by dsimp [c]; simp [min_eq_right hi, max_eq_right lo]
      rw [e, sub_self, zero_mul, zero_pow (by decide), zero_div] at l; rw [e]; linarith

end MathlibExt.GameTheory.PoolStakeResponse
