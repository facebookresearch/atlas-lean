/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic

/-! # Participation guarantees on a lossy ring of side payments -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LossyExchangeRing
open Finset Function

/-- **Discounted upstream surplus.** For a map $p : I \to I$, $g : I \to \mathbb{R}$, a real
number $a$, $i \in I$ and $k \in \mathbb{N}$, the survey is the sum
$\sum_{j=0}^{k-1} a^j g(p^j(i))$ over $i$ and its $k-1$ nearest predecessors; it is $0$ when
$k = 0$. In the intended use, $a$ is the fraction of a payment that survives one link.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 12.2, p. 205, discusses the value
available to a group. The directed and lossy payment arrangement is defined here. -/
def survey {I : Type*} (pred : I → I) (g : I → ℝ) (a : ℝ) (i : I) : ℕ → ℝ
  | 0 => 0
  | k + 1 => g i + a * survey pred g a (pred i) k

/-- **At the best guarantee all participants keep the same surplus.** Let $I$ be a finite
nonempty set of participants, $p : I \to I$ a predecessor map with $p^n(i) = i$ for all $i$,
for some $n>0$, such that every participant is reached from every start by iterating $p$, and
let $0<a<1$. Let $g_i$ be participant $i$'s initial surplus, of any sign. A schedule is a map
$t$ with every $t_i \ge 0$: participant $p(i)$ pays $t_{p(i)}$ to $i$, of which $a\,t_{p(i)}$
arrives, so $i$ keeps $g_i + a\,t_{p(i)} - t_i$. Put
$w_i = \frac{1}{1-a^n}\sum_{j=0}^{n-1} a^j g_{p^j(i)}$ and $m = \min_i w_i$. Then $(1-a)m$ is
the greatest $z$ for which some schedule leaves every participant at least $z$. The schedule
$t_i = w_i - m$ is the only one that does so for $z = (1-a)m$; under it every participant
keeps exactly $(1-a)m$, and $t_i = 0$ exactly when $w_i = m$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 12.2, p. 205, compares the assigned
payoff with an alternative. The common guarantee and unique payments are derived here. -/
theorem guarantee {I : Type*} [Fintype I] [Nonempty I] (pred : I → I) (g : I → ℝ)
    (a : ℝ) (rate : a ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (nn : 0 < n)
    (cycle : ∀ i, (pred^[n]) i = i) (tour : ∀ i j, ∃ k, (pred^[k]) i = j) :
    let w := fun i => survey pred g a i n / (1 - a ^ n); let m := univ.inf' univ_nonempty w
    let floor := (1 - a) * m; let pay := fun i => w i - m
    let net := fun (t : I → ℝ) i => g i + a * t (pred i) - t i
    let ok := fun t z => ∀ i, 0≤t i ∧ z≤net t i
    IsGreatest {z | ∃ t, ok t z} floor ∧ (∀ t, ok t floor ↔ t=pay) ∧
      (∀ i, net pay i=floor) ∧ ∀ i, pay i=0 ↔ w i=m := by
  classical
  intro w m floor pay net ok
  have ap := rate.1; have au := rate.2
  have power := pow_lt_one₀ ap.le au nn.ne'
  have den : 0<1 - a ^ n := sub_pos.mpr power
  have edge k i : survey pred g a i (k + 1)=survey pred g a i k + a ^ k * g ((pred^[k]) i) := by
    induction k generalizing i with
    | zero => simp [survey]
    | succ k ih =>
      simp only [survey, iterate_succ_apply, pow_succ] at *
      have e := ih (pred i); nlinarith only [congrArg (fun v : ℝ => a * v) e]
  have eq i : w i=g i + a * w (pred i) := by
    have e := edge n i; rw [cycle, survey] at e
    dsimp [w]; field_simp; nlinarith only [e]
  have low i : m≤w i := inf'_le _ (mem_univ i)
  obtain ⟨b, _, eb⟩ := exists_mem_eq_inf' univ_nonempty w
  have wm : w b=m := eb.symm
  have val i : net pay i=floor := by dsimp [net, pay, floor]; nlinarith only [eq i]
  have att : ok pay floor := fun i => ⟨sub_nonneg.mpr (low i), (val i).ge⟩
  have iter (v : I → ℝ) (step : ∀ i, v i≤a * v (pred i)) k i : v i≤a ^ k * v ((pred^[k]) i) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply, pow_succ]
      nlinarith only [step i, mul_le_mul_of_nonneg_left (ih (pred i)) ap.le]
  have upper t z (h : ok t z) i : t i≤w i - z / (1 - a) := by
    let v := fun i => t i - w i + z / (1 - a)
    have zz : z / (1 - a) * (1 - a)=z := div_mul_cancel₀ _ (sub_pos.mpr au).ne'
    have step i : v i≤a * v (pred i) := by
      have e := (h i).2; dsimp [v, net] at e ⊢; nlinarith only [e, zz, eq i]
    have im := iter v step n i; rw [cycle] at im
    by_contra! bad; have p : 0<v i := by dsimp [v]; linarith only [bad]
    nlinarith only [im, mul_pos den p]
  refine ⟨⟨⟨pay, att⟩, ?_⟩, ?_, val, ?_⟩
  · rintro z ⟨t, h⟩; have u := upper t z h b; rw [wm] at u
    have x := (h b).1
    have zle := (div_le_iff₀ (sub_pos.mpr au)).mp (show z / (1 - a)≤m by linarith only [u, x])
    exact zle.trans_eq (mul_comm ..)
  · intro t; constructor
    · intro h; let v := fun i => t i - pay i
      have step i : v i≤a * v (pred i) := by
        have e := (h i).2; have f := val i; dsimp [net] at e f; dsimp [v]; linarith only [e, f]
      have hi i : v i≤0 := by
        have e := upper t floor h i
        dsimp [floor, pay, v] at *
        rw [mul_comm (1 - a) m, mul_div_cancel_right₀ _ (sub_pos.mpr au).ne'] at e
        linarith only [e]
      have b0 : 0≤v b := by dsimp [v, pay]; rw [wm, sub_self, sub_zero]; exact (h b).1
      funext i; obtain ⟨k, ki⟩ := tour b i; have e := iter v step k b; rw [ki] at e
      have vi := hi i; by_contra ne; have lt : v i<0 := lt_of_le_of_ne vi (sub_ne_zero.mpr ne)
      linarith only [e, b0, mul_neg_of_pos_of_neg (pow_pos ap k) lt]
    · rintro rfl; exact att
  · intro i; exact sub_eq_zero

end MathlibExt.GameTheory.LossyExchangeRing
