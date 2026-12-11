/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineExperts
import Mathlib.Tactic

/-!
# Binary losses forcing an exact comparator loss against a deterministic expert policy

An extra binary loss is assigned to a fixed expert only when its remaining opportunities would
otherwise be too few. A policy always sees the actual previous loss vectors, including these extra
losses. Thus the final comparator attains the requested floor, even for policies that never select
some of the experts.
-/

@[expose] public section

namespace Cslib.MachineLearning.OnlineExperts

open Finset MathlibExt.GameTheory.Regret

variable {X : Type*} [Fintype X] [DecidableEq X]

private abbrev Rule (X : Type*) := (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X
private def unitBit (b : Bool) : Set.Icc (0 : ℝ) 1 := if b then 1 else 0
private def val (b : Bool) : ℕ := if b then 1 else 0

private def bits (D : Rule X) (T : ℕ) (t : ℕ) : X → Bool :=
  let hist := fun (s : Fin t) x => bits D T s.val x
  let chosen := D t (fun s x => unitBit (hist s x))
  fun x => decide (x = chosen ∨ (∑ s : Fin t, val (hist s x)) + (T - t) ≤ T / Fintype.card X)
termination_by t
decreasing_by exact s.isLt

private def count (D : Rule X) (T t : ℕ) (x : X) : ℕ := ∑ s ∈ range t, val (bits D T s x)
private def decisionAt (D : Rule X) (T t : ℕ) := D t (fun s x => unitBit (bits D T s.val x))

private theorem tick (D : Rule X) (T t : ℕ) (x : X) :
    bits D T t x = decide
      (x = decisionAt D T t ∨ count D T t x + (T - t) ≤ T / Fintype.card X) := by
  rw [bits, count, ← Fin.sum_univ_eq_sum_range (fun u => val (bits D T u x)) t]; rfl

private theorem count_succ (D : Rule X) (T t : ℕ) (x : X) :
    count D T (t + 1) x = count D T t x + val (bits D T t x) := sum_range_succ ..

private theorem reachable (D : Rule X) (T t : ℕ) (ht : t ≤ T) (x : X) :
    T / Fintype.card X ≤ count D T t x + (T - t) := by
  induction t with
  | zero => simpa [count] using Nat.div_le_self T (Fintype.card X)
  | succ t ih =>
    specialize ih (by omega)
    rw [count_succ]
    by_cases tight : count D T t x + (T - t) ≤ T / Fintype.card X
    · rw [tick]; simp only [tight, or_true, decide_true, val, ↓reduceIte]; omega
    · omega

private theorem remains_tight (D : Rule X) (T t : ℕ) (ht : t ≤ T) (x : X)
    (hit : count D T t x + (T - t) = T / Fintype.card X) : count D T T x = T / Fintype.card X := by
  have stay (u : ℕ) (hu : t ≤ u) (bound : u ≤ T) :
      count D T u x + (T - u) = T / Fintype.card X := by
    induction u, hu using Nat.le_induction with
    | base => exact hit
    | succ u hu ih =>
      have prev := ih (by omega)
      rw [count_succ, tick]
      simp only [prev, le_refl, or_true, decide_true, val, ↓reduceIte]; omega
  simpa using stay T ht le_rfl

variable [Nonempty X]

private theorem some_exact (D : Rule X) (T : ℕ) : ∃ x, count D T T x = T / Fintype.card X := by
  classical
  by_contra! miss
  have never (t) (ht : t < T) (x : X) : ¬count D T t x + (T - t) ≤ T / Fintype.card X := by
    intro h; exact miss x (remains_tight D T t ht.le x (h.antisymm (reachable D T t ht.le x)))
  have one (t) (ht : t ∈ range T) : ∑ x, val (bits D T t x) = 1 := by
    have each (x : X) : val (bits D T t x) = (if x = decisionAt D T t then 1 else 0) := by
      rw [tick]; simp [val, never t (mem_range.mp ht) x]
    simp_rw [each]; simp
  have tot : ∑ x, count D T T x = T := by
    unfold count; rw [sum_comm]; calc _ = ∑ _t ∈ range T, 1 := sum_congr rfl one
                                      _ = T := by simp
  have each (x : X) : T / Fintype.card X + 1 ≤ count D T T x := by
    have low := reachable D T T le_rfl x; simp only [Nat.sub_self, add_zero] at low
    exact Nat.succ_le_of_lt (lt_of_le_of_ne low (Ne.symm (miss x)))
  have sum := sum_le_sum (s := univ) fun x _ => each x
  rw [tot, sum_const, card_univ, nsmul_eq_mul] at sum
  exact (Nat.lt_mul_div_succ T Fintype.card_pos).not_ge sum

omit [DecidableEq X] in
/-- **Every deterministic expert policy can lose every round at a prescribed best-expert cost.**
Choose a finite, nonempty set of $N$ actions and a horizon $T\ge0$. A deterministic player
chooses the next action as a function only of the previous full loss vectors. There is a
sequence of binary loss vectors such that the chosen action has loss one in every one of the
first $T$ rounds; the least cumulative loss of any fixed action is exactly $\lfloor T/N\rfloor$.
Thus the player's regret against the best fixed action is exactly $T-\lfloor T/N\rfloor$ on
this sequence. The construction also includes $N=1$ and $T=0$.

Source: A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.3, p. 10 of the author-hosted chapter.
The statement gives player loss $T$ and best fixed-action loss $\lfloor T/N\rfloor$. The
causal construction attaining equality, including ties and zero horizon, is proved here. -/
theorem exists_binary_loss_exact_floor (D : (t : ℕ) → (Fin t → X → Set.Icc (0 : ℝ) 1) → X)
    (T : ℕ) : ∃ l : ℕ → X → Set.Icc (0 : ℝ) 1,
      (∀ t x, l t x = 0 ∨ l t x = 1) ∧
      (∀ t < T, l t (D t fun s x => l s.val x) = 1) ∧ bestLoss l T = (T / Fintype.card X : ℕ) ∧
      externalRegret (fun (t : Fin T) x => (decision (ofDeterministic D) l t.val).weights x)
        (fun t x => (l t.val x : ℝ)) = (T : ℝ) - ((T / Fintype.card X : ℕ) : ℝ) := by
  classical
  let l := fun t x => unitBit (bits D T t x)
  have all (t : ℕ) : l t (D t fun s x => l s.val x) = 1 := by
    change unitBit (bits D T t (decisionAt D T t)) = 1; rw [tick]; simp [unitBit]
  have cum (x : X) : cumulativeLoss (fun (s : Fin T) i => (l s.val i : ℝ)) x = count D T T x := by
    rw [cumulativeLoss, Fin.sum_univ_eq_sum_range (fun t => (l t x : ℝ)) T, count, Nat.cast_sum]
    apply sum_congr rfl; intro t _; dsimp [l]; cases bits D T t x <;> norm_num [unitBit,val]
  have best : bestLoss l T = (T / Fintype.card X : ℕ) := by
    apply le_antisymm
    · obtain ⟨x,hx⟩ := some_exact D T
      apply (inf'_le (cumulativeLoss (fun (s : Fin T) i => (l s.val i : ℝ))) (mem_univ x)).trans
      rw [cum, hx]
    · apply le_inf'; intro x _; rw [cum]; exact_mod_cast (by simpa using reachable D T T le_rfl x)
  refine ⟨l, fun t x => ?_, fun t _ => all t, best, ?_⟩
  · dsimp [l]; cases bits D T t x <;> simp [unitBit]
  · rw [externalRegret_decisions, best]
    have picked (t : Fin T) : (∑ x, (decision (ofDeterministic D) l t.val).weights x *
        (l t.val x : ℝ)) = 1 := by
      simp [decision, ofDeterministic, Convexity.StdSimplex.single,
        Finsupp.single_apply, ite_mul, all]
    rw [sum_congr rfl (fun t _ => picked t)]; simp

private theorem cyclic_upper {n : ℕ} [NeZero n] (l : ℕ → Fin n → Set.Icc (0 : ℝ) 1) (T : ℕ)
    (i : Fin n) : (∑ t : Fin T, (l t ⟨t.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ : ℝ)) ≤
      (∑ t : Fin T, (l t i : ℝ)) + ((T : ℝ) - (T / n : ℕ)) := by
  classical
  let time (k : Fin (T / n)) : Fin T := ⟨k.val * n + i.val, by
    calc k.val * n + i.val < k.val * n + n := Nat.add_lt_add_left i.isLt _
         _ = (k.val + 1) * n := (Nat.succ_mul ..).symm
         _ ≤ T := (Nat.mul_le_mul_right n k.isLt).trans (Nat.div_mul_le_self ..)⟩
  have inject : Function.Injective time := by
    intro k m h; apply Fin.ext
    have eq : k.val * n + i.val = m.val * n + i.val := congrArg Fin.val h
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos n) (Nat.add_right_cancel eq)
  let S := univ.image time
  have hit (t : Fin T) (h : t ∈ S) : (⟨t.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = i := by
    obtain ⟨k, _, rfl⟩ := mem_image.mp h; apply Fin.ext
    simp [time, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
  have one (t : Fin T) : (l t ⟨t.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ : ℝ) ≤
      (l t i : ℝ) + if t ∈ S then 0 else 1 := by
    by_cases h : t ∈ S
    · simp [h, hit t h]
    · rw [ite_eq_right h]
      linarith [(l t i).property.1, (l t ⟨t.val % n, Nat.mod_lt _ (NeZero.pos n)⟩).property.2]
  have sum := sum_le_sum (s := univ) fun t _ => one t
  rw [sum_add_distrib] at sum
  have c : S.card = T / n := by simp [S, card_image_of_injective _ inject]
  have indicator : (∑ t : Fin T, if t ∈ S then (0 : ℝ) else 1) = (T : ℝ) - (T / n : ℕ) := by
    have flip (t : Fin T) : (if t ∈ S then (0 : ℝ) else 1) = if t ∉ S then 1 else 0 := by
      by_cases h : t ∈ S <;> simp [h]
    simp_rw [flip]; rw [sum_boole]
    have e : univ.filter (fun t : Fin T => t ∉ S) = univ \ S := by ext; simp
    rw [e, card_sdiff_of_subset (subset_univ _), Nat.cast_sub (card_le_card (subset_univ _)), c]
    simp
  simpa only [indicator] using sum

/-- **Cycling through the actions attains the deterministic worst-case regret bound.**
For $n>0$ labelled actions, at zero-based time $t$ choose action $t\bmod n$, regardless of
previous observations. For any horizon $T$ and any full loss vectors with entries in $[0,1]$,
the total loss of this policy minus the least total loss of one fixed action is at most
$T-\lfloor T/n\rfloor$. The binary adversary bound attains this value, so the bound cannot
be improved for all deterministic policies and sequences.

Source: Blum and Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf),
*Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.3, p. 10 of the author-hosted chapter,
states the adversarial lower bound for deterministic expert choice. The matching upper
bound for the cyclic policy on arbitrary unit-interval losses is proved here. -/
theorem cyclic_regret_le {n : ℕ} [NeZero n] (l : ℕ → Fin n → Set.Icc (0 : ℝ) 1) (T : ℕ) :
    let cycle := ofDeterministic (X := Fin n) (fun t _ => ⟨t % n, Nat.mod_lt _ (NeZero.pos n)⟩)
    externalRegret (fun (t : Fin T) x => (decision cycle l t.val).weights x)
      (fun t x => (l t.val x : ℝ)) ≤ (T : ℝ) - ((T / n : ℕ) : ℝ) := by
  dsimp only; rw [externalRegret_decisions]; obtain ⟨i, hi⟩ := leaders_nonempty l T
  change cumulativeLoss (fun (t : Fin T) x => (l t.val x : ℝ)) i = bestLoss l T at hi
  rw [← hi]; simp only [decision, ofDeterministic, Convexity.StdSimplex.single,
    Finsupp.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  unfold cumulativeLoss; linarith [cyclic_upper l T i]

end Cslib.MachineLearning.OnlineExperts
