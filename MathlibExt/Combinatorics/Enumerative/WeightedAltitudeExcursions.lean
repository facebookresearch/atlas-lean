/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ULDMotzkinNumberOfRankR
public import Mathlib.Basic.NNReal.Defs

/-!
# Weighted altitude excursions

An excursion above an integer floor `m ≥ 0` is encoded by its steps, as in the standard encoding
of lattice paths: a sequence of one-colour Motzkin steps of rank one (a rise, a level step or a
fall) that satisfies the Motzkin path condition `MetaMathlibExt.ULDMotzkin.IsMotzkinPath`. Its
altitudes are `m` plus the heights of the step sequence.

This file defines the altitudes of a step sequence above a floor, the condition that they stay
below an integer ceiling, and the weight of an excursion: the product of nonnegative step weights
indexed by the departure altitude of each step. It shows that the altitude sequences of step
sequences are exactly the integer sequences that start at the floor and change by `-1`, `0` or `1`
at each step, that the step sequence is determined by its altitudes, and that the Motzkin path
condition says exactly that the altitudes end at the floor and never go below it.

## Main definitions

* `MetaMathlibExt.MotzkinExcursion.altitude`: the altitudes `y₀, …, yₙ` above a floor.
* `MetaMathlibExt.MotzkinExcursion.IsBelowCeiling`: every altitude is below the ceiling.
* `MetaMathlibExt.MotzkinExcursion.stepWeight`: the weight of a step from a given altitude.
* `MetaMathlibExt.MotzkinExcursion.weight`: the weight of an excursion.

## Reference

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University
  Press, 2009, §V.4.1, printed pp. 319–320, and Proposition V.3(iii), printed p. 322,
  <https://ac.cs.princeton.edu/home/AC.pdf>.
-/

@[expose] public section

namespace MetaMathlibExt

namespace MotzkinExcursion

open ULDMotzkin
open scoped NNReal

/-- One-colour Motzkin steps of rank one: one rise `U₀`, one level step and one fall `D₀`. -/
local notation "Step" => ULDMotzkinStep 1 (fun _ => 1) 1 (fun _ => 1)

/-- **Altitudes of a step sequence above a floor.** Let $m \ge 0$ be an integer floor and let
$p = (p_0, \dots, p_{n-1})$ be a sequence of $n$ one-colour Motzkin steps of rank one: rises,
level steps and falls, which change the height by $+1$, $0$ and $-1$
(`MetaMathlibExt.ULDMotzkin.stepHeight` with rank $1$ and one colour of each step). For
$0 \le t \le n$, the altitude $y_t$ of $p$ above the floor $m$ is the integer $m$ plus the height
of $p$ after $t$ steps, $y_t = m + \sum_{i < t} h(p_i)$, where $h(p_i)$ is the height change of
the step $p_i$.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, first edition, Cambridge
University Press, 2009, §V.4.1, Definition V.4 (the altitudes of the points of a path) and the
standard encoding of a path by its steps, printed p. 319,
<https://ac.cs.princeton.edu/home/AC.pdf>. -/
def altitude (m : ℕ) {n : ℕ} (p : Fin n → Step) (t : Fin (n + 1)) : ℤ :=
  m + pathHeight 1 (fun _ => 1) 1 (fun _ => 1) n p t

/-- **Staying below a ceiling.** Let $m \ge 0$ be an integer floor and let $h$ be a natural number,
the ceiling. A sequence $p$ of $n$ one-colour Motzkin steps of rank one stays below the ceiling $h$
when each of its altitudes above the floor $m$ is strictly below $h$: $y_t < h$ for every
$0 \le t \le n$. An integer ceiling $h > m \ge 0$ is a natural number. Since $y_0 = m$
(`altitude_zero`), no step sequence stays below a ceiling $h \le m$.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, first edition, Cambridge
University Press, 2009, §V.4.1, the classes of paths with a floor and a ceiling, printed p. 320,
<https://ac.cs.princeton.edu/home/AC.pdf>. -/
def IsBelowCeiling (m h : ℕ) {n : ℕ} (p : Fin n → Step) : Prop :=
  ∀ t : Fin (n + 1), altitude m p t < h

/-- Decidability of staying below a ceiling: the condition quantifies over the finitely many
altitudes and compares integers. -/
instance isBelowCeilingDecPred (m h n : ℕ) : DecidablePred (IsBelowCeiling m h (n := n)) :=
  fun p => by unfold IsBelowCeiling; infer_instance

/-- **Weight of a step from an altitude.** For nonnegative real weights $a_j$, $b_j$, $c_j$
indexed by the altitudes $j \ge 0$, a rise from altitude $j$ has weight $a_j$, a fall from
altitude $j$ has weight $b_j$, and a level step at altitude $j$ has weight $c_j$.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, first edition, Cambridge
University Press, 2009, §V.4.1, the standard encoding with steps subscripted by their initial
altitude (printed p. 319), and the weights assigned to these steps just before (49), with
footnote 8 (printed p. 320), <https://ac.cs.princeton.edu/home/AC.pdf>. -/
def stepWeight (a b c : ℕ → ℝ≥0) (j : ℕ) : Step → ℝ≥0
  | Sum.inl _ => a j
  | Sum.inr (Sum.inl _) => c j
  | Sum.inr (Sum.inr _) => b j

/-- **Weight of an excursion.** Let $m \ge 0$ be an integer floor and let $a_j$, $b_j$, $c_j$ be
nonnegative real weights indexed by the altitudes $j \ge 0$. Let $p = (p_0, \dots, p_{n-1})$ be an
excursion of length $n$: a sequence of $n$ one-colour Motzkin steps of rank one that satisfies the
Motzkin path condition (`MetaMathlibExt.ULDMotzkin.IsMotzkinPath` with rank $1$ and one colour of
each step, as `MetaMathlibExt.ULDMotzkin.ULDMotzkinPath` collects them). Its weight at floor $m$ is
the product, over $0 \le t < n$, of the weight of the step $p_t$ from its departure altitude
$y_t$ above the floor $m$: $a_{y_t}$ for a rise, $b_{y_t}$ for a fall and $c_{y_t}$ for a level
step. Each $y_t$ is an integer at least $m \ge 0$ (`natCast_toNat_altitude`), read as a
natural number. The excursion of length $0$ has weight $1$.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, first edition, Cambridge
University Press, 2009, §V.4.1, Definition V.4 and the standard encoding (printed p. 319), the
multiplicatively weighted paths just before (49), with footnote 8 (printed p. 320), and the
floored excursions of Proposition V.3(iii), (57) (printed p. 322),
<https://ac.cs.princeton.edu/home/AC.pdf>. -/
def weight (m : ℕ) (a b c : ℕ → ℝ≥0) {n : ℕ}
    (p : ULDMotzkinPath 1 (fun _ => 1) 1 (fun _ => 1) le_rfl n) : ℝ≥0 :=
  ∏ t : Fin n, stepWeight a b c (altitude m p.1 t.castSucc).toNat (p.1 t)

/-- **The first altitude is the floor.** Every sequence of one-colour Motzkin steps of rank one
starts at the floor: $y_0 = m$ (derived here from the definitions). -/
theorem altitude_zero (m : ℕ) {n : ℕ} (p : Fin n → Step) : altitude m p 0 = m := by
  simp [altitude, pathHeight]

/-- **Each step changes the altitude by its height change.** For a sequence $p$ of $n$
one-colour Motzkin steps of rank one and $0 \le t < n$, $y_{t+1} = y_t + h(p_t)$, where
$h(p_t)$ is $1$ for a rise, $0$ for a level step and $-1$ for a fall (derived here from the
definitions). -/
theorem altitude_succ (m : ℕ) {n : ℕ} (p : Fin n → Step) (t : Fin n) :
    altitude m p t.succ =
      altitude m p t.castSucc + stepHeight 1 (fun _ => 1) 1 (fun _ => 1) (p t) := by
  simp [altitude, pathHeight, Finset.sum_range_succ, add_assoc]

/-- A one-colour Motzkin step of rank one is determined by its height change. -/
private theorem stepHeight_injective :
    Function.Injective (stepHeight 1 (fun _ => 1) 1 (fun _ => 1)) := by
  decide

/-- **Altitude sequences.** The altitude sequences $(y_0, \dots, y_n)$ above the floor $m$ of the
sequences of $n$ one-colour Motzkin steps of rank one are exactly the integer sequences with
$y_0 = m$ that change by $-1$, $0$ or $1$ at each step: $y_{t+1} - y_t \in \{-1, 0, 1\}$ for
$0 \le t < n$ (derived here from the definitions). -/
theorem range_altitude (m n : ℕ) :
    Set.range (altitude m (n := n)) =
      {y : Fin (n + 1) → ℤ |
        y 0 = m ∧ ∀ t : Fin n, y t.succ - y t.castSucc ∈ ({-1, 0, 1} : Set ℤ)} := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨altitude_zero m p, fun t => ?_⟩
    rw [altitude_succ, add_sub_cancel_left]
    rcases p t with ⟨j, i⟩ | i | ⟨j, i⟩ <;> simp [stepHeight]
  · rintro ⟨h0, hstep⟩
    have hex : ∀ t : Fin n, ∃ s : Step,
        stepHeight 1 (fun _ => 1) 1 (fun _ => 1) s = y t.succ - y t.castSucc := by
      intro t
      have ht := hstep t
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with ht | ht | ht
      · exact ⟨Sum.inr (Sum.inr ⟨0, 0⟩), by simp [stepHeight, ht]⟩
      · exact ⟨Sum.inr (Sum.inl 0), by simp [stepHeight, ht]⟩
      · exact ⟨Sum.inl ⟨0, 0⟩, by simp [stepHeight, ht]⟩
    choose p hp using hex
    refine ⟨p, funext fun t => ?_⟩
    induction t using Fin.induction with
    | zero => rw [altitude_zero, h0]
    | succ t ih => rw [altitude_succ, ih, hp]; ring

/-- **A step sequence is determined by its altitudes.** Two sequences of $n$ one-colour Motzkin
steps of rank one with the same altitudes above the floor $m$ are equal (derived here from the
definitions). -/
theorem altitude_injective (m n : ℕ) : Function.Injective (altitude m (n := n)) := by
  intro p q hpq
  funext t
  have h := congrFun hpq t.succ
  rw [altitude_succ, altitude_succ, congrFun hpq t.castSucc, add_right_inj] at h
  exact stepHeight_injective h

/-- **The Motzkin path condition in altitudes.** A sequence $p$ of $n$ one-colour Motzkin steps
of rank one satisfies the Motzkin path condition exactly when its altitudes above the floor $m$
end at the floor, $y_n = m$, and never go below it, $y_t \ge m$ for $0 \le t \le n$ (derived here
from the definitions). Together with `altitude_zero`, `range_altitude` and `altitude_injective`,
this identifies the excursions of length $n$ with the integer sequences $y_0, \dots, y_n$ with
$y_0 = y_n = m$, $y_t \ge m$ and $y_{t+1} - y_t \in \{-1, 0, 1\}$. -/
theorem isMotzkinPath_iff (m : ℕ) {n : ℕ} (p : Fin n → Step) :
    IsMotzkinPath 1 (fun _ => 1) 1 (fun _ => 1) le_rfl n p ↔
      altitude m p (Fin.last n) = m ∧ ∀ t : Fin (n + 1), (m : ℤ) ≤ altitude m p t := by
  simp only [IsMotzkinPath, altitude, Fin.val_last, Finset.mem_range, add_eq_left,
    le_add_iff_nonneg_right]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h1, fun t => h0 t t.isLt⟩
  · rintro ⟨h1, h0⟩
    exact ⟨fun k hk => h0 ⟨k, hk⟩, h1⟩

/-- **Altitudes of an excursion are natural numbers.** Every altitude $y_t$ above the floor
$m \ge 0$ of an excursion is a nonnegative integer, so reading it as a natural number loses
nothing (derived here from `isMotzkinPath_iff`). -/
theorem natCast_toNat_altitude (m : ℕ) {n : ℕ}
    (p : ULDMotzkinPath 1 (fun _ => 1) 1 (fun _ => 1) le_rfl n) (t : Fin (n + 1)) :
    ((altitude m p.1 t).toNat : ℤ) = altitude m p.1 t :=
  Int.toNat_of_nonneg ((Int.natCast_nonneg m).trans (((isMotzkinPath_iff m p.1).1 p.2).2 t))

end MotzkinExcursion

end MetaMathlibExt
