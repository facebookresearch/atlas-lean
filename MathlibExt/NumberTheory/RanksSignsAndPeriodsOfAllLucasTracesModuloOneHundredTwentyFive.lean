/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Ranks, signs and periods of all Lucas traces modulo 125 -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def step (t : ZMod 125) (p : ZMod 125 × ZMod 125) : ZMod 125 × ZMod 125 :=
  (p.2, t * p.2 - p.1)

private def state (t : ZMod 125) (n : ℕ) : ZMod 125 × ZMod 125 :=
  (step t)^[n] (0, 1)

private def rankT (t : ZMod 125) : ℕ :=
  let x := t.val;
  if x % 5 = 0 then 250 / (Nat.gcd 125 x)
  else
    if x % 5 = 1 then 375 / (Nat.gcd 125 (x - 1))
    else if x % 5 = 4 then 375 / (Nat.gcd 125 (x + 1)) else 125

private def signT (t : ZMod 125) : ZMod 125 :=
  if t.val % 5 = 2 ∨ t.val % 5 = 4 then 1 else -1

private def periodT (t : ZMod 125) : ℕ :=
  if signT t = 1 then rankT t else 2 * rankT t

private def rp : Fin 11 → ℕ × ℕ :=
  ![(2, 4), (3, 3), (3, 6), (10, 20), (15, 15), (15, 30), (50, 100), (75, 75), (75, 150),
    (125, 125), (125, 250)]

private def nr : Fin 11 → ℕ :=
  ![1, 1, 1, 4, 4, 4, 20, 20, 20, 25, 25]

private abbrev F :=
  ZMod 125

private abbrev V :=
  F × F

private def sc (b : F) (x : V) : V :=
  (b * x.1, b * x.2)

private theorem stepScale (t b : F) (x : V) : step t (sc b x) = sc b (step t x) := by
  rcases x with ⟨u, v⟩; simp [step, sc]; ring

private theorem scaleIter (t b : F) (n : ℕ) (x : V) :
    (step t)^[n] (sc b x) = sc b ((step t)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, stepScale, Function.iterate_succ_apply']

private def check (t s : F) : ℕ → V → Bool
  | 0, x => decide (x = (0, s))
  | n + 1, x => decide (x.1 ≠ 0) && check t s n (step t x)

private theorem verified (t s : F) (n : ℕ) (x : V) (h : check t s n x = true) :
    (step t)^[n] x = (0, s) ∧ ∀ j : ℕ, j < n → ((step t)^[j] x).1 ≠ 0 := by
  induction n generalizing x with
  | zero => exact ⟨of_decide_eq_true h, by omega⟩
  | succ n ih =>
    obtain ⟨nz, e⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a, b⟩ := ih (step t x) e; refine ⟨a, ?_⟩; intro j hj;
    cases j with
    | zero => exact of_decide_eq_true nz
    | succ j => exact b j (by omega)

private theorem bounds (t : F) : 0 < rankT t ∧ rankT t ≤ 125 :=
  (by decide +kernel : ∀ t : F, 0 < rankT t ∧ rankT t ≤ 125) t

private theorem run (t : F) : check t (signT t) (rankT t - 1) (step t (0, 1)) = true := by
  revert t; decide +kernel

private theorem first (t : F) :
    state t (rankT t) = (0, signT t) ∧ ∀ j : ℕ, 0 < j → j < rankT t → (state t j).1 ≠ 0 := by
  have q := verified _ _ _ _ (run t); have pos := (bounds t).1; constructor
  · change (step t)^[rankT t] _ = _;
    conv_lhs => rw [show rankT t = (rankT t - 1) + 1 by omega]
    exact q.1
  · intro j hj h;
    cases j with
    | zero => omega
    | succ j => exact q.2 j (by omega)

private theorem adds (t : F) (a b : ℕ) : state t (a + b) = (step t)^[b] (state t a) := by
  rw [add_comm, state, Function.iterate_add_apply]; rfl

private theorem multiples (t : F) (j : ℕ) : state t (j * rankT t) = (0, (signT t) ^ j) := by
  induction j with
  | zero => simp [state]
  | succ j ih =>
    rw [Nat.succ_mul, adds, ih];
    have eq : (0, signT t ^ j) = sc (signT t ^ j) (0, 1) := by simp [sc]
    rw [eq, scaleIter]; change sc _ (state t (rankT t)) = _; rw [(first t).1];
    simp [sc, pow_succ]

private theorem remState (t : F) (n : ℕ) :
    state t n = sc (signT t ^ (n / rankT t)) (state t (n % rankT t)) := by
  conv_lhs => rw [← Nat.div_add_mod n (rankT t)]
  rw [Nat.mul_comm, adds, multiples];
  have eq : (0, signT t ^ (n / rankT t)) = sc (signT t ^ (n / rankT t)) (0, 1) := by simp [sc]
  rw [eq, scaleIter]; rfl

private theorem unitSq (t : F) : signT t * signT t = 1 :=
  (by decide +kernel : ∀ t : F, signT t * signT t = 1) t

private theorem zeros (t : F) (n : ℕ) : (state t n).1 = 0 ↔ rankT t ∣ n := by
  constructor
  · intro h; rw [remState] at h;
    change signT t ^ (n / rankT t) * (state t (n % rankT t)).1 = 0 at h;
    have u : IsUnit (signT t) := ⟨⟨signT t, signT t, unitSq t, unitSq t⟩, rfl⟩;
    have e := (u.pow _).mul_right_inj.mp (h.trans (mul_zero _).symm);
    apply Nat.dvd_of_mod_eq_zero; by_contra! z;
    exact (first t).2 _ (by omega) (Nat.mod_lt _ (bounds t).1) e
  · rintro ⟨j, rfl⟩; rw [Nat.mul_comm, multiples]

private theorem returns (t : F) (n : ℕ) : state t n = (0, 1) ↔ periodT t ∣ n := by
  by_cases h : signT t = 1
  · simp only [periodT, h, ↓reduceIte]; constructor
    · intro e; exact (zeros _ _).mp (congrArg Prod.fst e)
    · rintro ⟨j, rfl⟩; rw [Nat.mul_comm, multiples, h, one_pow]
  · have neg : signT t = -1 := by unfold signT at h ⊢; split_ifs at h ⊢ <;> simp_all
    simp only [periodT, h, ↓reduceIte]; constructor
    · intro e; obtain ⟨j, eq⟩ := (zeros t n).mp (congrArg Prod.fst e);
      rw [eq, Nat.mul_comm, multiples, neg] at e;
      have z : (-1 : F) ^ j = 1 := congrArg Prod.snd e;
      have even : Even j := by
        by_contra nn
        have hh := Odd.neg_one_pow (Nat.not_even_iff_odd.mp nn) (α := F); rw [hh] at z;
        exact (by decide : (-1 : F) ≠ 1) z
      obtain ⟨a, ha⟩ := even; refine ⟨a, ?_⟩; rw [eq, ha]; ring
    · rintro ⟨j, rfl⟩;
      rw [show 2 * rankT t * j = (2 * j) * rankT t by ring, multiples, neg, pow_mul]; norm_num

/-- **Ranks, signs and periods of all Lucas traces modulo 125**

For $t$ modulo 125 let $U_0=0$, $U_1=1$, and $U_{n+2}=tU_{n+1}-U_n$. The zero indices are
the multiples of $r$, and $U_{jr+1}=s^j$. For $t=0,1,-1$ modulo five, respectively, the ranks
are $250/\gcd(125,t)$, $375/\gcd(125,t-1)$, $375/\gcd(125,t+1)$, with signs $-1,-1,1$.
For $t=2,-2$ modulo five the rank is 125, with signs $1,-1$, respectively. The period of
$(U_n,U_{n+1})$ is $r$ for $s=1$ and $2r$ for $s=-1$.
The rank and period are $(2,4),(3,3),(3,6)$ once each; $(10,20),(15,15),(15,30)$ four times
each; $(50,100),(75,75),(75,150)$ twenty times each; and $(125,125),(125,250)$ 25 times each.

Source: Andrew Granville, *On the research contributions of Hugh C. Williams*, in *High Primes
and Misdemeanours: Lectures in Honour of the 60th Birthday of Hugh Cowie Williams*, Fields Inst.
Commun. 41, AMS, 2004, pp. 197–216, DOI 10.1090/fic/041/16 (not read; unverified), read in the
[author manuscript](https://dms.umontreal.ca/~andrew/PDF/HCWilliams.pdf#page=3), pp. 3–4,
“Lucas’ functions”. The ranks and periods for all choices of the
first coefficient modulo 125 with second coefficient $-1$ are derived here. -/
public theorem ranks_signs_and_periods_of_all_lucas_traces_modulo_one_hundred_twenty_five :
    let step (t : ZMod 125) (p : ZMod 125 × ZMod 125) : ZMod 125 × ZMod 125 :=
      (p.2, t * p.2 - p.1)
    let state (t : ZMod 125) (n : ℕ) : ZMod 125 × ZMod 125 := (step t)^[n] (0, 1)
    let rankT (t : ZMod 125) : ℕ :=
      let x := t.val;
      if x % 5 = 0 then 250 / (Nat.gcd 125 x)
      else
        if x % 5 = 1 then 375 / (Nat.gcd 125 (x - 1))
        else if x % 5 = 4 then 375 / (Nat.gcd 125 (x + 1)) else 125
    let signT (t : ZMod 125) : ZMod 125 := if t.val % 5 = 2 ∨ t.val % 5 = 4 then 1 else -1
    let periodT (t : ZMod 125) : ℕ := if signT t = 1 then rankT t else 2 * rankT t
    let rp : Fin 11 → ℕ × ℕ :=
      ![(2, 4), (3, 3), (3, 6), (10, 20), (15, 15), (15, 30), (50, 100), (75, 75), (75, 150),
        (125, 125), (125, 250)]
    let nr : Fin 11 → ℕ := ![1, 1, 1, 4, 4, 4, 20, 20, 20, 25, 25]
    (∀ t : ZMod 125,
        0 < rankT t ∧
          (∀ n : ℕ, (state t n).1 = 0 ↔ rankT t ∣ n) ∧
            (∀ j : ℕ, state t (j * rankT t) = (0, signT t ^ j)) ∧
              (∀ n : ℕ, state t n = (0, 1) ↔ periodT t ∣ n)) ∧
      (∀ t : ZMod 125, ∃! i : Fin 11, (rankT t, periodT t) = rp i) ∧
        ∀ i : Fin 11,
          ((univ : Finset (ZMod 125)).filter (fun t ↦ (rankT t, periodT t) = rp i)).card =
            nr i := by
  intro step state rankT signT periodT rp nr
  refine ⟨fun t ↦ ⟨(bounds t).1, zeros t, multiples t, returns t⟩, ?_, ?_⟩
  · unfold ExistsUnique; decide +kernel
  · decide +kernel

end MetaMathlibExt
