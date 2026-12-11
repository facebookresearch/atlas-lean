/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Term
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Arithmetic terms

Closed terms (`Tm k`, used through `Tm.app`) for Boolean connectives on numbers (`0` is false,
everything else true), equality and order tests, multiplication, division and remainder,
powers, the binary ceiling logarithm and finite tables, each with its value (`eval_*`) and a
sufficient condition for its evaluation to stay below a bound (`bounded_*`).

## Main definitions

* `Tm.notT`, `Tm.andT`, `Tm.orT`, `Tm.eqT`, `Tm.leT`: tests with values `0` and `1`.
* `Tm.mulT`, `Tm.divT`, `Tm.modT`, `Tm.powT`, `Tm.clogT`.
* `Tm.table f N`: the value `f r` for an argument `r < N`, by `N` nested branches.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

namespace Tm

variable {B : ℕ} {x : List Bool}

/-! ### Tests -/

/-- **Negation.** `1` if the variable is `0`, else `0`. -/
def notT : Tm 1 := ite (v 0) (const 0) (const 1)

@[simp] theorem eval_notT (env : Fin 1 → ℕ) :
    eval notT x env = if env 0 = 0 then 1 else 0 := by
  simp only [notT, eval_ite, eval_v_append, eval_const]
  rfl

theorem bounded_notT {env : Fin 1 → ℕ} (h1 : 1 < B) (h0 : env 0 < B) :
    Bounded B x notT env := by
  by_cases h : env 0 = 0 <;> simp [notT, h, h1, h0, show 0 < B by omega]

/-- **Conjunction.** `1` if both variables are nonzero, else `0`. -/
def andT : Tm 2 := ite (v 0) (ite (v 1) (const 1) (const 0)) (const 0)

@[simp] theorem eval_andT (env : Fin 2 → ℕ) :
    eval andT x env = if env 0 ≠ 0 ∧ env 1 ≠ 0 then 1 else 0 := by
  simp only [andT, eval_ite, eval_v_append, eval_const, Fin.zero_eta, Fin.mk_one]
  by_cases h0 : env 0 = 0 <;> by_cases h1 : env 1 = 0 <;> simp [h0, h1]

theorem bounded_andT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B) :
    Bounded B x andT env := by
  by_cases h : env 0 = 0 <;> by_cases h' : env 1 = 0 <;>
    simp [andT, h, h', h1, ha, hb, show 0 < B by omega]

/-- **Disjunction.** `0` if both variables are `0`, else `1`. -/
def orT : Tm 2 := ite (v 0) (const 1) (ite (v 1) (const 1) (const 0))

@[simp] theorem eval_orT (env : Fin 2 → ℕ) :
    eval orT x env = if env 0 = 0 ∧ env 1 = 0 then 0 else 1 := by
  simp only [orT, eval_ite, eval_v_append, eval_const, Fin.zero_eta, Fin.mk_one]
  by_cases h0 : env 0 = 0 <;> by_cases h1 : env 1 = 0 <;> simp [h0, h1]

theorem bounded_orT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B) :
    Bounded B x orT env := by
  by_cases h : env 0 = 0 <;> by_cases h' : env 1 = 0 <;>
    simp [orT, h, h', h1, ha, hb, show 0 < B by omega]

/-- **Equality test.** `1` if the two variables are equal, else `0`. -/
def eqT : Tm 2 := ite (ltb (v 0) (v 1)) (const 0) (ite (ltb (v 1) (v 0)) (const 0) (const 1))

@[simp] theorem eval_eqT (env : Fin 2 → ℕ) :
    eval eqT x env = if env 0 = env 1 then 1 else 0 := by
  simp only [eqT, eval_ite, eval_ltb, eval_v_append, eval_const, Fin.zero_eta, Fin.mk_one]
  by_cases h : env 0 < env 1
  · simp [h, Nat.ne_of_lt h]
  · by_cases h' : env 1 < env 0
    · simp [h, h', Nat.ne_of_gt h']
    · simp [show env 0 = env 1 by omega]

theorem bounded_eqT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B) :
    Bounded B x eqT env := by
  have h0 : 0 < B := by omega
  by_cases h : env 0 < env 1 <;> by_cases h' : env 1 < env 0 <;>
    simp [eqT, h, h', ha, hb, h1, h0]

/-- **Order test.** `1` if the first variable is at most the second, else `0`. -/
def leT : Tm 2 := ite (ltb (v 1) (v 0)) (const 0) (const 1)

@[simp] theorem eval_leT (env : Fin 2 → ℕ) :
    eval leT x env = if env 0 ≤ env 1 then 1 else 0 := by
  simp only [leT, eval_ite, eval_ltb, eval_v_append, eval_const, Fin.zero_eta, Fin.mk_one]
  by_cases h : env 1 < env 0
  · simp [h, Nat.not_le_of_lt h]
  · simp [h, Nat.le_of_not_lt h]

theorem bounded_leT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B) :
    Bounded B x leT env := by
  have h0 : 0 < B := by omega
  by_cases h : env 1 < env 0 <;> simp [leT, h, ha, hb, h1, h0]

/-! ### Multiplication -/

/-- The update of `mulT`: the accumulator plus the first variable. -/
def mulStep : Fin 1 → Tm (2 + 1) := fun _ => add (v 2) (v 0)

/-- **Multiplication.** `a b`: `b` rounds adding `a` to an accumulator started at `0`. -/
def mulT : Tm 2 := iter 1 (v 1) (fun _ => const 0) mulStep (v 2)

theorem orbit_mulT (env : Fin 2 → ℕ) (s : ℕ) :
    orbit (fun _ => const 0) mulStep x env s = fun _ => s * env 0 := by
  induction s with
  | zero => funext j; simp [orbit_zero]
  | succ s ih =>
    rw [orbit_succ, ih]
    funext j
    simp only [mulStep, eval_add, eval_v_append, append_mk]
    simp
    ring

@[simp] theorem eval_mulT (env : Fin 2 → ℕ) : eval mulT x env = env 0 * env 1 := by
  simp only [mulT, eval_iter, eval_v_append, orbit_mulT, append_mk]
  simp [Fin.mk_one, mul_comm]

theorem bounded_mulT {env : Fin 2 → ℕ} (ha : env 0 < B) (hb : env 1 < B)
    (hab : env 0 * env 1 < B) : Bounded B x mulT env := by
  have hB : 0 < B := Nat.zero_lt_of_lt ha
  simp only [mulT, bounded_iter, bounded_v_append, bounded_const, eval_v_append, orbit_mulT]
  refine ⟨by simpa using hb, fun _ => hB, fun s hs j => ?_, ?_⟩
  · have h1 : (s + 1) * env 0 ≤ env 1 * env 0 := Nat.mul_le_mul_right _ (by simp at hs; omega)
    have h2 : s * env 0 ≤ env 1 * env 0 := Nat.mul_le_mul_right _ (by simp at hs; omega)
    rw [mul_comm] at hab
    rw [add_mul, one_mul] at h1
    simp only [mulStep, bounded_add, bounded_v_append, eval_v_append, append_mk]
    simp
    omega
  · simp [Fin.mk_one]; rw [mul_comm]; exact hab

/-! ### Division and remainder -/

/-- The step of the division loop: the remainder of the next number reaches the divisor. -/
def dmWrap : Tm (2 + 2) := app eqT ![add (v 3) (const 1), v 1]

/-- The update of the division loop on the quotient `v 2` and the remainder `v 3` of a
counter: count up, carrying into the quotient when the remainder reaches the divisor `v 1`. -/
def dmStep : Fin 2 → Tm (2 + 2) :=
  ![ite dmWrap (add (v 2) (const 1)) (v 2), ite dmWrap (const 0) (add (v 3) (const 1))]

/-- **Division.** `⌊a / b⌋` (`0` for `b = 0`): the quotient by `b` of a counter run up to `a`. -/
def divT : Tm 2 := iter 2 (v 0) (fun _ => const 0) dmStep (v 2)

/-- **Remainder.** `a % b` (`a` for `b = 0`): the remainder by `b` of a counter run up to
`a`. -/
def modT : Tm 2 := iter 2 (v 0) (fun _ => const 0) dmStep (v 3)

/-- Quotient and remainder of a successor. -/
theorem succ_div_mod (b s : ℕ) :
    ((s + 1) / b, (s + 1) % b) =
      if s % b + 1 = b then (s / b + 1, 0) else (s / b, s % b + 1) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have hs := Nat.mod_add_div s b
  have hlt := Nat.mod_lt s hb
  split
  · rename_i h
    have := (Nat.div_mod_unique (a := s + 1) (d := s / b + 1) (c := 0) hb).2
      ⟨by rw [Nat.mul_succ]; omega, hb⟩
    rw [this.1, this.2]
  · rename_i h
    have := (Nat.div_mod_unique (a := s + 1) (d := s / b) (c := s % b + 1) hb).2
      ⟨by omega, by omega⟩
    rw [this.1, this.2]

theorem orbit_dm (env : Fin 2 → ℕ) (s : ℕ) :
    orbit (fun _ => const 0) dmStep x env s = ![s / env 1, s % env 1] := by
  induction s with
  | zero => funext j; fin_cases j <;> simp [orbit_zero]
  | succ s ih =>
    rw [orbit_succ, ih]
    have key := succ_div_mod (env 1) s
    funext j
    fin_cases j
    · simp [dmStep, dmWrap]
      split <;> simp_all
    · simp [dmStep, dmWrap]
      split <;> simp_all

@[simp] theorem eval_divT (env : Fin 2 → ℕ) : eval divT x env = env 0 / env 1 := by
  simp only [divT, eval_iter, eval_v_append, orbit_dm, append_mk]
  simp

@[simp] theorem eval_modT (env : Fin 2 → ℕ) : eval modT x env = env 0 % env 1 := by
  simp only [modT, eval_iter, eval_v_append, orbit_dm, append_mk]
  simp

theorem bounded_dm {body : Tm (2 + 2)} {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B)
    (hb : env 1 < B)
    (hbody : Bounded B x body (Fin.append env ![env 0 / env 1, env 0 % env 1])) :
    Bounded B x (iter 2 (v 0) (fun _ => const 0) dmStep body) env := by
  have h0 : 0 < B := by omega
  simp only [bounded_iter, bounded_v_append, bounded_const, eval_v_append, orbit_dm]
  refine ⟨by simpa using ha, fun _ => h0, fun s hs j => ?_, by simpa using hbody⟩
  have hs' : s < env 0 := by simpa using hs
  have hq : s / env 1 ≤ s := Nat.div_le_self _ _
  have hr : s % env 1 ≤ s := Nat.mod_le _ _
  fin_cases j
  · simp [dmStep, dmWrap]
    refine ⟨⟨h0, ⟨⟨by omega, h1, by omega⟩, by simpa using hb⟩, bounded_eqT h1 ?_ ?_⟩, ?_⟩
    · simp; omega
    · simpa using hb
    · split <;> (try simp) <;> omega
  · simp [dmStep, dmWrap]
    refine ⟨⟨h0, ⟨⟨by omega, h1, by omega⟩, by simpa using hb⟩, bounded_eqT h1 ?_ ?_⟩, ?_⟩
    · simp; omega
    · simpa using hb
    · split <;> (try simp) <;> omega

theorem bounded_divT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B) :
    Bounded B x divT env :=
  bounded_dm h1 ha hb (by simp; exact lt_of_le_of_lt (Nat.div_le_self _ _) ha)

theorem bounded_modT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B) :
    Bounded B x modT env :=
  bounded_dm h1 ha hb (by simp; exact lt_of_le_of_lt (Nat.mod_le _ _) ha)

/-! ### Powers -/

/-- The update of `powT`: the accumulator times the first variable. -/
def powStep : Fin 1 → Tm (2 + 1) := fun _ => app mulT ![v 2, v 0]

/-- **Powers.** `a ^ b`: `b` rounds multiplying an accumulator started at `1` by `a`. -/
def powT : Tm 2 := iter 1 (v 1) (fun _ => const 1) powStep (v 2)

theorem orbit_powT (env : Fin 2 → ℕ) (s : ℕ) :
    orbit (fun _ => const 1) powStep x env s = fun _ => env 0 ^ s := by
  induction s with
  | zero => funext j; simp [orbit_zero]
  | succ s ih =>
    rw [orbit_succ, ih]
    funext j
    simp [powStep, pow_succ]

@[simp] theorem eval_powT (env : Fin 2 → ℕ) : eval powT x env = env 0 ^ env 1 := by
  simp only [powT, eval_iter, eval_v_append, orbit_powT, append_mk]
  simp [Fin.mk_one]

theorem bounded_powT {env : Fin 2 → ℕ} (h1 : 1 < B) (ha : env 0 < B) (hb : env 1 < B)
    (hab : env 0 ^ env 1 < B) : Bounded B x powT env := by
  have h0 : 0 < B := by omega
  have hle : ∀ s ≤ env 1, env 0 ^ s < B := by
    intro s hs
    rcases Nat.eq_zero_or_pos (env 0) with h | h
    · rw [h]; rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simpa using h1
      · rw [zero_pow hs0.ne']; exact h0
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right h hs) hab
  simp only [powT, bounded_iter, bounded_v_append, bounded_const, eval_v_append, orbit_powT]
  refine ⟨by simpa using hb, fun _ => h1, fun s hs j => ?_, ?_⟩
  · have hs' : s < env 1 := by simpa using hs
    simp only [powStep, bounded_app]
    refine ⟨h0, fun j => ?_, bounded_mulT ?_ ?_ ?_⟩
    · fin_cases j <;> simp [hle s hs'.le, ha]
    · simpa using hle s hs'.le
    · simpa using ha
    · simpa [← pow_succ] using hle (s + 1) hs'
  · simpa using hab

/-! ### Binary ceiling logarithm -/

/-- The update of `clogT` on an exponent `v 1` and the power `v 2 = 2 ^ v 1`: double while the
power is below the argument `v 0`. -/
def clogStep : Fin 2 → Tm (1 + 2) :=
  ![ite (ltb (v 2) (v 0)) (add (v 1) (const 1)) (v 1),
    ite (ltb (v 2) (v 0)) (add (v 2) (v 2)) (v 2)]

/-- **Binary ceiling logarithm.** `⌈log₂ N⌉` (`Nat.clog 2 N`): the least `e` with `N ≤ 2 ^ e`,
found by doubling a power `N` times. -/
def clogT : Tm 1 := iter 2 (v 0) ![const 0, const 1] clogStep (v 1)

theorem clog_le_self (N : ℕ) : Nat.clog 2 N ≤ N :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem orbit_clogT (env : Fin 1 → ℕ) (s : ℕ) :
    orbit ![const 0, const 1] clogStep x env s =
      ![min s (Nat.clog 2 (env 0)), 2 ^ min s (Nat.clog 2 (env 0))] := by
  induction s with
  | zero => funext j; fin_cases j <;> simp [orbit_zero]
  | succ s ih =>
    rw [orbit_succ, ih]
    have key : 2 ^ min s (Nat.clog 2 (env 0)) < env 0 ↔
        min s (Nat.clog 2 (env 0)) < Nat.clog 2 (env 0) := by
      rw [← not_le, ← not_le, Nat.clog_le_iff_le_pow (by norm_num)]
    funext j
    fin_cases j
    · simp [clogStep]
      split_ifs with h'
      · have := mt key.2 (by omega); omega
      · have := key.1 (by omega); omega
    · simp [clogStep]
      split_ifs with h'
      · have := mt key.2 (by omega); congr 1; omega
      · have := key.1 (by omega)
        rw [show min (s + 1) (Nat.clog 2 (env 0)) = min s (Nat.clog 2 (env 0)) + 1 by omega,
          pow_succ]
        ring

@[simp] theorem eval_clogT (env : Fin 1 → ℕ) : eval clogT x env = Nat.clog 2 (env 0) := by
  simp only [clogT, eval_iter, eval_v_append, orbit_clogT]
  simp [clog_le_self]

theorem bounded_clogT {env : Fin 1 → ℕ} (h1 : 1 < B) (hN : 2 * env 0 < B) :
    Bounded B x clogT env := by
  have h0 : 0 < B := by omega
  have hc : Nat.clog 2 (env 0) ≤ env 0 := clog_le_self _
  have hpow : ∀ m ≤ Nat.clog 2 (env 0), 2 ^ m < B := by
    intro m hm
    rcases Nat.lt_or_ge (env 0) 2 with h | h
    · have : Nat.clog 2 (env 0) = 0 := Nat.clog_of_right_le_one (by omega) _
      have : m = 0 := by omega
      subst this; simpa using h1
    · have h4 : 2 ^ (Nat.clog 2 (env 0)).pred < env 0 :=
        Nat.pow_pred_clog_lt_self 2 (by omega : 1 < env 0)
      have h2 : 2 ^ m ≤ 2 ^ Nat.clog 2 (env 0) := Nat.pow_le_pow_right (by norm_num) hm
      have h3 : 2 ^ Nat.clog 2 (env 0) ≤ 2 * 2 ^ (Nat.clog 2 (env 0)).pred := by
        rcases Nat.eq_zero_or_pos (Nat.clog 2 (env 0)) with hc0 | hc0
        · rw [hc0]; simp
        · have e : (Nat.clog 2 (env 0)).pred + 1 = Nat.clog 2 (env 0) :=
            Nat.succ_pred_eq_of_pos hc0
          exact le_of_eq (by rw [← pow_succ', e])
      omega
  have key : ∀ m, 2 ^ min m (Nat.clog 2 (env 0)) < env 0 →
      min m (Nat.clog 2 (env 0)) < Nat.clog 2 (env 0) := fun m h => by
    by_contra h'
    have e : min m (Nat.clog 2 (env 0)) = Nat.clog 2 (env 0) := by omega
    rw [e] at h
    have := Nat.le_pow_clog (b := 2) (by norm_num) (env 0)
    omega
  simp only [clogT, bounded_iter, bounded_v_append, eval_v_append, orbit_clogT]
  refine ⟨by simpa using (show env 0 < B by omega), fun j => ?_, fun s hs j => ?_, ?_⟩
  · fin_cases j <;> simp [h0, h1]
  · have hs' : s < env 0 := by simpa using hs
    have hp := hpow _ (min_le_right s (Nat.clog 2 (env 0)))
    fin_cases j
    · simp [clogStep]
      refine ⟨⟨hp, by omega, h1⟩, ?_⟩
      split
      · omega
      · have := key s (by omega); omega
    · simp [clogStep]
      refine ⟨⟨hp, by omega, h1⟩, ?_⟩
      split
      · exact hp
      · omega
  · simp; omega

/-! ### Tables -/

/-- **Tables.** For `f : ℕ → ℕ` and `N`, the term whose value at `r` is `f r` for `r < N` and
`0` otherwise, by `N` nested branches testing `r = N - 1, …, 0`. -/
def table (f : ℕ → ℕ) : ℕ → Tm 1
  | 0 => const 0
  | N + 1 => ite (app eqT ![v 0, const N]) (const (f N)) (table f N)

@[simp] theorem eval_table (f : ℕ → ℕ) (N : ℕ) (env : Fin 1 → ℕ) :
    eval (table f N) x env = if env 0 < N then f (env 0) else 0 := by
  induction N with
  | zero => simp [table]
  | succ N ih =>
    simp only [table, eval_ite, eval_app, eval_eqT, ih]
    simp
    by_cases h : env 0 = N
    · simp [h]
    · have h2 : env 0 ≤ N ↔ env 0 < N := by omega
      have h3 : env 0 < N + 1 ↔ env 0 < N := by omega
      simp [h, h2, h3]

theorem bounded_table (f : ℕ → ℕ) {N : ℕ} {env : Fin 1 → ℕ} (h1 : 1 < B) (h0 : env 0 < B)
    (hN : N ≤ B) (hf : env 0 < N → f (env 0) < B) : Bounded B x (table f N) env := by
  induction N with
  | zero => simp [table]; omega
  | succ N ih =>
    simp only [table, bounded_ite, bounded_app, eval_app, eval_eqT, bounded_const]
    refine ⟨⟨by omega, fun j => ?_, bounded_eqT h1 ?_ ?_⟩, ?_⟩
    · fin_cases j <;> simp [h0] <;> omega
    · simpa using h0
    · simp; omega
    · by_cases h : env 0 = N
      · simp [h]; exact h ▸ hf (by omega)
      · simp [h]; exact ih (by omega) fun hN' => hf (by omega)

end Tm

end Cslib.Complexity.USTCON.Program
