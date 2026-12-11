/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Arith

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Walks and the search over label sequences as terms

The loops of the decider (`Cslib.Complexity.USTCON.Program.mainT`): for a rotation term `rot`
(arguments: a level `ℓ`, a vertex number and a label number) and a test term `tg`, `walkT`
follows `M` steps of `rot` from the vertex number `c (d⁴)^ℓ` along the digits of a number `u` in
base `d²`, `checkT` applies `tg` to the quotient of the end by `(d⁴)^ℓ`, and `searchT` tests
whether `checkT` is nonzero for some `u < (d²)^M`. Also the size parameters `levelsT` and
`walkLenT` of the decider.

## Main definitions

* `Cslib.Complexity.USTCON.Program.walkFold`: walks on numbers.
* `Cslib.Complexity.USTCON.Program.walkT`, `checkT`, `searchT`, `levelsT`, `walkLenT`.

## Main results

* `eval_walkT`, `eval_searchT`, and the bounds `bounded_walkT`, `bounded_searchT`.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open Tm

/-! ### Closed terms in any context -/

/-- **Closed terms in a context.** A term without variables as a term with `n` variables. -/
def Tm.closed {n : ℕ} (t : Tm 0) : Tm n := rename Fin.elim0 t

@[simp] theorem Tm.eval_closed {n : ℕ} (t : Tm 0) (x : List Bool) (env : Fin n → ℕ) :
    eval (closed t) x env = eval t x Fin.elim0 := by
  simp only [closed, eval_rename]
  congr 1
  funext i
  exact i.elim0

@[simp] theorem Tm.bounded_closed {B n : ℕ} (t : Tm 0) (x : List Bool) (env : Fin n → ℕ) :
    Bounded B x (closed t) env ↔ Bounded B x t Fin.elim0 := by
  simp only [closed, bounded_rename]
  have : env ∘ Fin.elim0 = Fin.elim0 := by funext i; exact i.elim0
  rw [this]

/-! ### Size parameters -/

/-- **Number of levels.** `4 ⌈log₂ (2 d² (2 |x|)²)⌉` (the number of levels `numLevels d 2 |x|`
of the decider). -/
def levelsT (d : ℕ) : Tm 0 :=
  app mulT ![const 4, app clogT ![app mulT ![const (2 * d ^ 2),
    app powT ![app mulT ![const 2, len], const 2]]]]

@[simp] theorem eval_levelsT (d : ℕ) (x : List Bool) (env : Fin 0 → ℕ) :
    eval (levelsT d) x env = 4 * Nat.clog 2 (2 * d ^ 2 * (2 * x.length) ^ 2) := by
  simp [levelsT]

/-- **Length of the walks.** For `ℓ` levels, `⌈log₂ (2 |x| (d⁴)^ℓ)⌉ + 1`. -/
def walkLenT (d : ℕ) : Tm 1 :=
  add (app clogT ![app mulT ![app mulT ![const 2, len], app powT ![const (d ^ 4), v 0]]])
    (const 1)

@[simp] theorem eval_walkLenT (d : ℕ) (x : List Bool) (env : Fin 1 → ℕ) :
    eval (walkLenT d) x env = Nat.clog 2 (2 * x.length * (d ^ 4) ^ env 0) + 1 := by
  simp [walkLenT]

/-! ### Walks -/

/-- **Numeric walks.** Starting at `V`, apply `R` with the digits `0, …, s - 1` of `u` in base
`D`, from the least significant one. -/
def walkFold (R : ℕ → ℕ → ℕ) (D u V s : ℕ) : ℕ :=
  ((List.range s).map fun i => u / D ^ i % D).foldl R V

theorem walkFold_succ (R : ℕ → ℕ → ℕ) (D u V s : ℕ) :
    walkFold R D u V (s + 1) = R (walkFold R D u V s) (u / D ^ s % D) := by
  simp [walkFold, List.range_succ]

/-- **Start of a walk.** The power `1` and the vertex number `c (d⁴)^ℓ`, for the arguments
`ℓ, M, c, u`. -/
def walkInit (d : ℕ) : Fin 2 → Tm 4 :=
  ![const 1, app mulT ![v 2, app powT ![const (d ^ 4), v 0]]]

/-- **One step of a walk.** Multiply the power `P = (d²)^i` by `d²`, and move the vertex number `V`
by the rotation `rot` with the label number `⌊u / P⌋ mod d²`. -/
def walkStep (d : ℕ) (rot : Tm 3) : Fin 2 → Tm (4 + 2) :=
  ![app mulT ![v 4, const (d * d)],
    app rot ![v 0, v 5, app modT ![app divT ![v 3, v 4], const (d * d)]]]

/-- **Walks.** For the arguments `ℓ, M, c, u`: the vertex number reached from `c (d⁴)^ℓ` by `M`
steps of `rot` (at level `ℓ`) along the digits of `u` in base `d²`. -/
def walkT (d : ℕ) (rot : Tm 3) : Tm 4 := iter 2 (v 1) (walkInit d) (walkStep d rot) (v 5)

theorem orbit_walkT (d : ℕ) (rot : Tm 3) (x : List Bool) (env : Fin 4 → ℕ) (s : ℕ) :
    orbit (walkInit d) (walkStep d rot) x env s =
      ![(d * d) ^ s, walkFold (fun V L => eval rot x ![env 0, V, L]) (d * d) (env 3)
        (env 2 * (d ^ 4) ^ env 0) s] := by
  induction s with
  | zero => funext j; fin_cases j <;> simp [orbit_zero, walkInit, walkFold]
  | succ s ih =>
    rw [orbit_succ, ih]
    funext j
    fin_cases j
    · simp [walkStep, pow_succ]
    · simp only [walkStep, walkFold_succ]
      simp only [Nat.reduceAdd, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.succ_eq_add_one, eval_app]
      congr 1
      funext i
      fin_cases i <;> simp

@[simp] theorem eval_walkT (d : ℕ) (rot : Tm 3) (x : List Bool) (env : Fin 4 → ℕ) :
    eval (walkT d rot) x env =
      walkFold (fun V L => eval rot x ![env 0, V, L]) (d * d) (env 3)
        (env 2 * (d ^ 4) ^ env 0) (env 1) := by
  simp only [walkT, eval_iter, eval_v_append, orbit_walkT]
  simp

/-- **The test at the end of a walk.** For the arguments `ℓ, M, c, u`: the value of `tg` at the
quotient of the end of the walk by `(d⁴)^ℓ` (the base dart). -/
def checkT (d : ℕ) (tg : Tm 1) (rot : Tm 3) : Tm 4 :=
  app tg ![app divT ![app (walkT d rot) ![v 0, v 1, v 2, v 3], app powT ![const (d ^ 4), v 0]]]

/-- **One round of the search.** The next number, and whether some number so far passed `checkT`. -/
def searchStep (d : ℕ) (tg : Tm 1) (rot : Tm 3) : Fin 2 → Tm (3 + 2) :=
  ![add (v 3) (const 1), app orT ![v 4, app (checkT d tg rot) ![v 0, v 1, v 2, v 3]]]

/-- **The search over label sequences.** For the arguments `ℓ, M, c`: `1` if `checkT` is
nonzero at some `u < (d²)^M`, else `0`. -/
def searchT (d : ℕ) (tg : Tm 1) (rot : Tm 3) : Tm 3 :=
  iter 2 (app powT ![const (d * d), v 1]) ![const 0, const 0] (searchStep d tg rot) (v 4)

/-- **The search flag.** `1` if `Q u ≠ 0` for some `u < s`, else `0`. -/
def searchFound (Q : ℕ → ℕ) (s : ℕ) : ℕ := if ∃ u < s, Q u ≠ 0 then 1 else 0

theorem searchFound_succ (Q : ℕ → ℕ) (s : ℕ) :
    searchFound Q (s + 1) = if searchFound Q s = 0 ∧ Q s = 0 then 0 else 1 := by
  unfold searchFound
  by_cases h1 : ∃ u < s, Q u ≠ 0
  · have h2 : ∃ u < s + 1, Q u ≠ 0 := by
      obtain ⟨u, hu, h⟩ := h1; exact ⟨u, by omega, h⟩
    rw [ite_eq_left h1, ite_eq_left h2]
    simp
  · by_cases h3 : Q s = 0
    · have h2 : ¬ ∃ u < s + 1, Q u ≠ 0 := by
        rintro ⟨u, hu, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
        · exact h1 ⟨u, hu, h⟩
        · exact h h3
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨rfl, h3⟩]
    · rw [ite_eq_right h1, ite_eq_left ⟨s, by omega, h3⟩, ite_eq_right]
      exact fun h => h3 h.2

theorem args_searchStep (env : Fin 3 → ℕ) (acc : Fin 2 → ℕ) (x : List Bool) :
    (fun i : Fin 4 => eval ((![v 0, v 1, v 2, v 3] : Fin 4 → Tm (3 + 2)) i) x
      (Fin.append env acc)) = ![env 0, env 1, env 2, acc 0] := by
  funext i
  fin_cases i <;> simp

theorem orbit_searchT (d : ℕ) (tg : Tm 1) (rot : Tm 3) (x : List Bool) (env : Fin 3 → ℕ)
    (s : ℕ) :
    orbit ![const 0, const 0] (searchStep d tg rot) x env s =
      ![s, searchFound (fun u => eval (checkT d tg rot) x ![env 0, env 1, env 2, u]) s] := by
  induction s with
  | zero => funext j; fin_cases j <;> simp [orbit_zero, searchFound]
  | succ s ih =>
    rw [orbit_succ, ih]
    funext j
    fin_cases j
    · simp [searchStep]
    · simp only [searchStep, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, eval_app,
        eval_orT]
      rw [args_searchStep, searchFound_succ]
      simp

@[simp] theorem eval_searchT (d : ℕ) (tg : Tm 1) (rot : Tm 3) (x : List Bool)
    (env : Fin 3 → ℕ) :
    eval (searchT d tg rot) x env =
      if ∃ u < (d * d) ^ env 1, eval (checkT d tg rot) x ![env 0, env 1, env 2, u] ≠ 0 then 1
      else 0 := by
  simp only [searchT, eval_iter, eval_v_append, orbit_searchT]
  simp [searchFound]

@[simp] theorem eval_searchT' (d : ℕ) (tg : Tm 1) (rot : Tm 3) (x : List Bool) (a b c : ℕ) :
    eval (searchT d tg rot) x ![a, b, c] =
      if ∃ u < (d * d) ^ b, eval (checkT d tg rot) x ![a, b, c, u] ≠ 0 then 1 else 0 := by
  rw [eval_searchT]
  rfl

/-! ### Bounds -/

theorem bounded_app_of {B n k : ℕ} {x : List Bool} {t : Tm k} {args : Fin k → Tm n}
    {env : Fin n → ℕ} (h0 : 0 < B) (ha : ∀ j, Bounded B x (args j) env)
    (ht : Bounded B x t fun j => eval (args j) x env) : Bounded B x (app t args) env :=
  (bounded_app t args x env).2 ⟨h0, ha, ht⟩

/-- **Bound for the number of levels.** -/
theorem bounded_levelsT {d B : ℕ} {x : List Bool} (hd : 1 ≤ d)
    (hB : 8 * (2 * d ^ 2 * (2 * x.length) ^ 2) + 8 * x.length + 8 * d ^ 2 + 16 < B) :
    Bounded B x (levelsT d) Fin.elim0 := by
  have hn2 : 2 * x.length ≤ (2 * x.length) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hd2 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd
  have hY : (2 * x.length) ^ 2 ≤ 2 * d ^ 2 * (2 * x.length) ^ 2 :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hc := clog_le_self (2 * d ^ 2 * (2 * x.length) ^ 2)
  have h0 : 0 < B := by omega
  have h1 : 1 < B := by omega
  unfold levelsT
  refine bounded_app_of h0 (fun j => ?_) (bounded_mulT ?_ ?_ ?_)
  · fin_cases j
    · simp; omega
    · refine bounded_app_of h0 (fun j => ?_) (bounded_clogT h1 ?_)
      · fin_cases j
        refine bounded_app_of h0 (fun j => ?_) (bounded_mulT ?_ ?_ ?_)
        · fin_cases j
          · simp; omega
          · refine bounded_app_of h0 (fun j => ?_) (bounded_powT h1 ?_ ?_ ?_)
            · fin_cases j
              · refine bounded_app_of h0 (fun j => ?_) (bounded_mulT ?_ ?_ ?_)
                · fin_cases j <;> simp <;> omega
                all_goals simp; omega
              · simp; omega
            all_goals simp; omega
        all_goals simp; omega
      · simp; omega
  all_goals simp; omega

/-- **Bound for the length of the walks.** -/
theorem bounded_walkLenT {d B : ℕ} {x : List Bool} (env : Fin 1 → ℕ)
    (hB : 8 * (2 * x.length * (d ^ 4) ^ env 0) + 8 * (d ^ 4) ^ env 0 + 8 * d ^ 4 + 8 * env 0 +
      8 * x.length + 16 < B) :
    Bounded B x (walkLenT d) env := by
  have hc := clog_le_self (2 * x.length * (d ^ 4) ^ env 0)
  have h0 : 0 < B := by omega
  have h1 : 1 < B := by omega
  unfold walkLenT
  refine (bounded_add _ _ _).2 ⟨?_, by simp; omega, by simp; omega⟩
  refine bounded_app_of h0 (fun j => ?_) (bounded_clogT h1 ?_)
  · fin_cases j
    refine bounded_app_of h0 (fun j => ?_) (bounded_mulT ?_ ?_ ?_)
    · fin_cases j
      · refine bounded_app_of h0 (fun j => ?_) (bounded_mulT ?_ ?_ ?_)
        · fin_cases j <;> simp <;> omega
        all_goals simp; omega
      · refine bounded_app_of h0 (fun j => ?_) (bounded_powT h1 ?_ ?_ ?_)
        · fin_cases j <;> simp <;> omega
        all_goals simp; omega
    all_goals simp; omega
  · simp; omega

/-- **Bound for walks.** For the arguments `ℓ, M, c, u` (`env`): if the numbers involved are
small enough, every step of `rot` along the walk is bounded and every vertex number of the walk
is below `B`, then `walkT` is bounded. -/
theorem bounded_walkT {d B : ℕ} {x : List Bool} (rot : Tm 3) (env : Fin 4 → ℕ) (hd : 1 ≤ d)
    (hB : 8 * (d * d) ^ (env 1 + 1) + 8 * (env 2 * (d ^ 4) ^ env 0) + 8 * (d ^ 4) ^ env 0 +
      8 * d ^ 4 + 8 * env 0 + 8 * env 1 + 8 * env 2 + 8 * env 3 + 16 < B)
    (hR : ∀ s < env 1, Bounded B x rot ![env 0, walkFold (fun V L => eval rot x ![env 0, V, L])
      (d * d) (env 3) (env 2 * (d ^ 4) ^ env 0) s, env 3 / (d * d) ^ s % (d * d)])
    (hV : ∀ s ≤ env 1, walkFold (fun V L => eval rot x ![env 0, V, L]) (d * d) (env 3)
      (env 2 * (d ^ 4) ^ env 0) s < B) :
    Bounded B x (walkT d rot) env := by
  have h0 : 0 < B := by omega
  have h1 : 1 < B := by omega
  have hD : 1 ≤ d * d := Nat.mul_pos hd hd
  have hpow : ∀ s ≤ env 1 + 1, (d * d) ^ s ≤ (d * d) ^ (env 1 + 1) :=
    fun s hs => Nat.pow_le_pow_right hD hs
  have hD1 : d * d ≤ (d * d) ^ (env 1 + 1) := by
    simpa using hpow 1 (by omega)
  simp only [walkT, bounded_iter, orbit_walkT]
  refine ⟨by simp; omega, fun j => ?_, fun s hs j => ?_, ?_⟩
  · fin_cases j
    · simp [walkInit]; omega
    · simp only [walkInit]
      refine bounded_app_of h0 (fun j => ?_) (bounded_mulT ?_ ?_ ?_)
      · fin_cases j
        · simp; omega
        · refine bounded_app_of h0 (fun j => ?_) (bounded_powT h1 ?_ ?_ ?_)
          · fin_cases j <;> simp <;> omega
          all_goals simp; omega
      all_goals simp; omega
  · have hs' : s < env 1 := by simpa using hs
    have hps := hpow s (by omega)
    have hps1 := hpow (s + 1) (by omega)
    have hVs := hV s hs'.le
    fin_cases j
    · have hps1' : (d * d) ^ s * (d * d) < B := by rw [← pow_succ]; omega
      simp only [walkStep]
      refine bounded_app_of h0 (fun j => ?_) (bounded_mulT ?_ ?_ ?_)
      · fin_cases j <;> simp <;> omega
      all_goals simp; omega
    · simp only [walkStep]
      have hq : env 3 / (d * d) ^ s ≤ env 3 := Nat.div_le_self _ _
      have hr : env 3 / (d * d) ^ s % (d * d) < d * d := Nat.mod_lt _ (by omega)
      refine bounded_app_of h0 (fun j => ?_) ?_
      · fin_cases j
        · simp; omega
        · simp; omega
        · refine bounded_app_of h0 (fun j => ?_) (bounded_modT h1 ?_ ?_)
          · fin_cases j
            · refine bounded_app_of h0 (fun j => ?_) (bounded_divT h1 ?_ ?_)
              · fin_cases j <;> simp <;> omega
              all_goals simp; omega
            · simp; omega
          all_goals simp; omega
      · have e : (fun j => eval ((![v 0, v 5, app modT ![app divT ![v 3, v 4],
            const (d * d)]] : Fin 3 → Tm (4 + 2)) j) x (Fin.append env
              ![(d * d) ^ s, walkFold (fun V L => eval rot x ![env 0, V, L]) (d * d) (env 3)
                (env 2 * (d ^ 4) ^ env 0) s])) =
            ![env 0, walkFold (fun V L => eval rot x ![env 0, V, L]) (d * d) (env 3)
              (env 2 * (d ^ 4) ^ env 0) s, env 3 / (d * d) ^ s % (d * d)] := by
          funext j; fin_cases j <;> simp
        rw [e]
        exact hR s hs'
  · simp only [Nat.reduceAdd, Nat.succ_eq_add_one, eval_v, Fin.mk_one, Fin.isValue,
      bounded_v_append, Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact hV _ le_rfl

/-- **Bound for the test at the end of a walk.** -/
theorem bounded_checkT {d B : ℕ} {x : List Bool} (tg : Tm 1) (rot : Tm 3) (env : Fin 4 → ℕ)
    (hd : 1 ≤ d)
    (hB : 8 * (d * d) ^ (env 1 + 1) + 8 * (env 2 * (d ^ 4) ^ env 0) + 8 * (d ^ 4) ^ env 0 +
      8 * d ^ 4 + 8 * env 0 + 8 * env 1 + 8 * env 2 + 8 * env 3 + 16 < B)
    (hR : ∀ s < env 1, Bounded B x rot ![env 0, walkFold (fun V L => eval rot x ![env 0, V, L])
      (d * d) (env 3) (env 2 * (d ^ 4) ^ env 0) s, env 3 / (d * d) ^ s % (d * d)])
    (hV : ∀ s ≤ env 1, walkFold (fun V L => eval rot x ![env 0, V, L]) (d * d) (env 3)
      (env 2 * (d ^ 4) ^ env 0) s < B)
    (htg : Bounded B x tg ![walkFold (fun V L => eval rot x ![env 0, V, L]) (d * d) (env 3)
      (env 2 * (d ^ 4) ^ env 0) (env 1) / (d ^ 4) ^ env 0]) :
    Bounded B x (checkT d tg rot) env := by
  have h0 : 0 < B := by omega
  have h1 : 1 < B := by omega
  have hw := bounded_walkT rot env hd hB hR hV
  have hwv := hV (env 1) le_rfl
  unfold checkT
  refine bounded_app_of h0 (fun j => ?_) ?_
  · fin_cases j
    refine bounded_app_of h0 (fun j => ?_) (bounded_divT h1 ?_ ?_)
    · fin_cases j
      · refine bounded_app_of h0 (fun j => ?_) ?_
        · fin_cases j <;> simp <;> omega
        · have e : (fun j => eval ((![v 0, v 1, v 2, v 3] : Fin 4 → Tm 4) j) x env) = env := by
            funext j; fin_cases j <;> rfl
          rw [e]; exact hw
      · refine bounded_app_of h0 (fun j => ?_) (bounded_powT h1 ?_ ?_ ?_)
        · fin_cases j <;> simp <;> omega
        all_goals simp; omega
    · simp only [Fin.isValue, Matrix.cons_val_zero, eval_app, eval_walkT, eval_v, Fin.zero_eta,
        Matrix.cons_val, Fin.reduceFinMk, Matrix.cons_val_one, Fin.mk_one]
      exact hwv
    · simp; omega
  · have e : (fun j => eval ((![v 0, v 1, v 2, v 3] : Fin 4 → Tm 4) j) x env) = env := by
      funext j; fin_cases j <;> rfl
    have e2 : (fun j => eval ((![app divT ![app (walkT d rot) ![v 0, v 1, v 2, v 3],
        app powT ![const (d ^ 4), v 0]]] : Fin 1 → Tm 4) j) x env) =
        ![walkFold (fun V L => eval rot x ![env 0, V, L]) (d * d) (env 3)
          (env 2 * (d ^ 4) ^ env 0) (env 1) / (d ^ 4) ^ env 0] := by
      funext j; fin_cases j; simp [e]
    rw [e2]
    exact htg

/-- **Bound for the search.** For the arguments `ℓ, M, c` (`env`): if `(d²)^(M+1)` is small
enough and `checkT` is bounded at every `u < (d²)^M`, then `searchT` is bounded. -/
theorem bounded_searchT {d B : ℕ} {x : List Bool} (tg : Tm 1) (rot : Tm 3) (env : Fin 3 → ℕ)
    (hd : 1 ≤ d) (hB : 8 * (d * d) ^ (env 1 + 1) + 8 * env 0 + 8 * env 1 + 8 * env 2 + 16 < B)
    (hc : ∀ u < (d * d) ^ env 1, Bounded B x (checkT d tg rot) ![env 0, env 1, env 2, u]) :
    Bounded B x (searchT d tg rot) env := by
  have h0 : 0 < B := by omega
  have h1 : 1 < B := by omega
  have hD : 1 ≤ d * d := Nat.mul_pos hd hd
  have hM : (d * d) ^ env 1 ≤ (d * d) ^ (env 1 + 1) := Nat.pow_le_pow_right hD (by omega)
  have hD1 : d * d ≤ (d * d) ^ (env 1 + 1) := by
    simpa using Nat.pow_le_pow_right hD (show 1 ≤ env 1 + 1 by omega)
  have hF : ∀ (Q : ℕ → ℕ) s, searchFound Q s ≤ 1 := fun Q s => by
    unfold searchFound; split <;> omega
  simp only [searchT, bounded_iter, orbit_searchT]
  refine ⟨?_, fun j => by fin_cases j <;> simp <;> omega, fun s hs j => ?_, ?_⟩
  · refine bounded_app_of h0 (fun j => ?_) (bounded_powT h1 ?_ ?_ ?_)
    · fin_cases j <;> simp <;> omega
    all_goals simp; omega
  · have hs' : s < (d * d) ^ env 1 := by simpa using hs
    have hcs := hc s hs'
    have hcl := eval_lt hcs
    fin_cases j
    · simp [searchStep]; omega
    · simp only [searchStep]
      refine bounded_app_of h0 (fun j => ?_) (bounded_orT h1 ?_ ?_)
      · fin_cases j
        · simp; have := hF (fun u => eval (checkT d tg rot) x ![env 0, env 1, env 2, u]) s; omega
        · simp only [Fin.mk_one, Matrix.cons_val_one]
          refine bounded_app_of h0 (fun j => ?_) ?_
          · fin_cases j <;> simp <;> omega
          · rw [args_searchStep]; exact hcs
      · simp; have := hF (fun u => eval (checkT d tg rot) x ![env 0, env 1, env 2, u]) s; omega
      · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
          eval_app]
        rw [args_searchStep]; exact hcl
  · simp only [Nat.reduceAdd, Nat.succ_eq_add_one, eval_app, eval_powT, Fin.isValue,
      Matrix.cons_val_zero, eval_const, Matrix.cons_val_one, Matrix.cons_val_fin_one, eval_v,
      Fin.mk_one, bounded_v_append, Nat.reduceLT, ↓reduceDIte, Nat.reduceSub]
    have := hF (fun u => eval (checkT d tg rot) x ![env 0, env 1, env 2, u]) ((d * d) ^ env 1)
    omega

end Cslib.Complexity.USTCON.Program
