/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Arith
public import CSLibExt.Computability.Complexity.USTCON.Input
public import CSLibExt.Computability.Complexity.USTCON.Spec

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# The input layer as terms

Terms of `Cslib.Complexity.USTCON.Program.Tm` that compute the position-level view of the
instance encoding (`Cslib.Complexity.USTCON.Input`): spans, searches, block scans, block
remainders and the spans of the layout of an instance. They only read the input bit by bit;
they never decode a number. The comparisons of numerals, the edge count and well-formedness
built from them are in `Program.InputCheck`.

A span is handled as three terms (start, stride, length), `Fin 3 → Tm n`; `evalSpan` reads
them back as a `Span`. Searches are the loops `findUpT` and `findDownT`, which compute
`findUp` and `findDown` of a predicate given as a term.

## Main definitions

* `findUpT`, `findDownT`, `blockLenT`, `payloadT`, `restT`, `blocksFromT`.
* Layout spans `vertexCountSpanT`, `edgesSpanT`, `sourceSpanT`, `targetSpanT`, `edgeRestT`,
  `edgeBlockT`, `endpointT`.

## Main results

* `eval_findUpT`, `eval_findDownT`, `eval_blockLenT`, `evalSpan_payloadT`, `evalSpan_restT`,
  `evalSpan_blocksFromT` and their `bounded_*` lemmas.
* `evalSpan_vertexCountSpanT`, …, `evalSpan_endpointT`: the layout spans as terms, with their
  `bounded_*` lemmas under `32 * (x.length + 1) ≤ B`.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.BitstringSpan Cslib.Complexity.LogReg Tm

variable {B : ℕ} {x : List Bool}

/-! ### Options and spans as numbers -/

/-- **Options as numbers.** `none` is coded `0` and `some k` is coded `k + 1`. -/
def optEnc : Option ℕ → ℕ
  | none => 0
  | some k => k + 1

@[simp] theorem optEnc_none : optEnc none = 0 := rfl

@[simp] theorem optEnc_some (k : ℕ) : optEnc (some k) = k + 1 := rfl

theorem optEnc_eq_zero_iff {o : Option ℕ} : optEnc o = 0 ↔ o = none := by
  cases o <;> simp

/-- **Spans as environments.** The start, stride and length of a span. -/
def spanEnv (f : Span) : Fin 3 → ℕ := ![f.start, f.stride, f.len]

@[simp] theorem spanEnv_zero (f : Span) : spanEnv f 0 = f.start := rfl

@[simp] theorem spanEnv_one (f : Span) : spanEnv f 1 = f.stride := rfl

@[simp] theorem spanEnv_two (f : Span) : spanEnv f 2 = f.len := rfl

/-- **Value of a span of terms.** The span whose start, stride and length are the values of the
three terms. -/
def evalSpan {n : ℕ} (f : Fin 3 → Tm n) (x : List Bool) (env : Fin n → ℕ) : Span :=
  ⟨eval (f 0) x env, eval (f 1) x env, eval (f 2) x env⟩

theorem fun_eval_eq_spanEnv {n : ℕ} (f : Fin 3 → Tm n) (x : List Bool) (env : Fin n → ℕ) :
    (fun j => eval (f j) x env) = spanEnv (evalSpan f x env) := by
  funext j; fin_cases j <;> rfl

theorem spanEnv_lt {f : Span} (hf : f.Fits x) (hd : f.stride < B) (hB : x.length < B) :
    ∀ j, spanEnv f j < B := by
  have := hf.start_le; have := hf.len_le
  intro j; fin_cases j
  · change f.start < B; omega
  · exact hd
  · change f.len < B; omega

/-- **Applying a span transformer.** The three terms `T j` applied to the three terms of `f`. -/
def mapSpan {n : ℕ} (T : Fin 3 → Tm 3) (f : Fin 3 → Tm n) : Fin 3 → Tm n :=
  fun j => app (T j) f

theorem evalSpan_mapSpan {n : ℕ} (T : Fin 3 → Tm 3) (f : Fin 3 → Tm n) (x : List Bool)
    (env : Fin n → ℕ) :
    evalSpan (mapSpan T f) x env = evalSpan T x (spanEnv (evalSpan f x env)) := by
  unfold evalSpan mapSpan
  simp only [eval_app]
  rw [fun_eval_eq_spanEnv f x env]
  rfl

theorem bounded_mapSpan {n : ℕ} {T : Fin 3 → Tm 3} {f : Fin 3 → Tm n} {env : Fin n → ℕ}
    (hB : 0 < B) (hf : ∀ j, Bounded B x (f j) env)
    (hT : ∀ j, Bounded B x (T j) (spanEnv (evalSpan f x env))) (j : Fin 3) :
    Bounded B x (mapSpan T f j) env := by
  rw [mapSpan, bounded_app, fun_eval_eq_spanEnv]
  exact ⟨hB, hf, hT j⟩

/-! ### Small helpers -/

/-- **Accumulator variables.** Variable `n + j` of a loop body over `n` outer variables. -/
def accV {n m : ℕ} (j : Fin m) : Tm (n + m) := var (Fin.natAdd n j)

@[simp] theorem eval_accV {n m : ℕ} (j : Fin m) (x : List Bool) (env : Fin n → ℕ)
    (acc : Fin m → ℕ) : eval (accV j : Tm (n + m)) x (Fin.append env acc) = acc j := by
  simp [accV, Fin.append_right]

@[simp] theorem bounded_accV {n m : ℕ} (j : Fin m) (env : Fin n → ℕ) (acc : Fin m → ℕ) :
    Bounded B x (accV j : Tm (n + m)) (Fin.append env acc) ↔ acc j < B := by
  simp [accV, Fin.append_right]

/-- **Span variables.** The first three variables of a loop body over a span. -/
def spanVars {m : ℕ} (j : Fin 3) : Tm (3 + m) := var (Fin.castAdd m j)

@[simp] theorem eval_spanVars {m : ℕ} (j : Fin 3) (f : Span) (acc : Fin m → ℕ) :
    eval (spanVars j : Tm (3 + m)) x (Fin.append (spanEnv f) acc) = spanEnv f j := by
  simp [spanVars, Fin.append_left]

@[simp] theorem bounded_spanVars {m : ℕ} (j : Fin 3) (f : Span) (acc : Fin m → ℕ) :
    Bounded B x (spanVars j : Tm (3 + m)) (Fin.append (spanEnv f) acc) ↔ spanEnv f j < B := by
  simp [spanVars, Fin.append_left]

theorem evalSpan_spanVars {m : ℕ} (f : Span) (acc : Fin m → ℕ) :
    evalSpan (spanVars : Fin 3 → Tm (3 + m)) x (Fin.append (spanEnv f) acc) = f := by
  simp only [evalSpan, eval_spanVars, spanEnv_zero, spanEnv_one, spanEnv_two]

/-- **Local definitions.** `letT a body`: `body` with the value of `a` as one more variable. -/
def letT {n : ℕ} (a : Tm n) (body : Tm (n + 1)) : Tm n :=
  Tm.iter 1 (const 0) (fun _ => a) (fun j => accV j) body

@[simp] theorem eval_letT {n : ℕ} (a : Tm n) (body : Tm (n + 1)) (x : List Bool)
    (env : Fin n → ℕ) :
    eval (letT a body) x env = eval body x (Fin.append env fun _ => eval a x env) := by
  simp only [letT, eval_iter, eval_const, orbit_zero]

theorem bounded_letT {n : ℕ} {a : Tm n} {body : Tm (n + 1)} {env : Fin n → ℕ}
    (ha : Bounded B x a env) (hb : Bounded B x body (Fin.append env fun _ => eval a x env)) :
    Bounded B x (letT a body) env := by
  have h0 : 0 < B := Nat.zero_lt_of_lt (eval_lt ha)
  simp only [letT, bounded_iter, bounded_const, eval_const, orbit_zero]
  exact ⟨h0, fun _ => ha, fun s hs => absurd hs (Nat.not_lt_zero _), hb⟩

/-- **Products of terms.** -/
def mulAt {n : ℕ} (a b : Tm n) : Tm n := app mulT ![a, b]

@[simp] theorem eval_mulAt {n : ℕ} (a b : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (mulAt a b) x env = eval a x env * eval b x env := by
  simp [mulAt]

theorem bounded_mulAt {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (hb : Bounded B x b env) (hab : eval a x env * eval b x env < B) :
    Bounded B x (mulAt a b) env := by
  rw [mulAt, bounded_app]
  refine ⟨Nat.zero_lt_of_lt (eval_lt ha), fun j => ?_, bounded_mulT (eval_lt ha) (eval_lt hb) hab⟩
  fin_cases j
  · exact ha
  · exact hb

/-- **Conjunction of terms.** -/
def andAt {n : ℕ} (a b : Tm n) : Tm n := app andT ![a, b]

theorem eval_andAt {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} {p q : Bool}
    (ha : eval a x env = p.toNat) (hb : eval b x env = q.toNat) :
    eval (andAt a b) x env = (p && q).toNat := by
  simp only [andAt, eval_app, eval_andT]
  change (if eval a x env ≠ 0 ∧ eval b x env ≠ 0 then 1 else 0) = _
  rw [ha, hb]; cases p <;> cases q <;> simp

theorem bounded_andAt {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (hb : Bounded B x b env) (h1 : 1 < B) : Bounded B x (andAt a b) env := by
  rw [andAt, bounded_app]
  refine ⟨by omega, fun j => ?_, bounded_andT h1 (eval_lt ha) (eval_lt hb)⟩
  fin_cases j
  · exact ha
  · exact hb

/-- **Disjunction of terms.** -/
def orAt {n : ℕ} (a b : Tm n) : Tm n := app orT ![a, b]

theorem eval_orAt {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} {p q : Bool}
    (ha : eval a x env = p.toNat) (hb : eval b x env = q.toNat) :
    eval (orAt a b) x env = (p || q).toNat := by
  simp only [orAt, eval_app, eval_orT]
  change (if eval a x env = 0 ∧ eval b x env = 0 then 0 else 1) = _
  rw [ha, hb]; cases p <;> cases q <;> simp

theorem bounded_orAt {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (hb : Bounded B x b env) (h1 : 1 < B) : Bounded B x (orAt a b) env := by
  rw [orAt, bounded_app]
  refine ⟨by omega, fun j => ?_, bounded_orT h1 (eval_lt ha) (eval_lt hb)⟩
  fin_cases j
  · exact ha
  · exact hb

/-- **Equality test of terms.** -/
def eqAt {n : ℕ} (a b : Tm n) : Tm n := app eqT ![a, b]

@[simp] theorem eval_eqAt {n : ℕ} (a b : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (eqAt a b) x env = (decide (eval a x env = eval b x env)).toNat := by
  simp only [eqAt, eval_app, eval_eqT]
  change (if eval a x env = eval b x env then 1 else 0) = _
  by_cases h : eval a x env = eval b x env <;> simp [h]

theorem bounded_eqAt {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (hb : Bounded B x b env) (h1 : 1 < B) : Bounded B x (eqAt a b) env := by
  rw [eqAt, bounded_app]
  refine ⟨by omega, fun j => ?_, bounded_eqT h1 (eval_lt ha) (eval_lt hb)⟩
  fin_cases j
  · exact ha
  · exact hb

/-- **Negation of a term.** -/
def notAt {n : ℕ} (a : Tm n) : Tm n := app notT ![a]

theorem eval_notAt {n : ℕ} {a : Tm n} {env : Fin n → ℕ} {p : Bool}
    (ha : eval a x env = p.toNat) : eval (notAt a) x env = (!p).toNat := by
  simp only [notAt, eval_app, eval_notT]
  change (if eval a x env = 0 then 1 else 0) = _
  rw [ha]; cases p <;> simp

theorem bounded_notAt {n : ℕ} {a : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (h1 : 1 < B) : Bounded B x (notAt a) env := by
  rw [notAt, bounded_app]
  refine ⟨by omega, fun j => ?_, bounded_notT h1 (eval_lt ha)⟩
  fin_cases j
  exact ha

theorem eval_ltb_bool {n : ℕ} (a b : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (ltb a b) x env = (decide (eval a x env < eval b x env)).toNat := by
  rw [eval_ltb]; by_cases h : eval a x env < eval b x env <;> simp [h]

/-! ### Reading bits -/

theorem sym_bit (x : List Bool) (a : ℕ) :
    (if sym x a / 2 = 0 then sym x a else 0) = (x.getD a false).toNat := by
  unfold sym
  rw [List.getD_eq_getElem?_getD]
  cases x[a]? with
  | none => rfl
  | some b => cases b <;> rfl

/-- **An input bit.** The bit of `x` at the position given by the variable, as `0` or `1`
(`0` past the end). -/
def bitT : Tm 1 := Tm.ite (half (Tm.read (var 0))) (const 0) (Tm.read (var 0))

@[simp] theorem eval_bitT (x : List Bool) (env : Fin 1 → ℕ) :
    eval bitT x env = (x.getD (env 0) false).toNat :=
  sym_bit x (env 0)

theorem bounded_bitT {env : Fin 1 → ℕ} (h : env 0 < B) (h2 : 2 < B) :
    Bounded B x bitT env := by
  simp only [bitT, bounded_ite, bounded_half, bounded_read, bounded_var, bounded_const]
  refine ⟨⟨h, h2⟩, ?_⟩
  split_ifs
  · exact ⟨h, h2⟩
  · omega

/-- **A bit of a span.** Bit `k` of the span `f`, as `0` or `1`. -/
def spanBitAt {n : ℕ} (f : Fin 3 → Tm n) (k : Tm n) : Tm n :=
  app bitT ![add (f 0) (mulAt (f 1) k)]

@[simp] theorem eval_spanBitAt {n : ℕ} (f : Fin 3 → Tm n) (k : Tm n) (x : List Bool)
    (env : Fin n → ℕ) :
    eval (spanBitAt f k) x env = ((evalSpan f x env).bit x (eval k x env)).toNat := by
  simp only [spanBitAt, eval_app, eval_bitT, Matrix.cons_val_zero, eval_add, eval_mulAt]
  rfl

theorem bounded_spanBitAt {n : ℕ} {f : Fin 3 → Tm n} {k : Tm n} {env : Fin n → ℕ}
    (hf : ∀ j, Bounded B x (f j) env) (hk : Bounded B x k env)
    (hfit : (evalSpan f x env).Fits x) (hlt : eval k x env < (evalSpan f x env).len)
    (hB : x.length < B) (h2 : 2 < B) : Bounded B x (spanBitAt f k) env := by
  obtain ⟨hs, hstop⟩ := hfit
  simp only [evalSpan, Span.stop] at hs hstop hlt
  have h1 : eval (f 1) x env * eval k x env < eval (f 1) x env * eval (f 2) x env :=
    Nat.mul_lt_mul_of_pos_left hlt hs
  have hsum : Bounded B x (add (f 0) (mulAt (f 1) k)) env := by
    rw [bounded_add, eval_mulAt]
    exact ⟨hf 0, bounded_mulAt (hf 1) hk (by omega), by omega⟩
  rw [spanBitAt, bounded_app]
  refine ⟨by omega, fun j => ?_, bounded_bitT ?_ h2⟩
  · fin_cases j
    exact hsum
  · change eval (add (f 0) (mulAt (f 1) k)) x env < B
    rw [eval_add, eval_mulAt]; omega

/-! ### Upward search -/

/-- **Result update of the search loops.** Keep a hit (a nonzero result in variable `n + 1`), or
record `i + 1` when the predicate `P` holds at the current index `i` (variable `n`). -/
def searchRes {n : ℕ} (P : Tm (n + 2)) : Tm (n + 2) :=
  Tm.ite (accV 1) (accV 1) (Tm.ite P (add (accV 0) (const 1)) (const 0))

theorem eval_searchRes {n : ℕ} {P : Tm (n + 2)} {p : ℕ → Bool} {env : Fin n → ℕ}
    (hP : ∀ acc : Fin 2 → ℕ, eval P x (Fin.append env acc) = (p (acc 0)).toNat)
    (acc : Fin 2 → ℕ) :
    eval (searchRes P) x (Fin.append env acc) =
      if acc 1 = 0 then (if p (acc 0) then acc 0 + 1 else 0) else acc 1 := by
  simp only [searchRes, eval_ite, eval_accV, hP, eval_add, eval_const]
  cases p (acc 0) <;> simp

theorem bounded_searchRes {n : ℕ} {P : Tm (n + 2)} {env : Fin n → ℕ} {acc : Fin 2 → ℕ}
    (h1 : acc 1 < B) (h0 : acc 0 + 1 < B)
    (hP : acc 1 = 0 → Bounded B x P (Fin.append env acc)) :
    Bounded B x (searchRes P) (Fin.append env acc) := by
  simp only [searchRes, bounded_ite, bounded_accV, eval_accV, bounded_add, bounded_const,
    eval_const]
  refine ⟨h1, ?_⟩
  split_ifs with ha hb
  · exact ⟨hP ha, by omega⟩
  · exact ⟨hP ha, ⟨by omega, by omega, by omega⟩⟩
  · exact h1

/-- **Update of the upward search.** The update of `findUpT`: count the index up and record the
first hit (`searchRes`). -/
def findUpStep {n : ℕ} (P : Tm (n + 2)) : Fin 2 → Tm (n + 2) :=
  ![add (accV 0) (const 1), searchRes P]

/-- **Upward search.** For a predicate term `P` (the index is variable `n`; variable `n + 1` is
the result accumulator, which `P` may ignore) and terms `a`, `c`: `optEnc (findUp p a c)`, where
`p` is the predicate `P` computes. -/
def findUpT {n : ℕ} (P : Tm (n + 2)) (a c : Tm n) : Tm n :=
  Tm.iter 2 c ![a, const 0] (findUpStep P) (accV 1)

theorem init2 {n : ℕ} (a b : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    (fun j => eval ((![a, b] : Fin 2 → Tm n) j) x env) = ![eval a x env, eval b x env] := by
  funext j; fin_cases j <;> rfl

theorem findUpStep_apply {n : ℕ} {P : Tm (n + 2)} {p : ℕ → Bool} {env : Fin n → ℕ}
    (hP : ∀ acc : Fin 2 → ℕ, eval P x (Fin.append env acc) = (p (acc 0)).toNat)
    (acc : Fin 2 → ℕ) :
    (fun j => eval (findUpStep P j) x (Fin.append env acc)) =
      ![acc 0 + 1, if acc 1 = 0 then (if p (acc 0) then acc 0 + 1 else 0) else acc 1] := by
  funext j; fin_cases j
  · change eval (add (accV 0) (const 1)) x (Fin.append env acc) = acc 0 + 1
    simp
  · exact eval_searchRes hP acc

theorem findUp_iterate {n : ℕ} {P : Tm (n + 2)} {p : ℕ → Bool} {env : Fin n → ℕ}
    (hP : ∀ acc : Fin 2 → ℕ, eval P x (Fin.append env acc) = (p (acc 0)).toNat) :
    ∀ c a r, (fun acc j => eval (findUpStep P j) x (Fin.append env acc))^[c] ![a, r] =
      ![a + c, if r = 0 then optEnc (findUp p a c) else r] := by
  intro c
  induction c with
  | zero =>
    intro a r; funext j; fin_cases j <;> by_cases hr : r = 0 <;> simp [findUp, hr]
  | succ c ih =>
    intro a r
    rw [Function.iterate_succ_apply, findUpStep_apply hP, ih]
    funext j; fin_cases j
    · change a + 1 + c = a + (c + 1); omega
    · cases hpa : p a <;> by_cases hr : r = 0 <;> simp [findUp, hpa, hr]

theorem orbit_findUp {n : ℕ} {P : Tm (n + 2)} {a : Tm n} {p : ℕ → Bool} {env : Fin n → ℕ}
    (hP : ∀ acc : Fin 2 → ℕ, eval P x (Fin.append env acc) = (p (acc 0)).toNat) (s : ℕ) :
    orbit ![a, const 0] (findUpStep P) x env s =
      ![eval a x env + s, optEnc (findUp p (eval a x env) s)] := by
  rw [orbit, init2, findUp_iterate hP]
  simp

theorem eval_findUpT {n : ℕ} {P : Tm (n + 2)} {a c : Tm n} {p : ℕ → Bool} {env : Fin n → ℕ}
    (hP : ∀ acc : Fin 2 → ℕ, eval P x (Fin.append env acc) = (p (acc 0)).toNat) :
    eval (findUpT P a c) x env = optEnc (findUp p (eval a x env) (eval c x env)) := by
  rw [findUpT, eval_iter, orbit_findUp hP, eval_accV]
  rfl

theorem optEnc_findUp_le (p : ℕ → Bool) (a c : ℕ) : optEnc (findUp p a c) ≤ a + c := by
  rcases h : findUp p a c with _ | j
  · simp
  · have := (findUp_eq_some_iff.1 h).2.1; simp; omega

theorem bounded_findUpT {n : ℕ} {P : Tm (n + 2)} {a c : Tm n} {p : ℕ → Bool}
    {env : Fin n → ℕ}
    (hP : ∀ acc : Fin 2 → ℕ, eval P x (Fin.append env acc) = (p (acc 0)).toNat)
    (ha : Bounded B x a env) (hc : Bounded B x c env)
    (hB : eval a x env + eval c x env + 1 < B)
    (hPb : ∀ acc : Fin 2 → ℕ, acc 0 < eval a x env + eval c x env →
      Bounded B x P (Fin.append env acc)) :
    Bounded B x (findUpT P a c) env := by
  rw [findUpT, bounded_iter]
  refine ⟨hc, fun j => ?_, fun s hs j => ?_, ?_⟩
  · fin_cases j
    · exact ha
    · change Bounded B x (const 0) env
      simp only [bounded_const]; omega
  · have hs' : s < eval c x env := hs
    rw [orbit_findUp hP]
    have hle := optEnc_findUp_le p (eval a x env) s
    fin_cases j
    · change Bounded B x (add (accV 0) (const 1)) _
      simp only [bounded_add, bounded_accV, bounded_const, eval_accV, eval_const]
      exact ⟨show eval a x env + s < B by omega, by omega, show eval a x env + s + 1 < B by omega⟩
    · exact bounded_searchRes (show optEnc (findUp p (eval a x env) s) < B by omega)
        (show eval a x env + s + 1 < B by omega)
        (fun _ => hPb _ (show eval a x env + s < _ by omega))
  · rw [orbit_findUp hP, bounded_accV]
    have hle := optEnc_findUp_le p (eval a x env) (eval c x env)
    change optEnc (findUp p (eval a x env) (eval c x env)) < B
    omega

/-! ### Downward search -/

/-- **Update of the downward search.** The update of `findDownT`: count the index down and
record the first hit (`searchRes`). -/
def findDownStep {n : ℕ} (P : Tm (n + 2)) : Fin 2 → Tm (n + 2) :=
  ![sub (accV 0) (const 1), searchRes P]

/-- **Downward search.** For a predicate term `P` (the index is variable `n`) and a term `b`:
`optEnc (findDown p b)`, testing `b - 1, …, 0`. -/
def findDownT {n : ℕ} (P : Tm (n + 2)) (b : Tm n) : Tm n :=
  Tm.iter 2 b ![sub b (const 1), const 0] (findDownStep P) (accV 1)

theorem findDownStep_apply {n : ℕ} {P : Tm (n + 2)} {p : ℕ → Bool} {env : Fin n → ℕ}
    (hP : ∀ acc : Fin 2 → ℕ, eval P x (Fin.append env acc) = (p (acc 0)).toNat)
    (acc : Fin 2 → ℕ) :
    (fun j => eval (findDownStep P j) x (Fin.append env acc)) =
      ![acc 0 - 1, if acc 1 = 0 then (if p (acc 0) then acc 0 + 1 else 0) else acc 1] := by
  funext j; fin_cases j
  · change eval (sub (accV 0) (const 1)) x (Fin.append env acc) = acc 0 - 1
    simp
  · exact eval_searchRes hP acc

theorem findDown_iterate {n : ℕ} {P : Tm (n + 2)} {p : ℕ → Bool} {env : Fin n → ℕ}
    (hP : ∀ acc : Fin 2 → ℕ, eval P x (Fin.append env acc) = (p (acc 0)).toNat) :
    ∀ b r, ((fun acc j => eval (findDownStep P j) x (Fin.append env acc))^[b] ![b - 1, r]) 1 =
      if r = 0 then optEnc (findDown p b) else r := by
  intro b
  induction b with
  | zero => intro r; by_cases hr : r = 0 <;> simp [findDown, hr]
  | succ b ih =>
    intro r
    rw [Function.iterate_succ_apply, findDownStep_apply hP]
    have e : (![(![b + 1 - 1, r] : Fin 2 → ℕ) 0 - 1,
        if (![b + 1 - 1, r] : Fin 2 → ℕ) 1 = 0 then
          (if p ((![b + 1 - 1, r] : Fin 2 → ℕ) 0) then (![b + 1 - 1, r] : Fin 2 → ℕ) 0 + 1
            else 0)
        else (![b + 1 - 1, r] : Fin 2 → ℕ) 1] : Fin 2 → ℕ) =
        ![b - 1, if r = 0 then (if p b then b + 1 else 0) else r] := by
      funext j; fin_cases j <;> simp
    rw [e, ih]
    cases hpb : p b <;> by_cases hr : r = 0 <;> simp [findDown, hpb, hr]

theorem findDown_iterate_bound {n : ℕ} {P : Tm (n + 2)} {p : ℕ → Bool} {env : Fin n → ℕ}
    (hP : ∀ acc : Fin 2 → ℕ, eval P x (Fin.append env acc) = (p (acc 0)).toNat) :
    ∀ s (acc : Fin 2 → ℕ),
      ((fun acc j => eval (findDownStep P j) x (Fin.append env acc))^[s] acc) 0 = acc 0 - s ∧
      ((fun acc j => eval (findDownStep P j) x (Fin.append env acc))^[s] acc) 1 ≤
        max (acc 1) (acc 0 + 1) := by
  intro s
  induction s with
  | zero => intro acc; simp
  | succ s ih =>
    intro acc
    rw [Function.iterate_succ_apply, findDownStep_apply hP]
    obtain ⟨h1, h2⟩ := ih ![acc 0 - 1,
      if acc 1 = 0 then (if p (acc 0) then acc 0 + 1 else 0) else acc 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    refine ⟨by rw [h1]; omega, le_trans h2 ?_⟩
    split_ifs <;> omega

theorem eval_findDownT {n : ℕ} {P : Tm (n + 2)} {b : Tm n} {p : ℕ → Bool} {env : Fin n → ℕ}
    (hP : ∀ acc : Fin 2 → ℕ, eval P x (Fin.append env acc) = (p (acc 0)).toNat) :
    eval (findDownT P b) x env = optEnc (findDown p (eval b x env)) := by
  rw [findDownT, eval_iter, orbit, init2, eval_accV]
  simp only [eval_sub, eval_const]
  rw [findDown_iterate hP]
  rfl

theorem optEnc_findDown_le (p : ℕ → Bool) (b : ℕ) : optEnc (findDown p b) ≤ b := by
  rcases h : findDown p b with _ | j
  · simp
  · have := (findDown_eq_some_iff.1 h).1; simp; omega

theorem bounded_findDownT {n : ℕ} {P : Tm (n + 2)} {b : Tm n} {p : ℕ → Bool}
    {env : Fin n → ℕ}
    (hP : ∀ acc : Fin 2 → ℕ, eval P x (Fin.append env acc) = (p (acc 0)).toNat)
    (hb : Bounded B x b env) (hB : eval b x env + 1 < B)
    (hPb : ∀ acc : Fin 2 → ℕ, acc 0 < eval b x env → Bounded B x P (Fin.append env acc)) :
    Bounded B x (findDownT P b) env := by
  have hinit : (fun j => eval ((![sub b (const 1), const 0] : Fin 2 → Tm n) j) x env) =
      ![eval b x env - 1, 0] := by
    rw [init2]; simp
  rw [findDownT, bounded_iter]
  refine ⟨hb, fun j => ?_, fun s hs j => ?_, ?_⟩
  · fin_cases j
    · change Bounded B x (sub b (const 1)) env
      simp only [bounded_sub, bounded_const]; exact ⟨hb, by omega⟩
    · change Bounded B x (const 0) env; simp; omega
  · rw [orbit, hinit]
    obtain ⟨h1, h2⟩ := findDown_iterate_bound hP s ![eval b x env - 1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have hs' : s < eval b x env := hs
    fin_cases j
    · change Bounded B x (sub (accV 0) (const 1)) _
      simp only [bounded_sub, bounded_accV, bounded_const]
      exact ⟨by rw [h1]; omega, by omega⟩
    · exact bounded_searchRes (by omega) (by rw [h1]; omega)
        (fun _ => hPb _ (by rw [h1]; omega))
  · rw [bounded_accV, orbit, hinit, findDown_iterate hP]
    have := optEnc_findDown_le p (eval b x env)
    simp only [↓reduceIte]; omega


/-! ### Bounds of branches -/

theorem bounded_ite_of {n : ℕ} {c t e : Tm n} {env : Fin n → ℕ} (hc : Bounded B x c env)
    (ht : eval c x env ≠ 0 → Bounded B x t env) (he : eval c x env = 0 → Bounded B x e env) :
    Bounded B x (Tm.ite c t e) env := by
  rw [bounded_ite]
  refine ⟨hc, ?_⟩
  split_ifs with h
  · exact he h
  · exact ht h

theorem bounded_ite_ltb {n : ℕ} {a b t e : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (hb : Bounded B x b env) (h1 : 1 < B)
    (ht : eval a x env < eval b x env → Bounded B x t env)
    (he : ¬eval a x env < eval b x env → Bounded B x e env) :
    Bounded B x (Tm.ite (ltb a b) t e) env := by
  refine bounded_ite_of (by rw [bounded_ltb]; exact ⟨ha, hb, h1⟩) (fun h => ?_) (fun h => ?_)
  · rw [eval_ltb] at h
    by_cases h' : eval a x env < eval b x env
    · exact ht h'
    · simp [h'] at h
  · rw [eval_ltb] at h
    by_cases h' : eval a x env < eval b x env
    · simp [h'] at h
    · exact he h'

/-! ### Block scans -/

/-- **Stop test of the block scan.** The block scan of `f` stops at index `k` unless
`2 k < |f|`, bit `2 k` of `f` is true and `2 k + 1 < |f|`. -/
def blockStop (x : List Bool) (f : Span) (k : ℕ) : Bool :=
  !(decide (2 * k < f.len) && f.bit x (2 * k) && decide (2 * k + 1 < f.len))

/-- **Result of the block scan at its stop.** At a stop `j` with `2 j < |f|` and bit `2 j` of `f`
false, the payload length `j`; otherwise none. -/
def blockFinish (x : List Bool) (f : Span) : Option ℕ → Option ℕ
  | none => none
  | some j => if 2 * j < f.len ∧ f.bit x (2 * j) = false then some j else none

theorem blockLenAux_eq_findUp (x : List Bool) (f : Span) :
    ∀ fuel k, blockLenAux x f fuel k = blockFinish x f (findUp (blockStop x f) k fuel)
  | 0, _ => rfl
  | fuel + 1, k => by
    have ih := blockLenAux_eq_findUp x f fuel (k + 1)
    have hs : blockStop x f k =
        !(decide (2 * k < f.len) && f.bit x (2 * k) && decide (2 * k + 1 < f.len)) := rfl
    simp only [blockLenAux, findUp, hs]
    by_cases h1 : 2 * k < f.len <;> by_cases h2 : f.bit x (2 * k) = true <;>
      by_cases h3 : 2 * k + 1 < f.len <;> simp [h1, h2, h3, blockFinish, ih]

theorem blockLen?_eq_findUp (x : List Bool) (f : Span) :
    blockLen? x f = blockFinish x f (findUp (blockStop x f) 0 f.len) :=
  blockLenAux_eq_findUp x f f.len 0

theorem optEnc_blockLen?_le (x : List Bool) (f : Span) : optEnc (blockLen? x f) ≤ f.len := by
  rcases h : blockLen? x f with _ | k
  · simp
  · have := blockLen?_lt h; simp; omega

/-- **Twice the scan index.** `2 i` for the index `i` of a scan over a span (variable `3`). -/
def twoAcc : Tm (3 + 2) := add (accV 0) (accV 0)

/-- **The stop test as a term.** `(blockStop x f i).toNat` for the span `f` in variables `0, 1, 2`
and the index `i` in variable `3`. -/
def blockStopT : Tm (3 + 2) :=
  Tm.ite (ltb twoAcc (spanVars 2))
    (Tm.ite (spanBitAt spanVars twoAcc)
      (Tm.ite (ltb (add twoAcc (const 1)) (spanVars 2)) (const 0) (const 1))
      (const 1))
    (const 1)

theorem eval_twoAcc (f : Span) (acc : Fin 2 → ℕ) :
    eval twoAcc x (Fin.append (spanEnv f) acc) = 2 * acc 0 := by
  simp only [twoAcc, eval_add, eval_accV]; omega

theorem eval_blockStopT (f : Span) (acc : Fin 2 → ℕ) :
    eval blockStopT x (Fin.append (spanEnv f) acc) = (blockStop x f (acc 0)).toNat := by
  simp only [blockStopT, eval_ite, eval_ltb, eval_twoAcc, eval_spanBitAt, evalSpan_spanVars,
    eval_spanVars, spanEnv_two, eval_add, eval_const, blockStop]
  by_cases h1 : 2 * acc 0 < f.len <;> by_cases h2 : f.bit x (2 * acc 0) = true <;>
    by_cases h3 : 2 * acc 0 + 1 < f.len <;> simp [h1, h2, h3]

theorem bounded_blockStopT {f : Span} {acc : Fin 2 → ℕ} (hf : f.Fits x) (hd : f.stride < B)
    (hB : 2 * x.length + 3 < B) (hi : acc 0 < f.len) :
    Bounded B x blockStopT (Fin.append (spanEnv f) acc) := by
  have hl := hf.len_le
  have htwo : Bounded B x twoAcc (Fin.append (spanEnv f) acc) := by
    simp only [twoAcc, bounded_add, bounded_accV, eval_accV]
    exact ⟨by omega, by omega, by omega⟩
  have hlen : Bounded B x (spanVars 2 : Tm (3 + 2)) (Fin.append (spanEnv f) acc) := by
    simp only [bounded_spanVars, spanEnv_two]; omega
  have hc0 : Bounded B x (const 0 : Tm (3 + 2)) (Fin.append (spanEnv f) acc) := by
    rw [bounded_const]; omega
  have hc1 : Bounded B x (const 1 : Tm (3 + 2)) (Fin.append (spanEnv f) acc) := by
    rw [bounded_const]; omega
  refine bounded_ite_ltb htwo hlen (by omega) (fun h1 => ?_) (fun _ => hc1)
  rw [eval_twoAcc, eval_spanVars, spanEnv_two] at h1
  refine bounded_ite_of (bounded_spanBitAt (fun j => ?_) htwo ?_ ?_ (by omega) (by omega))
    (fun _ => ?_) (fun _ => hc1)
  · simp only [bounded_spanVars]; exact spanEnv_lt hf hd (by omega) j
  · rw [evalSpan_spanVars]; exact hf
  · rw [evalSpan_spanVars, eval_twoAcc]; exact h1
  · refine bounded_ite_ltb ?_ hlen (by omega) (fun _ => hc0) (fun _ => hc1)
    rw [bounded_add, eval_twoAcc, eval_const]; exact ⟨htwo, hc1, by omega⟩

/-- **Twice the predecessor of the result.** `2 (r - 1)` for the result `r` of the stop search
(variable `3`). -/
def twoPred : Tm (3 + 1) := add (sub (accV 0) (const 1)) (sub (accV 0) (const 1))

/-- **Decoding the scan result.** For the result `optEnc o` of the stop search in variable `3`:
`optEnc (blockFinish x f o)`. -/
def blockDecodeT : Tm (3 + 1) :=
  Tm.ite (accV 0)
    (Tm.ite (ltb twoPred (spanVars 2))
      (Tm.ite (spanBitAt spanVars twoPred) (const 0) (accV 0))
      (const 0))
    (const 0)

theorem eval_twoPred (f : Span) (r : ℕ) :
    eval twoPred x (Fin.append (spanEnv f) fun _ => r) = 2 * (r - 1) := by
  simp only [twoPred, eval_add, eval_sub, eval_accV, eval_const]; omega

theorem eval_blockDecodeT (f : Span) (o : Option ℕ) :
    eval blockDecodeT x (Fin.append (spanEnv f) fun _ => optEnc o) =
      optEnc (blockFinish x f o) := by
  cases o with
  | none => simp [blockDecodeT, blockFinish]
  | some j =>
    simp only [blockDecodeT, eval_ite, eval_ltb, eval_twoPred, eval_spanBitAt, evalSpan_spanVars,
      eval_spanVars, spanEnv_two, eval_accV, eval_const, optEnc_some, blockFinish,
      Nat.add_sub_cancel]
    by_cases h1 : 2 * j < f.len <;> by_cases h2 : f.bit x (2 * j) = true <;> simp [h1, h2]

theorem bounded_blockDecodeT {f : Span} {o : Option ℕ} (hf : f.Fits x) (hd : f.stride < B)
    (hB : 2 * x.length + 3 < B) (ho : optEnc o ≤ f.len) :
    Bounded B x blockDecodeT (Fin.append (spanEnv f) fun _ => optEnc o) := by
  have hl := hf.len_le
  have hrb : Bounded B x (accV 0 : Tm (3 + 1)) (Fin.append (spanEnv f) fun _ => optEnc o) := by
    simp only [bounded_accV]; omega
  have hc0 : Bounded B x (const 0 : Tm (3 + 1)) (Fin.append (spanEnv f) fun _ => optEnc o) := by
    rw [bounded_const]; omega
  have htwo : Bounded B x twoPred (Fin.append (spanEnv f) fun _ => optEnc o) := by
    simp only [twoPred, bounded_add, bounded_sub, bounded_accV, bounded_const, eval_sub,
      eval_accV, eval_const]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  have hlen : Bounded B x (spanVars 2 : Tm (3 + 1)) (Fin.append (spanEnv f) fun _ => optEnc o) := by
    simp only [bounded_spanVars, spanEnv_two]; omega
  refine bounded_ite_of hrb (fun _ => ?_) (fun _ => hc0)
  refine bounded_ite_ltb htwo hlen (by omega) (fun h1 => ?_) (fun _ => hc0)
  rw [eval_twoPred, eval_spanVars, spanEnv_two] at h1
  refine bounded_ite_of (bounded_spanBitAt (fun j => ?_) htwo ?_ ?_ (by omega) (by omega))
    (fun _ => hc0) (fun _ => hrb)
  · simp only [bounded_spanVars]; exact spanEnv_lt hf hd (by omega) j
  · rw [evalSpan_spanVars]; exact hf
  · rw [evalSpan_spanVars, eval_twoPred]; exact h1

/-- **The block scan as a term.** For the span in variables `0, 1, 2`: `optEnc` of the payload
length of the self-delimiting block at its front (`blockLen?`). -/
def blockLenT : Tm 3 := letT (findUpT blockStopT (const 0) (var 2)) blockDecodeT

theorem eval_blockLenT (f : Span) : eval blockLenT x (spanEnv f) = optEnc (blockLen? x f) := by
  rw [blockLenT, eval_letT, eval_findUpT (p := blockStop x f) (eval_blockStopT f)]
  simp only [eval_const, eval_var, spanEnv_two]
  rw [eval_blockDecodeT, blockLen?_eq_findUp]

theorem bounded_blockLenT {f : Span} (hf : f.Fits x) (hd : f.stride < B)
    (hB : 2 * x.length + 3 < B) : Bounded B x blockLenT (spanEnv f) := by
  have hl := hf.len_le
  refine bounded_letT
    (bounded_findUpT (p := blockStop x f) (eval_blockStopT f) ?_ ?_ ?_ ?_) ?_
  · rw [bounded_const]; omega
  · rw [bounded_var, spanEnv_two]; omega
  · simp only [eval_const, eval_var, spanEnv_two]; omega
  · intro acc hacc
    simp only [eval_const, eval_var, spanEnv_two, Nat.zero_add] at hacc
    exact bounded_blockStopT hf hd hB hacc
  · rw [eval_findUpT (p := blockStop x f) (eval_blockStopT f)]
    simp only [eval_const, eval_var, spanEnv_two]
    exact bounded_blockDecodeT hf hd hB
      (by have := optEnc_findUp_le (blockStop x f) 0 f.len; omega)

/-- **Block scans of spans of terms.** -/
def blockLenAt {n : ℕ} (f : Fin 3 → Tm n) : Tm n := app blockLenT f

theorem eval_blockLenAt {n : ℕ} (f : Fin 3 → Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (blockLenAt f) x env = optEnc (blockLen? x (evalSpan f x env)) := by
  rw [blockLenAt, eval_app, fun_eval_eq_spanEnv, eval_blockLenT]

theorem bounded_blockLenAt {n : ℕ} {f : Fin 3 → Tm n} {env : Fin n → ℕ}
    (hf : ∀ j, Bounded B x (f j) env) (hfit : (evalSpan f x env).Fits x)
    (hd : (evalSpan f x env).stride < B) (hB : 2 * x.length + 3 < B) :
    Bounded B x (blockLenAt f) env := by
  rw [blockLenAt, bounded_app, fun_eval_eq_spanEnv]
  exact ⟨by omega, hf, bounded_blockLenT hfit hd hB⟩

/-! ### Payload and rest -/

/-- **The payload as terms.** The start, stride and length of `payload x f` for the span `f` in
variables `0, 1, 2`. -/
def payloadT : Fin 3 → Tm 3 :=
  ![Tm.ite blockLenT (add (var 0) (var 1)) (var 0), add (var 1) (var 1), sub blockLenT (const 1)]

/-- **Offset of the rest.** `2 k + 1` for the payload length `k` of the block at the front of the
span in variables `0, 1, 2` (`0` when the scan fails). -/
def restOffT : Tm 3 := sub (add blockLenT blockLenT) (const 1)

/-- **The rest as terms.** The start, stride and length of `rest x f` for the span `f` in
variables `0, 1, 2`. -/
def restT : Fin 3 → Tm 3 :=
  ![add (var 0) (mulAt (var 1) restOffT), var 1, Tm.ite blockLenT (sub (var 2) restOffT) (const 0)]

theorem evalSpan_payloadT (f : Span) : evalSpan payloadT x (spanEnv f) = payload x f := by
  have h := eval_blockLenT (x := x) f
  unfold payload
  rcases hb : blockLen? x f with _ | k
  · rw [hb] at h
    apply Span.ext <;> simp [evalSpan, payloadT, h, Span.sub]
    omega
  · rw [hb] at h
    apply Span.ext <;> simp [evalSpan, payloadT, h, Span.sub]
    omega

theorem eval_restOffT (f : Span) :
    eval restOffT x (spanEnv f) = 2 * optEnc (blockLen? x f) - 1 := by
  simp only [restOffT, eval_sub, eval_add, eval_blockLenT, eval_const]; omega

theorem evalSpan_restT (f : Span) : evalSpan restT x (spanEnv f) = rest x f := by
  have h := eval_blockLenT (x := x) f
  have ho := eval_restOffT (x := x) f
  unfold rest
  rcases hb : blockLen? x f with _ | k
  · rw [hb] at h ho
    apply Span.ext <;> simp [evalSpan, restT, h, ho, Span.sub]
  · rw [hb] at h ho
    have e : 2 * optEnc (some k) - 1 = 2 * k + 1 := by simp; omega
    rw [e] at ho
    apply Span.ext <;> simp [evalSpan, restT, h, ho, Span.sub]

theorem eval_payloadT_apply (f : Span) (i : Fin 3) :
    eval (payloadT i) x (spanEnv f) = spanEnv (payload x f) i := by
  rw [← evalSpan_payloadT f, ← fun_eval_eq_spanEnv]

theorem eval_restT_apply (f : Span) (i : Fin 3) :
    eval (restT i) x (spanEnv f) = spanEnv (rest x f) i := by
  rw [← evalSpan_restT f, ← fun_eval_eq_spanEnv]

theorem bounded_payloadT {f : Span} (hf : f.Fits x) (hd : 2 * f.stride < B)
    (hB : 2 * x.length + 3 < B) (j : Fin 3) : Bounded B x (payloadT j) (spanEnv f) := by
  have hbl := bounded_blockLenT hf (by omega : f.stride < B) hB
  have hl := hf.len_le
  have hs := hf.start_le
  fin_cases j
  · change Bounded B x (Tm.ite blockLenT (add (var 0) (var 1)) (var 0)) (spanEnv f)
    refine bounded_ite_of hbl (fun _ => ?_) (fun _ => ?_)
    · simp only [bounded_add, bounded_var, eval_var, spanEnv_zero, spanEnv_one]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [bounded_var, spanEnv_zero]; omega
  · change Bounded B x (add (var 1) (var 1)) (spanEnv f)
    simp only [bounded_add, bounded_var, eval_var, spanEnv_one]
    exact ⟨by omega, by omega, by omega⟩
  · change Bounded B x (sub blockLenT (const 1)) (spanEnv f)
    simp only [bounded_sub, bounded_const]
    exact ⟨hbl, by omega⟩

theorem bounded_restT {f : Span} (hf : f.Fits x) (hd : 2 * f.stride < B)
    (hB : 2 * x.length + 3 < B) (j : Fin 3) : Bounded B x (restT j) (spanEnv f) := by
  have hbl := bounded_blockLenT hf (by omega : f.stride < B) hB
  have hble : eval blockLenT x (spanEnv f) ≤ f.len := by
    rw [eval_blockLenT]; exact optEnc_blockLen?_le x f
  have hl := hf.len_le
  have hs := hf.start_le
  have hstop := hf.stop_le
  simp only [Span.stop] at hstop
  have hoff : eval restOffT x (spanEnv f) ≤ f.len := by
    rw [eval_restOffT]
    rcases hb : blockLen? x f with _ | k
    · simp
    · have := blockLen?_lt hb; simp; omega
  have hoffb : Bounded B x restOffT (spanEnv f) := by
    simp only [restOffT, bounded_sub, bounded_add, bounded_const]
    exact ⟨⟨hbl, hbl, by omega⟩, by omega⟩
  have hmul : f.stride * eval restOffT x (spanEnv f) ≤ f.stride * f.len :=
    Nat.mul_le_mul_left _ hoff
  fin_cases j
  · change Bounded B x (add (var 0) (mulAt (var 1) restOffT)) (spanEnv f)
    simp only [bounded_add, bounded_var, eval_var, eval_mulAt, spanEnv_zero, spanEnv_one]
    refine ⟨by omega, bounded_mulAt ?_ hoffb ?_, by omega⟩
    · simp only [bounded_var, spanEnv_one]; omega
    · simp only [eval_var, spanEnv_one]; omega
  · change Bounded B x (var 1) (spanEnv f)
    simp only [bounded_var, spanEnv_one]; omega
  · change Bounded B x (Tm.ite blockLenT (sub (var 2) restOffT) (const 0)) (spanEnv f)
    refine bounded_ite_of hbl (fun _ => ?_) (fun _ => ?_)
    · simp only [bounded_sub, bounded_var, spanEnv_two]; exact ⟨by omega, hoffb⟩
    · simp only [bounded_const]; omega

theorem evalSpan_mapSpan_payloadT {n : ℕ} (f : Fin 3 → Tm n) (x : List Bool)
    (env : Fin n → ℕ) :
    evalSpan (mapSpan payloadT f) x env = payload x (evalSpan f x env) := by
  rw [evalSpan_mapSpan, evalSpan_payloadT]

theorem evalSpan_mapSpan_restT {n : ℕ} (f : Fin 3 → Tm n) (x : List Bool) (env : Fin n → ℕ) :
    evalSpan (mapSpan restT f) x env = rest x (evalSpan f x env) := by
  rw [evalSpan_mapSpan, evalSpan_restT]

theorem bounded_mapSpan_payloadT {n : ℕ} {f : Fin 3 → Tm n} {env : Fin n → ℕ}
    (hf : ∀ j, Bounded B x (f j) env) (hfit : (evalSpan f x env).Fits x)
    (hd : 2 * (evalSpan f x env).stride < B) (hB : 2 * x.length + 3 < B) (j : Fin 3) :
    Bounded B x (mapSpan payloadT f j) env :=
  bounded_mapSpan (by omega) hf (bounded_payloadT hfit hd hB) j

theorem bounded_mapSpan_restT {n : ℕ} {f : Fin 3 → Tm n} {env : Fin n → ℕ}
    (hf : ∀ j, Bounded B x (f j) env) (hfit : (evalSpan f x env).Fits x)
    (hd : 2 * (evalSpan f x env).stride < B) (hB : 2 * x.length + 3 < B) (j : Fin 3) :
    Bounded B x (mapSpan restT f j) env :=
  bounded_mapSpan (by omega) hf (bounded_restT hfit hd hB) j

/-! ### Block remainders -/

/-- **Update of the block remainders.** The update of `blocksFromT`: replace the span in the
accumulators by its rest. -/
def restStep {n : ℕ} : Fin 3 → Tm (n + 3) := mapSpan restT fun j => accV j

/-- **Block remainders as terms.** The span left of `g` after `j` self-delimiting blocks
(`blocksFrom`), by `j` rounds of `rest`. -/
def blocksFromT {n : ℕ} (g : Fin 3 → Tm n) (j : Tm n) : Fin 3 → Tm n :=
  fun i => Tm.iter 3 j g restStep (accV i)

theorem restStep_apply {n : ℕ} (env : Fin n → ℕ) (f : Span) :
    (fun i => eval (restStep i) x (Fin.append env (spanEnv f))) = spanEnv (rest x f) := by
  funext i
  change eval (app (restT i) fun j => accV j) x (Fin.append env (spanEnv f)) = _
  rw [eval_app]
  simp only [eval_accV]
  exact eval_restT_apply f i

theorem orbit_restStep {n : ℕ} (g : Fin 3 → Tm n) (env : Fin n → ℕ) :
    ∀ s, orbit g restStep x env s = spanEnv (blocksFrom x (evalSpan g x env) s)
  | 0 => by rw [orbit_zero]; exact fun_eval_eq_spanEnv g x env
  | s + 1 => by rw [orbit_succ, orbit_restStep g env s]; exact restStep_apply env _

theorem evalSpan_blocksFromT {n : ℕ} (g : Fin 3 → Tm n) (j : Tm n) (x : List Bool)
    (env : Fin n → ℕ) :
    evalSpan (blocksFromT g j) x env = blocksFrom x (evalSpan g x env) (eval j x env) := by
  have h : ∀ i, eval (blocksFromT g j i) x env =
      spanEnv (blocksFrom x (evalSpan g x env) (eval j x env)) i := by
    intro i
    change eval (Tm.iter 3 j g restStep (accV i)) x env = _
    rw [eval_iter, orbit_restStep, eval_accV]
  exact Span.ext (h 0) (h 1) (h 2)

theorem stride_blocksFrom (x : List Bool) (g : Span) :
    ∀ j, (blocksFrom x g j).stride = g.stride
  | 0 => rfl
  | j + 1 => by rw [blocksFrom, stride_rest, stride_blocksFrom x g j]

theorem bounded_blocksFromT {n : ℕ} {g : Fin 3 → Tm n} {j : Tm n} {env : Fin n → ℕ}
    (hg : ∀ i, Bounded B x (g i) env) (hj : Bounded B x j env)
    (hfit : (evalSpan g x env).Fits x) (hd : 2 * (evalSpan g x env).stride < B)
    (hB : 2 * x.length + 3 < B) (i : Fin 3) : Bounded B x (blocksFromT g j i) env := by
  have hF : ∀ s, (blocksFrom x (evalSpan g x env) s).Fits x := hfit.fits_blocksFrom
  have hS := stride_blocksFrom x (evalSpan g x env)
  change Bounded B x (Tm.iter 3 j g restStep (accV i)) env
  rw [bounded_iter]
  refine ⟨hj, hg, fun s _ k => ?_, ?_⟩
  · rw [orbit_restStep]
    change Bounded B x (app (restT k) fun j => accV j) _
    rw [bounded_app]
    refine ⟨by omega, fun l => ?_, ?_⟩
    · rw [bounded_accV]; exact spanEnv_lt (hF s) (by rw [hS]; omega) (by omega) l
    · simp only [eval_accV]
      exact bounded_restT (hF s) (by rw [hS]; omega) hB k
  · rw [orbit_restStep, bounded_accV]
    exact spanEnv_lt (hF _) (by rw [hS]; omega) (by omega) i

/-! ### The layout of an instance -/

/-- **The whole input as a span of terms.** -/
def wholeT {n : ℕ} : Fin 3 → Tm n := ![const 0, const 1, Tm.len]

/-- **The span after the vertex count, as terms.** -/
def afterVertexCountT {n : ℕ} : Fin 3 → Tm n := mapSpan restT wholeT

/-- **The span after the edge list, as terms.** -/
def afterEdgesT {n : ℕ} : Fin 3 → Tm n := mapSpan restT afterVertexCountT

/-- **The vertex count span, as terms.** -/
def vertexCountSpanT {n : ℕ} : Fin 3 → Tm n := mapSpan payloadT wholeT

/-- **The edge list span, as terms.** -/
def edgesSpanT {n : ℕ} : Fin 3 → Tm n := mapSpan payloadT afterVertexCountT

/-- **The source span, as terms.** -/
def sourceSpanT {n : ℕ} : Fin 3 → Tm n := mapSpan payloadT afterEdgesT

/-- **The target span, as terms.** -/
def targetSpanT {n : ℕ} : Fin 3 → Tm n := mapSpan restT afterEdgesT

/-- **The edge remainder before edge `j`, as terms.** -/
def edgeRestT {n : ℕ} (j : Tm n) : Fin 3 → Tm n := blocksFromT edgesSpanT j

/-- **The block of edge `j`, as terms.** -/
def edgeBlockT {n : ℕ} (j : Tm n) : Fin 3 → Tm n := mapSpan payloadT (edgeRestT j)

/-- **The endpoint spans of edge `j`, as terms.** The second endpoint when `side` is nonzero,
the first when it is `0`. -/
def endpointT {n : ℕ} (j side : Tm n) : Fin 3 → Tm n :=
  fun i => Tm.ite side (mapSpan restT (edgeBlockT j) i) (mapSpan payloadT (edgeBlockT j) i)

section Layout

variable {n : ℕ} (x) (env : Fin n → ℕ)

@[simp] theorem evalSpan_wholeT : evalSpan (wholeT : Fin 3 → Tm n) x env = Span.whole x := rfl

@[simp] theorem evalSpan_afterVertexCountT :
    evalSpan (afterVertexCountT : Fin 3 → Tm n) x env = afterVertexCount x := by
  simp only [afterVertexCountT, evalSpan_mapSpan_restT, evalSpan_wholeT, afterVertexCount]

@[simp] theorem evalSpan_afterEdgesT :
    evalSpan (afterEdgesT : Fin 3 → Tm n) x env = afterEdges x := by
  simp only [afterEdgesT, evalSpan_mapSpan_restT, evalSpan_afterVertexCountT, afterEdges]

@[simp] theorem evalSpan_vertexCountSpanT :
    evalSpan (vertexCountSpanT : Fin 3 → Tm n) x env = vertexCountSpan x := by
  simp only [vertexCountSpanT, evalSpan_mapSpan_payloadT, evalSpan_wholeT, vertexCountSpan]

@[simp] theorem evalSpan_edgesSpanT :
    evalSpan (edgesSpanT : Fin 3 → Tm n) x env = edgesSpan x := by
  simp only [edgesSpanT, evalSpan_mapSpan_payloadT, evalSpan_afterVertexCountT, edgesSpan]

@[simp] theorem evalSpan_sourceSpanT :
    evalSpan (sourceSpanT : Fin 3 → Tm n) x env = sourceSpan x := by
  simp only [sourceSpanT, evalSpan_mapSpan_payloadT, evalSpan_afterEdgesT, sourceSpan]

@[simp] theorem evalSpan_targetSpanT :
    evalSpan (targetSpanT : Fin 3 → Tm n) x env = targetSpan x := by
  simp only [targetSpanT, evalSpan_mapSpan_restT, evalSpan_afterEdgesT, targetSpan]

@[simp] theorem evalSpan_edgeRestT (j : Tm n) :
    evalSpan (edgeRestT j) x env = edgeRest x (eval j x env) := by
  simp only [edgeRestT, evalSpan_blocksFromT, evalSpan_edgesSpanT, edgeRest]

@[simp] theorem evalSpan_edgeBlockT (j : Tm n) :
    evalSpan (edgeBlockT j) x env = edgeBlock x (eval j x env) := by
  simp only [edgeBlockT, evalSpan_mapSpan_payloadT, evalSpan_edgeRestT, edgeBlock]

theorem evalSpan_endpointT (j side : Tm n) :
    evalSpan (endpointT j side) x env =
      endpointSpan x (eval j x env) (decide (eval side x env ≠ 0)) := by
  by_cases h : eval side x env = 0
  · have e : evalSpan (endpointT j side) x env =
        evalSpan (mapSpan payloadT (edgeBlockT j)) x env := by
      simp only [evalSpan, endpointT, eval_ite, h, ↓reduceIte]
    rw [e, evalSpan_mapSpan_payloadT, evalSpan_edgeBlockT]
    simp [endpointSpan, h]
  · have e : evalSpan (endpointT j side) x env =
        evalSpan (mapSpan restT (edgeBlockT j)) x env := by
      simp only [evalSpan, endpointT, eval_ite, h, ↓reduceIte]
    rw [e, evalSpan_mapSpan_restT, evalSpan_edgeBlockT]
    simp [endpointSpan, h]

end Layout

theorem stride_afterVertexCount (x : List Bool) : (afterVertexCount x).stride = 1 := by
  rw [afterVertexCount, stride_rest]; rfl

theorem stride_afterEdges (x : List Bool) : (afterEdges x).stride = 1 := by
  rw [afterEdges, stride_rest, stride_afterVertexCount]

section LayoutBounds

variable {n : ℕ} {env : Fin n → ℕ} (hB : 32 * (x.length + 1) ≤ B)
include hB

theorem bounded_wholeT (i : Fin 3) : Bounded B x ((wholeT : Fin 3 → Tm n) i) env := by
  fin_cases i <;> simp [wholeT] <;> omega

theorem bounded_afterVertexCountT (i : Fin 3) :
    Bounded B x ((afterVertexCountT : Fin 3 → Tm n) i) env :=
  bounded_mapSpan_restT (bounded_wholeT hB)
    (by rw [evalSpan_wholeT]; exact Span.fits_whole x)
    (by rw [evalSpan_wholeT]; change 2 * 1 < B; omega) (by omega) i

theorem bounded_afterEdgesT (i : Fin 3) :
    Bounded B x ((afterEdgesT : Fin 3 → Tm n) i) env :=
  bounded_mapSpan_restT (bounded_afterVertexCountT hB)
    (by rw [evalSpan_afterVertexCountT]; exact fits_afterVertexCount x)
    (by rw [evalSpan_afterVertexCountT, stride_afterVertexCount]; omega) (by omega) i

theorem bounded_vertexCountSpanT (i : Fin 3) :
    Bounded B x ((vertexCountSpanT : Fin 3 → Tm n) i) env :=
  bounded_mapSpan_payloadT (bounded_wholeT hB)
    (by rw [evalSpan_wholeT]; exact Span.fits_whole x)
    (by rw [evalSpan_wholeT]; change 2 * 1 < B; omega) (by omega) i

theorem bounded_edgesSpanT (i : Fin 3) : Bounded B x ((edgesSpanT : Fin 3 → Tm n) i) env :=
  bounded_mapSpan_payloadT (bounded_afterVertexCountT hB)
    (by rw [evalSpan_afterVertexCountT]; exact fits_afterVertexCount x)
    (by rw [evalSpan_afterVertexCountT, stride_afterVertexCount]; omega) (by omega) i

theorem bounded_sourceSpanT (i : Fin 3) : Bounded B x ((sourceSpanT : Fin 3 → Tm n) i) env :=
  bounded_mapSpan_payloadT (bounded_afterEdgesT hB)
    (by rw [evalSpan_afterEdgesT]; exact fits_afterEdges x)
    (by rw [evalSpan_afterEdgesT, stride_afterEdges]; omega) (by omega) i

theorem bounded_targetSpanT (i : Fin 3) : Bounded B x ((targetSpanT : Fin 3 → Tm n) i) env :=
  bounded_mapSpan_restT (bounded_afterEdgesT hB)
    (by rw [evalSpan_afterEdgesT]; exact fits_afterEdges x)
    (by rw [evalSpan_afterEdgesT, stride_afterEdges]; omega) (by omega) i

theorem bounded_edgeRestT {j : Tm n} (hj : Bounded B x j env) (i : Fin 3) :
    Bounded B x (edgeRestT j i) env :=
  bounded_blocksFromT (bounded_edgesSpanT hB) hj
    (by rw [evalSpan_edgesSpanT]; exact fits_edgesSpan x)
    (by rw [evalSpan_edgesSpanT, stride_edgesSpan]; omega) (by omega) i

theorem bounded_edgeBlockT {j : Tm n} (hj : Bounded B x j env) (i : Fin 3) :
    Bounded B x (edgeBlockT j i) env :=
  bounded_mapSpan_payloadT (bounded_edgeRestT hB hj)
    (by rw [evalSpan_edgeRestT]; exact fits_edgeRest x _)
    (by rw [evalSpan_edgeRestT, stride_edgeRest]; omega) (by omega) i

theorem bounded_endpointT {j side : Tm n} (hj : Bounded B x j env)
    (hs : Bounded B x side env) (i : Fin 3) : Bounded B x (endpointT j side i) env := by
  have hfit : (evalSpan (edgeBlockT j) x env).Fits x := by
    rw [evalSpan_edgeBlockT]; exact fits_edgeBlock x _
  have hd : 2 * (evalSpan (edgeBlockT j) x env).stride < B := by
    rw [evalSpan_edgeBlockT, stride_edgeBlock]; omega
  exact bounded_ite_of hs
    (fun _ => bounded_mapSpan_restT (bounded_edgeBlockT hB hj) hfit hd (by omega) i)
    (fun _ => bounded_mapSpan_payloadT (bounded_edgeBlockT hB hj) hfit hd (by omega) i)

end LayoutBounds

end Cslib.Complexity.USTCON.Program
