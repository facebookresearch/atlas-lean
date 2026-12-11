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
instance encoding (`Cslib.Complexity.USTCON.Input`): spans, block scans, block remainders, the
edge count, well-formedness and the bitwise comparisons of numerals. They only read the input
bit by bit and compare spans; they never decode a number.

A span is handled as three terms (start, stride, length), `Fin 3 → Tm n`; `evalSpan` reads
them back as a `Span`. Searches are the loops `findUpT` and `findDownT`, which compute
`findUp` and `findDown` of a predicate given as a term.

## Main definitions

* `findUpT`, `findDownT`, `blockLenT`, `payloadT`, `restT`, `blocksFromT`.
* Layout spans `vertexCountSpanT`, `edgesSpanT`, `sourceSpanT`, `targetSpanT`, `edgeRestT`,
  `edgeBlockT`, `endpointT`.
* `fieldEqAt`, `fieldLtAt`: the comparisons `fieldEq` and `fieldLt` of two spans.
* `wellFormedT`, `edgeCountT`, `srcLtT`, `tgtLtT`, `srcEqTgtT`.

## Main results

* `eval_wellFormedT`, `eval_edgeCountT`, `eval_srcLtT`, `eval_tgtLtT`, `eval_srcEqTgtT`, and
  their `bounded_*` lemmas under `32 * (x.length + 1) ≤ B`.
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

theorem span_ext {f g : Span} (h1 : f.start = g.start) (h2 : f.stride = g.stride)
    (h3 : f.len = g.len) : f = g := by
  cases f; cases g; simp only at h1 h2 h3; subst h1 h2 h3; rfl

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

/-- The result update of the search loops: keep a hit, or record `i + 1` when the predicate
holds at the current index `i`. -/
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

/-- The update of `findUpT`: count up and record the first hit. -/
def findUpStep {n : ℕ} (P : Tm (n + 2)) : Fin 2 → Tm (n + 2) :=
  ![add (accV 0) (const 1), searchRes P]

/-- **Upward search.** For a predicate term `P` (the index is variable `n`, variable `n + 1` is
unused) and terms `a`, `c`: `optEnc (findUp p a c)` where `p` is the predicate `P` computes. -/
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

theorem findUp_eq_none_iff {p : ℕ → Bool} {a c : ℕ} :
    findUp p a c = none ↔ ∀ i, a ≤ i → i < a + c → p i = false := by
  constructor
  · intro h i h1 h2
    by_contra hp
    obtain ⟨j, hj, -⟩ := exists_findUp_eq_some (p := p) (by simpa using hp) h1 h2
    rw [h] at hj; cases hj
  · intro h
    rcases hf : findUp p a c with _ | j
    · rfl
    · obtain ⟨h1, h2, h3, -⟩ := findUp_eq_some_iff.1 hf
      have := h j h1 h2
      simp [h3] at this

/-! ### Downward search -/

/-- The update of `findDownT`: count down and record the first hit. -/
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
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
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
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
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

/-- Twice the index of a scan over a span. -/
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

/-- Twice the predecessor of the found index. -/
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
  refine bounded_letT (bounded_findUpT (p := blockStop x f) (eval_blockStopT f) ?_ ?_ ?_ ?_) ?_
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

/-- Twice the payload length plus one (`0` when the scan fails). -/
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
    apply span_ext <;> simp [evalSpan, payloadT, h, Span.sub] <;> omega
  · rw [hb] at h
    apply span_ext <;> simp [evalSpan, payloadT, h, Span.sub] <;> omega

theorem eval_restOffT (f : Span) :
    eval restOffT x (spanEnv f) = 2 * optEnc (blockLen? x f) - 1 := by
  simp only [restOffT, eval_sub, eval_add, eval_blockLenT, eval_const]; omega

theorem evalSpan_restT (f : Span) : evalSpan restT x (spanEnv f) = rest x f := by
  have h := eval_blockLenT (x := x) f
  have ho := eval_restOffT (x := x) f
  unfold rest
  rcases hb : blockLen? x f with _ | k
  · rw [hb] at h ho
    apply span_ext <;> simp [evalSpan, restT, h, ho, Span.sub]
  · rw [hb] at h ho
    have e : 2 * optEnc (some k) - 1 = 2 * k + 1 := by simp; omega
    rw [e] at ho
    apply span_ext <;> simp [evalSpan, restT, h, ho, Span.sub]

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

/-- The update of `blocksFromT`: replace the span by its rest. -/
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
  exact span_ext (h 0) (h 1) (h 2)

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

theorem stride_edgeRest' (x : List Bool) (j : ℕ) : (edgeRest x j).stride = 2 := by
  rw [edgeRest, stride_blocksFrom, stride_edgesSpan]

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
    (by rw [evalSpan_edgeRestT, stride_edgeRest']; omega) (by omega) i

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

/-! ### Comparing numerals -/

/-- The span in the three variables of a `Tm 3`. -/
def spanV3 : Fin 3 → Tm 3 := fun j => var j

theorem evalSpan_spanV3 (f : Span) : evalSpan spanV3 x (spanEnv f) = f := rfl

/-- **Canonical length as a term.** `canonLen x f` for the span `f` in variables `0, 1, 2`. -/
def canonLenT : Tm 3 :=
  Tm.ite (var 2)
    (Tm.ite (spanBitAt spanV3 (sub (var 2) (const 1))) (var 2) (add (var 2) (const 1)))
    (const 0)

theorem eval_canonLenT (f : Span) : eval canonLenT x (spanEnv f) = canonLen x f := by
  simp only [canonLenT, eval_ite, eval_var, spanEnv_two, eval_spanBitAt, evalSpan_spanV3,
    eval_sub, eval_const, eval_add, canonLen]
  by_cases h1 : f.len = 0 <;> by_cases h2 : f.bit x (f.len - 1) = true <;> simp [h1, h2]

theorem canonLen_le (x : List Bool) (f : Span) : canonLen x f ≤ f.len + 1 := by
  unfold canonLen; split_ifs <;> omega

theorem bounded_canonLenT {f : Span} (hf : f.Fits x) (hd : f.stride < B)
    (hB : 2 * x.length + 3 < B) : Bounded B x canonLenT (spanEnv f) := by
  have hl := hf.len_le
  have hlen : Bounded B x (var 2 : Tm 3) (spanEnv f) := by rw [bounded_var, spanEnv_two]; omega
  refine bounded_ite_of hlen (fun h0 => ?_) (fun _ => by rw [bounded_const]; omega)
  rw [eval_var, spanEnv_two] at h0
  have hsub : Bounded B x (sub (var 2) (const 1) : Tm 3) (spanEnv f) := by
    rw [bounded_sub, bounded_const]; exact ⟨hlen, by omega⟩
  refine bounded_ite_of (bounded_spanBitAt (fun j => ?_) hsub ?_ ?_ (by omega) (by omega))
    (fun _ => hlen) (fun _ => ?_)
  · change Bounded B x (var j) (spanEnv f)
    rw [bounded_var]; exact spanEnv_lt hf hd (by omega) j
  · rw [evalSpan_spanV3]; exact hf
  · rw [evalSpan_spanV3, eval_sub, eval_var, eval_const, spanEnv_two]; omega
  · rw [bounded_add, bounded_const, eval_var, eval_const, spanEnv_two]
    exact ⟨hlen, by omega, by omega⟩

/-- **Canonical length of a span of terms.** -/
def canonLenAt {n : ℕ} (f : Fin 3 → Tm n) : Tm n := app canonLenT f

theorem eval_canonLenAt {n : ℕ} (f : Fin 3 → Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (canonLenAt f) x env = canonLen x (evalSpan f x env) := by
  rw [canonLenAt, eval_app, fun_eval_eq_spanEnv, eval_canonLenT]

theorem bounded_canonLenAt {n : ℕ} {f : Fin 3 → Tm n} {env : Fin n → ℕ}
    (hf : ∀ j, Bounded B x (f j) env) (hfit : (evalSpan f x env).Fits x)
    (hd : (evalSpan f x env).stride < B) (hB : 2 * x.length + 3 < B) :
    Bounded B x (canonLenAt f) env := by
  rw [canonLenAt, bounded_app, fun_eval_eq_spanEnv]
  exact ⟨by omega, hf, bounded_canonLenT hfit hd hB⟩

/-- **Canonical bit of a span of terms.** Bit `k` of the span `f` for `k < |f|`, else `1`. -/
def canonBitAt {n : ℕ} (f : Fin 3 → Tm n) (k : Tm n) : Tm n :=
  Tm.ite (ltb k (f 2)) (spanBitAt f k) (const 1)

theorem eval_canonBitAt {n : ℕ} (f : Fin 3 → Tm n) (k : Tm n) (x : List Bool)
    (env : Fin n → ℕ) :
    eval (canonBitAt f k) x env = (canonBit x (evalSpan f x env) (eval k x env)).toNat := by
  simp only [canonBitAt, eval_ite, eval_ltb, eval_spanBitAt, eval_const, canonBit]
  by_cases h : eval k x env < eval (f 2) x env
  · have h' : eval k x env < (evalSpan f x env).len := h
    simp [h, h']
  · have h' : ¬eval k x env < (evalSpan f x env).len := h
    simp [h, h']

theorem bounded_canonBitAt {n : ℕ} {f : Fin 3 → Tm n} {k : Tm n} {env : Fin n → ℕ}
    (hf : ∀ j, Bounded B x (f j) env) (hk : Bounded B x k env)
    (hfit : (evalSpan f x env).Fits x) (hB : x.length < B) (h2 : 2 < B) :
    Bounded B x (canonBitAt f k) env :=
  bounded_ite_ltb hk (hf 2) (by omega) (fun h => bounded_spanBitAt hf hk hfit h hB h2)
    (fun _ => by rw [bounded_const]; omega)

theorem bitsEqBelow_iff_forall (r s : ℕ → Bool) :
    ∀ k, bitsEqBelow r s k = true ↔ ∀ i < k, r i = s i
  | 0 => by simp [bitsEqBelow]
  | k + 1 => by
    rw [bitsEqBelow, Bool.and_eq_true, beq_iff_eq, bitsEqBelow_iff_forall r s k]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h2 i hi
      · exact h1
    · intro h
      exact ⟨h k (by omega), fun i hi => h i (by omega)⟩

theorem bitsEqBelow_eq_findUp (r s : ℕ → Bool) (k : ℕ) :
    bitsEqBelow r s k = decide (findUp (fun i => r i != s i) 0 k = none) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, findUp_eq_none_iff, bitsEqBelow_iff_forall]
  simp

/-- **Result of the comparison scan.** At the top differing index `i`, the bit `s i`. -/
def ltFinish (s : ℕ → Bool) : Option ℕ → Bool
  | none => false
  | some i => s i

theorem bitsLtBelow_eq_findDown (r s : ℕ → Bool) :
    ∀ k, bitsLtBelow r s k = ltFinish s (findDown (fun i => r i != s i) k)
  | 0 => rfl
  | k + 1 => by
    simp only [bitsLtBelow, findDown]
    rw [bitsLtBelow_eq_findDown r s k]
    by_cases h : r k = s k <;> simp [h, ltFinish]

/-- **Two spans as an environment.** -/
def pairEnv (f g : Span) : Fin (3 + 3) → ℕ := Fin.append (spanEnv f) (spanEnv g)

/-- The first span of a comparison body, in variables `0, 1, 2`. -/
def fV0 : Fin 3 → Tm (3 + 3) := fun j => var (Fin.castAdd 3 j)

/-- The second span of a comparison body, in variables `3, 4, 5`. -/
def gV0 : Fin 3 → Tm (3 + 3) := fun j => var (Fin.natAdd 3 j)

/-- The first span of a comparison loop body. -/
def fV {m : ℕ} : Fin 3 → Tm (3 + 3 + m) := fun j => var (Fin.castAdd m (Fin.castAdd 3 j))

/-- The second span of a comparison loop body. -/
def gV {m : ℕ} : Fin 3 → Tm (3 + 3 + m) := fun j => var (Fin.castAdd m (Fin.natAdd 3 j))

theorem evalSpan_fV0 (f g : Span) : evalSpan fV0 x (pairEnv f g) = f := by
  apply span_ext <;> simp only [evalSpan, fV0, eval_var, pairEnv, Fin.append_left, spanEnv_zero, spanEnv_one, spanEnv_two]

theorem evalSpan_gV0 (f g : Span) : evalSpan gV0 x (pairEnv f g) = g := by
  apply span_ext <;> simp only [evalSpan, gV0, eval_var, pairEnv, Fin.append_right, spanEnv_zero, spanEnv_one, spanEnv_two]

theorem evalSpan_fV {m : ℕ} (f g : Span) (acc : Fin m → ℕ) :
    evalSpan fV x (Fin.append (pairEnv f g) acc) = f := by
  apply span_ext <;> simp only [evalSpan, fV, eval_var, pairEnv, Fin.append_left, spanEnv_zero, spanEnv_one, spanEnv_two]

theorem evalSpan_gV {m : ℕ} (f g : Span) (acc : Fin m → ℕ) :
    evalSpan gV x (Fin.append (pairEnv f g) acc) = g := by
  apply span_ext <;> simp only [evalSpan, gV, eval_var, pairEnv, Fin.append_left,
    Fin.append_right, spanEnv_zero, spanEnv_one, spanEnv_two]

/-- **Differing canonical bits.** At the index in variable `6`: `1` if the canonical bits of the
two spans differ there. -/
def bitNeT : Tm (3 + 3 + 2) := notAt (eqAt (canonBitAt fV (accV 0)) (canonBitAt gV (accV 0)))

theorem eval_bitNeT (f g : Span) (acc : Fin 2 → ℕ) :
    eval bitNeT x (Fin.append (pairEnv f g) acc) =
      (canonBit x f (acc 0) != canonBit x g (acc 0)).toNat := by
  rw [bitNeT, eval_notAt (p := decide (canonBit x f (acc 0) = canonBit x g (acc 0)))]
  · cases canonBit x f (acc 0) <;> cases canonBit x g (acc 0) <;> rfl
  · rw [eval_eqAt, eval_canonBitAt, eval_canonBitAt, evalSpan_fV, evalSpan_gV, eval_accV]
    cases canonBit x f (acc 0) <;> cases canonBit x g (acc 0) <;> rfl

/-- The decision of `fieldLtT` from the top differing index in variable `6`. -/
def ltDecodeT : Tm (3 + 3 + 1) := Tm.ite (accV 0) (canonBitAt gV (sub (accV 0) (const 1))) (const 0)

theorem eval_ltDecodeT (f g : Span) (o : Option ℕ) :
    eval ltDecodeT x (Fin.append (pairEnv f g) fun _ => optEnc o) =
      (ltFinish (canonBit x g) o).toNat := by
  cases o with
  | none => simp [ltDecodeT, ltFinish]
  | some i =>
    simp only [ltDecodeT, eval_ite, eval_accV, optEnc_some, Nat.add_one_ne_zero, ↓reduceIte,
      eval_canonBitAt, evalSpan_gV, eval_sub, eval_const, Nat.add_sub_cancel, ltFinish]

/-- **Equality of two numerals as a term.** `(fieldEq x f g).toNat` for spans `f`, `g` in
variables `0, …, 5`. -/
def fieldEqT : Tm (3 + 3) :=
  andAt (eqAt (canonLenAt fV0) (canonLenAt gV0))
    (eqAt (findUpT bitNeT (const 0) (canonLenAt fV0)) (const 0))

/-- **Order of two numerals as a term.** `(fieldLt x f g).toNat` for spans `f`, `g` in
variables `0, …, 5`. -/
def fieldLtT : Tm (3 + 3) :=
  orAt (ltb (canonLenAt fV0) (canonLenAt gV0))
    (andAt (eqAt (canonLenAt fV0) (canonLenAt gV0))
      (letT (findDownT bitNeT (canonLenAt fV0)) ltDecodeT))

theorem eval_fieldEqT (f g : Span) : eval fieldEqT x (pairEnv f g) = (fieldEq x f g).toNat := by
  rw [fieldEqT, BitstringSpan.fieldEq, bitsEqBelow_eq_findUp]
  refine eval_andAt ?_ ?_
  · rw [eval_eqAt, eval_canonLenAt, eval_canonLenAt, evalSpan_fV0, evalSpan_gV0]
    by_cases h : canonLen x f = canonLen x g
    · simp [h]
    · have h' : (canonLen x f == canonLen x g) = false := by simpa using h
      simp [h, h']
  · rw [eval_eqAt, eval_findUpT (p := fun i => canonBit x f i != canonBit x g i)
      (eval_bitNeT f g), eval_const, eval_canonLenAt, evalSpan_fV0]
    simp only [optEnc_eq_zero_iff]

theorem eval_fieldLtT (f g : Span) : eval fieldLtT x (pairEnv f g) = (fieldLt x f g).toNat := by
  rw [fieldLtT, BitstringSpan.fieldLt, bitsLtBelow_eq_findDown]
  refine eval_orAt ?_ (eval_andAt ?_ ?_)
  · rw [eval_ltb_bool, eval_canonLenAt, eval_canonLenAt, evalSpan_fV0, evalSpan_gV0]
  · rw [eval_eqAt, eval_canonLenAt, eval_canonLenAt, evalSpan_fV0, evalSpan_gV0]
    by_cases h : canonLen x f = canonLen x g
    · simp [h]
    · have h' : (canonLen x f == canonLen x g) = false := by simpa using h
      simp [h, h']
  · rw [eval_letT, eval_findDownT (p := fun i => canonBit x f i != canonBit x g i)
      (eval_bitNeT f g), eval_canonLenAt, evalSpan_fV0, eval_ltDecodeT]

theorem bounded_bitNeT {f g : Span} {acc : Fin 2 → ℕ} (hf : f.Fits x) (hg : g.Fits x)
    (hdf : f.stride < B) (hdg : g.stride < B) (hB : 2 * x.length + 3 < B) (hi : acc 0 < B) :
    Bounded B x bitNeT (Fin.append (pairEnv f g) acc) := by
  have hfv : ∀ j, Bounded B x ((fV : Fin 3 → Tm (3 + 3 + 2)) j) (Fin.append (pairEnv f g) acc) := by
    intro j
    simp only [fV, bounded_var, pairEnv, Fin.append_left]
    exact spanEnv_lt hf hdf (by omega) j
  have hgv : ∀ j, Bounded B x ((gV : Fin 3 → Tm (3 + 3 + 2)) j) (Fin.append (pairEnv f g) acc) := by
    intro j
    simp only [gV, bounded_var, pairEnv, Fin.append_left, Fin.append_right]
    exact spanEnv_lt hg hdg (by omega) j
  have hk : Bounded B x (accV 0 : Tm (3 + 3 + 2)) (Fin.append (pairEnv f g) acc) := by
    rw [bounded_accV]; exact hi
  refine bounded_notAt (bounded_eqAt ?_ ?_ (by omega)) (by omega)
  · exact bounded_canonBitAt hfv hk (by rw [evalSpan_fV]; exact hf) (by omega) (by omega)
  · exact bounded_canonBitAt hgv hk (by rw [evalSpan_gV]; exact hg) (by omega) (by omega)

theorem bounded_fieldEqT {f g : Span} (hf : f.Fits x) (hg : g.Fits x) (hdf : f.stride < B)
    (hdg : g.stride < B) (hB : 2 * x.length + 4 < B) :
    Bounded B x fieldEqT (pairEnv f g) := by
  have hfv : ∀ j, Bounded B x (fV0 j) (pairEnv f g) := fun j => by
    simp only [fV0, bounded_var, pairEnv, Fin.append_left]; exact spanEnv_lt hf hdf (by omega) j
  have hgv : ∀ j, Bounded B x (gV0 j) (pairEnv f g) := fun j => by
    simp only [gV0, bounded_var, pairEnv, Fin.append_right]; exact spanEnv_lt hg hdg (by omega) j
  have hcf := bounded_canonLenAt hfv (by rw [evalSpan_fV0]; exact hf)
    (by rw [evalSpan_fV0]; exact hdf) (by omega)
  have hcg := bounded_canonLenAt hgv (by rw [evalSpan_gV0]; exact hg)
    (by rw [evalSpan_gV0]; exact hdg) (by omega)
  have hle : canonLen x f ≤ x.length + 1 := (canonLen_le x f).trans (by have := hf.len_le; omega)
  have hc0 : Bounded B x (const 0 : Tm (3 + 3)) (pairEnv f g) := by rw [bounded_const]; omega
  refine bounded_andAt (bounded_eqAt hcf hcg (by omega)) (bounded_eqAt ?_ hc0 (by omega))
    (by omega)
  refine bounded_findUpT (p := fun i => canonBit x f i != canonBit x g i) (eval_bitNeT f g) hc0
    hcf ?_ ?_
  · rw [eval_const, eval_canonLenAt, evalSpan_fV0]; omega
  · intro acc hacc
    rw [eval_const, eval_canonLenAt, evalSpan_fV0] at hacc
    exact bounded_bitNeT hf hg hdf hdg (by omega) (by omega)

theorem bounded_fieldLtT {f g : Span} (hf : f.Fits x) (hg : g.Fits x) (hdf : f.stride < B)
    (hdg : g.stride < B) (hB : 2 * x.length + 4 < B) :
    Bounded B x fieldLtT (pairEnv f g) := by
  have hfv : ∀ j, Bounded B x (fV0 j) (pairEnv f g) := fun j => by
    simp only [fV0, bounded_var, pairEnv, Fin.append_left]; exact spanEnv_lt hf hdf (by omega) j
  have hgv : ∀ j, Bounded B x (gV0 j) (pairEnv f g) := fun j => by
    simp only [gV0, bounded_var, pairEnv, Fin.append_right]; exact spanEnv_lt hg hdg (by omega) j
  have hcf := bounded_canonLenAt hfv (by rw [evalSpan_fV0]; exact hf)
    (by rw [evalSpan_fV0]; exact hdf) (by omega)
  have hcg := bounded_canonLenAt hgv (by rw [evalSpan_gV0]; exact hg)
    (by rw [evalSpan_gV0]; exact hdg) (by omega)
  have hle : canonLen x f ≤ x.length + 1 := (canonLen_le x f).trans (by have := hf.len_le; omega)
  have hfd := bounded_findDownT (p := fun i => canonBit x f i != canonBit x g i)
    (eval_bitNeT f g) hcf (by rw [eval_canonLenAt, evalSpan_fV0]; omega)
    (fun acc hacc => by
      rw [eval_canonLenAt, evalSpan_fV0] at hacc
      exact bounded_bitNeT hf hg hdf hdg (by omega) (by omega))
  refine bounded_orAt ?_ (bounded_andAt (bounded_eqAt hcf hcg (by omega))
    (bounded_letT hfd ?_) (by omega)) (by omega)
  · rw [bounded_ltb]; exact ⟨hcf, hcg, by omega⟩
  · rw [eval_findDownT (p := fun i => canonBit x f i != canonBit x g i) (eval_bitNeT f g),
      eval_canonLenAt, evalSpan_fV0]
    have ho := optEnc_findDown_le (fun i => canonBit x f i != canonBit x g i) (canonLen x f)
    have hgv' : ∀ j, Bounded B x ((gV : Fin 3 → Tm (3 + 3 + 1)) j)
        (Fin.append (pairEnv f g) fun _ =>
          optEnc (findDown (fun i => canonBit x f i != canonBit x g i) (canonLen x f))) :=
      fun j => by
        simp only [gV, bounded_var, pairEnv, Fin.append_left, Fin.append_right]
        exact spanEnv_lt hg hdg (by omega) j
    refine bounded_ite_of (by simp only [bounded_accV]; omega) (fun _ => ?_)
      (fun _ => by rw [bounded_const]; omega)
    refine bounded_canonBitAt hgv' ?_ (by rw [evalSpan_gV]; exact hg) (by omega) (by omega)
    simp only [bounded_sub, bounded_accV, bounded_const]
    exact ⟨by omega, by omega⟩

/-- **Comparisons of spans of terms.** The term `T` over two spans applied to the spans `f`,
`g`. -/
def cmpAt {n : ℕ} (T : Tm (3 + 3)) (f g : Fin 3 → Tm n) : Tm n := app T (Fin.append f g)

theorem eval_cmpAt {n : ℕ} (T : Tm (3 + 3)) (f g : Fin 3 → Tm n) (x : List Bool)
    (env : Fin n → ℕ) :
    eval (cmpAt T f g) x env = eval T x (pairEnv (evalSpan f x env) (evalSpan g x env)) := by
  rw [cmpAt, eval_app]
  congr 1
  funext j
  refine Fin.addCases (motive := fun j => eval (Fin.append f g j) x env =
    pairEnv (evalSpan f x env) (evalSpan g x env) j) (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, pairEnv, Fin.append_left]
    exact congrFun (fun_eval_eq_spanEnv f x env) i
  · rw [Fin.append_right, pairEnv, Fin.append_right]
    exact congrFun (fun_eval_eq_spanEnv g x env) i

theorem bounded_cmpAt {n : ℕ} {T : Tm (3 + 3)} {f g : Fin 3 → Tm n} {env : Fin n → ℕ}
    (hf : ∀ j, Bounded B x (f j) env) (hg : ∀ j, Bounded B x (g j) env)
    (hT : Bounded B x T (pairEnv (evalSpan f x env) (evalSpan g x env))) :
    Bounded B x (cmpAt T f g) env := by
  rw [cmpAt, bounded_app]
  refine ⟨Nat.zero_lt_of_lt (eval_lt (hf 0)), fun j => ?_, ?_⟩
  · refine Fin.addCases (motive := fun j => Bounded B x (Fin.append f g j) env) (fun i => ?_)
      (fun i => ?_) j
    · rw [Fin.append_left]; exact hf i
    · rw [Fin.append_right]; exact hg i
  · have e : (fun j => eval (Fin.append f g j) x env) =
        pairEnv (evalSpan f x env) (evalSpan g x env) := by
      have := eval_cmpAt T f g x env
      funext j
      refine Fin.addCases (motive := fun j => eval (Fin.append f g j) x env =
        pairEnv (evalSpan f x env) (evalSpan g x env) j) (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left, pairEnv, Fin.append_left]
        exact congrFun (fun_eval_eq_spanEnv f x env) i
      · rw [Fin.append_right, pairEnv, Fin.append_right]
        exact congrFun (fun_eval_eq_spanEnv g x env) i
    rw [e]; exact hT

/-- **Equality of the numerals in two spans of terms.** -/
def fieldEqAt {n : ℕ} (f g : Fin 3 → Tm n) : Tm n := cmpAt fieldEqT f g

/-- **Order of the numerals in two spans of terms.** -/
def fieldLtAt {n : ℕ} (f g : Fin 3 → Tm n) : Tm n := cmpAt fieldLtT f g

theorem eval_fieldEqAt {n : ℕ} (f g : Fin 3 → Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (fieldEqAt f g) x env = (fieldEq x (evalSpan f x env) (evalSpan g x env)).toNat := by
  rw [fieldEqAt, eval_cmpAt, eval_fieldEqT]

theorem eval_fieldLtAt {n : ℕ} (f g : Fin 3 → Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (fieldLtAt f g) x env = (fieldLt x (evalSpan f x env) (evalSpan g x env)).toNat := by
  rw [fieldLtAt, eval_cmpAt, eval_fieldLtT]

theorem bounded_fieldEqAt {n : ℕ} {f g : Fin 3 → Tm n} {env : Fin n → ℕ}
    (hf : ∀ j, Bounded B x (f j) env) (hg : ∀ j, Bounded B x (g j) env)
    (hff : (evalSpan f x env).Fits x) (hgf : (evalSpan g x env).Fits x)
    (hdf : (evalSpan f x env).stride < B) (hdg : (evalSpan g x env).stride < B)
    (hB : 2 * x.length + 4 < B) : Bounded B x (fieldEqAt f g) env :=
  bounded_cmpAt hf hg (bounded_fieldEqT hff hgf hdf hdg hB)

theorem bounded_fieldLtAt {n : ℕ} {f g : Fin 3 → Tm n} {env : Fin n → ℕ}
    (hf : ∀ j, Bounded B x (f j) env) (hg : ∀ j, Bounded B x (g j) env)
    (hff : (evalSpan f x env).Fits x) (hgf : (evalSpan g x env).Fits x)
    (hdf : (evalSpan f x env).stride < B) (hdg : (evalSpan g x env).stride < B)
    (hB : 2 * x.length + 4 < B) : Bounded B x (fieldLtAt f g) env :=
  bounded_cmpAt hf hg (bounded_fieldLtT hff hgf hdf hdg hB)

/-! ### The edge count -/

theorem blockCountAux_eq_findUp (x : List Bool) (g : Span) :
    ∀ fuel j, blockCountAux x g fuel j =
      (findUp (fun i => (blocksFrom x g i).len == 0) j fuel).getD (j + fuel)
  | 0, j => by simp [blockCountAux, findUp]
  | fuel + 1, j => by
    simp only [blockCountAux, findUp]
    by_cases h : (blocksFrom x g j).len = 0
    · simp [h]
    · have hp : ((blocksFrom x g j).len == 0) = false := by simpa using h
      simp only [h, hp, Bool.false_eq_true, ↓reduceIte]
      rw [blockCountAux_eq_findUp x g fuel (j + 1), show j + (fuel + 1) = j + 1 + fuel by omega]

/-- The test of `edgeCountT`: the remainder after the number of blocks in variable `n` is
empty. -/
def emptyRestT {n : ℕ} : Tm (n + 2) := eqAt (edgeRestT (accV 0) 2) (const 0)

theorem eval_emptyRestT {n : ℕ} (env : Fin n → ℕ) (acc : Fin 2 → ℕ) :
    eval (emptyRestT : Tm (n + 2)) x (Fin.append env acc) =
      ((blocksFrom x (edgesSpan x) (acc 0)).len == 0).toNat := by
  have h := evalSpan_edgeRestT x (Fin.append env acc) (accV 0)
  rw [eval_accV] at h
  have h2 : eval (edgeRestT (accV 0) 2 : Tm (n + 2)) x (Fin.append env acc) =
      (blocksFrom x (edgesSpan x) (acc 0)).len := congrArg Span.len h
  rw [emptyRestT, eval_eqAt, h2, eval_const]
  by_cases h3 : (blocksFrom x (edgesSpan x) (acc 0)).len = 0
  · simp [h3]
  · have h4 : ((blocksFrom x (edgesSpan x) (acc 0)).len == 0) = false := by simpa using h3
    simp [h3, h4]

/-- **The number of edges as a term.** -/
def edgeCountT : Tm 0 :=
  letT (findUpT emptyRestT (const 0) (edgesSpanT 2))
    (Tm.ite (accV 0) (sub (accV 0) (const 1)) (edgesSpanT 2))

theorem eval_edgesSpanT_len {n : ℕ} (env : Fin n → ℕ) :
    eval ((edgesSpanT : Fin 3 → Tm n) 2) x env = (edgesSpan x).len :=
  congrArg Span.len (evalSpan_edgesSpanT x env)

/-- **The edge count term computes `edgeCount`.** For every input `x`,
`eval edgeCountT x env = edgeCount x`. -/
theorem eval_edgeCountT (env : Fin 0 → ℕ) : eval edgeCountT x env = edgeCount x := by
  rw [edgeCountT, eval_letT,
    eval_findUpT (p := fun i => (blocksFrom x (edgesSpan x) i).len == 0) (eval_emptyRestT env)]
  simp only [eval_ite, eval_accV, eval_sub, eval_const, eval_edgesSpanT_len]
  rw [edgeCount, blockCount, blockCountAux_eq_findUp]
  rcases findUp (fun i => (blocksFrom x (edgesSpan x) i).len == 0) 0 (edgesSpan x).len
    with _ | j <;> simp

theorem edgeCount_le_len (x : List Bool) : edgeCount x ≤ (edgesSpan x).len :=
  (blockCount_spec x _).2.2

/-- **Bounds of the edge count term.** -/
theorem bounded_edgeCountT {env : Fin 0 → ℕ} (hB : 32 * (x.length + 1) ≤ B) :
    Bounded B x edgeCountT env := by
  have hl := (fits_edgesSpan x).len_le
  have hlen : ∀ {n : ℕ} (e : Fin n → ℕ), Bounded B x ((edgesSpanT : Fin 3 → Tm n) 2) e :=
    fun e => bounded_edgesSpanT hB 2
  have hc0 : Bounded B x (const 0 : Tm 0) env := by rw [bounded_const]; omega
  refine bounded_letT (bounded_findUpT (p := fun i => (blocksFrom x (edgesSpan x) i).len == 0)
    (eval_emptyRestT env) hc0 (hlen env) ?_ ?_) ?_
  · rw [eval_const, eval_edgesSpanT_len]; omega
  · intro acc hacc
    rw [eval_const, eval_edgesSpanT_len] at hacc
    refine bounded_eqAt (bounded_edgeRestT hB ?_ 2) (by rw [bounded_const]; omega) (by omega)
    rw [bounded_accV]; omega
  · rw [eval_findUpT (p := fun i => (blocksFrom x (edgesSpan x) i).len == 0)
      (eval_emptyRestT env), eval_const, eval_edgesSpanT_len]
    have ho := optEnc_findUp_le (fun i => (blocksFrom x (edgesSpan x) i).len == 0) 0
      (edgesSpan x).len
    refine bounded_ite_of (by simp only [bounded_accV]; omega) (fun _ => ?_) (fun _ => hlen _)
    simp only [bounded_sub, bounded_accV, bounded_const]
    exact ⟨by omega, by omega⟩

/-! ### Well-formedness -/

theorem all_range_eq_findUp (Q : ℕ → Bool) (c : ℕ) :
    (List.range c).all Q = decide (findUp (fun j => !Q j) 0 c = none) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, findUp_eq_none_iff]
  simp [List.all_eq_true]

/-- **Success of a scan as a term.** `1` if the value is nonzero (`optEnc` of `some`). -/
def isSomeAt {n : ℕ} (a : Tm n) : Tm n := ltb (const 0) a

theorem eval_isSomeAt {n : ℕ} {a : Tm n} {env : Fin n → ℕ} {o : Option ℕ}
    (h : eval a x env = optEnc o) : eval (isSomeAt a) x env = o.isSome.toNat := by
  rw [isSomeAt, eval_ltb_bool, eval_const, h]; cases o <;> simp

theorem bounded_isSomeAt {n : ℕ} {a : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (h1 : 1 < B) : Bounded B x (isSomeAt a) env := by
  rw [isSomeAt, bounded_ltb, bounded_const]; exact ⟨by omega, ha, h1⟩

/-- The per-edge test of `wellFormedT` at the edge index in variable `n`, negated. -/
def notEdgeOkT {n : ℕ} : Tm (n + 2) :=
  notAt (andAt (isSomeAt (blockLenAt (edgeRestT (accV 0))))
    (isSomeAt (blockLenAt (edgeBlockT (accV 0)))))

theorem eval_notEdgeOkT {n : ℕ} (env : Fin n → ℕ) (acc : Fin 2 → ℕ) :
    eval (notEdgeOkT : Tm (n + 2)) x (Fin.append env acc) =
      (!((blockLen? x (edgeRest x (acc 0))).isSome &&
        (blockLen? x (edgeBlock x (acc 0))).isSome)).toNat :=
  eval_notAt (eval_andAt
    (eval_isSomeAt (by rw [eval_blockLenAt, evalSpan_edgeRestT, eval_accV]))
    (eval_isSomeAt (by rw [eval_blockLenAt, evalSpan_edgeBlockT, eval_accV])))

/-- **Well-formedness as a term.** -/
def wellFormedT : Tm 0 :=
  andAt (andAt (andAt (isSomeAt (blockLenAt wholeT)) (isSomeAt (blockLenAt afterVertexCountT)))
      (isSomeAt (blockLenAt afterEdgesT)))
    (eqAt (findUpT notEdgeOkT (const 0) edgeCountT) (const 0))

/-- **The well-formedness term computes `wellFormed`.** For every input `x`,
`eval wellFormedT x env = (wellFormed x).toNat`. -/
theorem eval_wellFormedT (env : Fin 0 → ℕ) :
    eval wellFormedT x env = (wellFormed x).toNat := by
  rw [wellFormed, all_range_eq_findUp]
  refine eval_andAt (eval_andAt (eval_andAt (eval_isSomeAt ?_) (eval_isSomeAt ?_))
    (eval_isSomeAt ?_)) ?_
  · rw [eval_blockLenAt, evalSpan_wholeT]
  · rw [eval_blockLenAt, evalSpan_afterVertexCountT]
  · rw [eval_blockLenAt, evalSpan_afterEdgesT]
  · rw [eval_eqAt, eval_findUpT (p := fun j => !((blockLen? x (edgeRest x j)).isSome &&
      (blockLen? x (edgeBlock x j)).isSome)) (eval_notEdgeOkT env), eval_const,
      eval_edgeCountT]
    simp only [optEnc_eq_zero_iff]

/-- **Bounds of the well-formedness term.** -/
theorem bounded_wellFormedT {env : Fin 0 → ℕ} (hB : 32 * (x.length + 1) ≤ B) :
    Bounded B x wellFormedT env := by
  have hc0 : Bounded B x (const 0 : Tm 0) env := by rw [bounded_const]; omega
  have hec := edgeCount_le x
  refine bounded_andAt (bounded_andAt (bounded_andAt ?_ ?_ (by omega)) ?_ (by omega))
    (bounded_eqAt ?_ hc0 (by omega)) (by omega)
  · refine bounded_isSomeAt (bounded_blockLenAt (bounded_wholeT hB) ?_ ?_ (by omega)) (by omega)
    · rw [evalSpan_wholeT]; exact Span.fits_whole x
    · rw [evalSpan_wholeT]; change 1 < B; omega
  · refine bounded_isSomeAt (bounded_blockLenAt (bounded_afterVertexCountT hB) ?_ ?_ (by omega))
      (by omega)
    · rw [evalSpan_afterVertexCountT]; exact fits_afterVertexCount x
    · rw [evalSpan_afterVertexCountT, stride_afterVertexCount]; omega
  · refine bounded_isSomeAt (bounded_blockLenAt (bounded_afterEdgesT hB) ?_ ?_ (by omega))
      (by omega)
    · rw [evalSpan_afterEdgesT]; exact fits_afterEdges x
    · rw [evalSpan_afterEdgesT, stride_afterEdges]; omega
  · refine bounded_findUpT (p := fun j => !((blockLen? x (edgeRest x j)).isSome &&
      (blockLen? x (edgeBlock x j)).isSome)) (eval_notEdgeOkT env) hc0 (bounded_edgeCountT hB)
      ?_ ?_
    · rw [eval_const, eval_edgeCountT]; omega
    · intro acc hacc
      rw [eval_const, eval_edgeCountT] at hacc
      have hj : Bounded B x (accV 0 : Tm (0 + 2)) (Fin.append env acc) := by
        rw [bounded_accV]; omega
      refine bounded_notAt (bounded_andAt ?_ ?_ (by omega)) (by omega)
      · refine bounded_isSomeAt (bounded_blockLenAt (bounded_edgeRestT hB hj) ?_ ?_ (by omega))
          (by omega)
        · rw [evalSpan_edgeRestT]; exact fits_edgeRest x _
        · rw [evalSpan_edgeRestT, stride_edgeRest']; omega
      · refine bounded_isSomeAt (bounded_blockLenAt (bounded_edgeBlockT hB hj) ?_ ?_ (by omega))
          (by omega)
        · rw [evalSpan_edgeBlockT]; exact fits_edgeBlock x _
        · rw [evalSpan_edgeBlockT, stride_edgeBlock]; omega

/-! ### Comparisons of the source and target -/

/-- **`s < n` as a term.** -/
def srcLtT : Tm 0 := fieldLtAt sourceSpanT vertexCountSpanT

/-- **`t < n` as a term.** -/
def tgtLtT : Tm 0 := fieldLtAt targetSpanT vertexCountSpanT

/-- **`s = t` as a term.** -/
def srcEqTgtT : Tm 0 := fieldEqAt sourceSpanT targetSpanT

theorem eval_srcLtT (env : Fin 0 → ℕ) :
    eval srcLtT x env = (fieldLt x (sourceSpan x) (vertexCountSpan x)).toNat := by
  rw [srcLtT, eval_fieldLtAt, evalSpan_sourceSpanT, evalSpan_vertexCountSpanT]

theorem eval_tgtLtT (env : Fin 0 → ℕ) :
    eval tgtLtT x env = (fieldLt x (targetSpan x) (vertexCountSpan x)).toNat := by
  rw [tgtLtT, eval_fieldLtAt, evalSpan_targetSpanT, evalSpan_vertexCountSpanT]

theorem eval_srcEqTgtT (env : Fin 0 → ℕ) :
    eval srcEqTgtT x env = (fieldEq x (sourceSpan x) (targetSpan x)).toNat := by
  rw [srcEqTgtT, eval_fieldEqAt, evalSpan_sourceSpanT, evalSpan_targetSpanT]

/-- **`s < n` on decodable inputs.** -/
theorem eval_srcLtT_of_bitDecode {i : ℕ × List (ℕ × ℕ) × ℕ × ℕ}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i) (env : Fin 0 → ℕ) :
    eval srcLtT x env = (decide (i.2.2.1 < i.1)).toNat := by
  rw [eval_srcLtT]
  have := fieldLt_slotSpan_iff h (r₁ := .source) (r₂ := .vertexCount) trivial trivial
  simp only [slotSpan, Slot.val] at this
  rw [Bool.eq_iff_iff.2 (this.trans decide_eq_true_iff.symm)]

/-- **`t < n` on decodable inputs.** -/
theorem eval_tgtLtT_of_bitDecode {i : ℕ × List (ℕ × ℕ) × ℕ × ℕ}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i) (env : Fin 0 → ℕ) :
    eval tgtLtT x env = (decide (i.2.2.2 < i.1)).toNat := by
  rw [eval_tgtLtT]
  have := fieldLt_slotSpan_iff h (r₁ := .target) (r₂ := .vertexCount) trivial trivial
  simp only [slotSpan, Slot.val] at this
  rw [Bool.eq_iff_iff.2 (this.trans decide_eq_true_iff.symm)]

/-- **`s = t` on decodable inputs.** -/
theorem eval_srcEqTgtT_of_bitDecode {i : ℕ × List (ℕ × ℕ) × ℕ × ℕ}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i) (env : Fin 0 → ℕ) :
    eval srcEqTgtT x env = (decide (i.2.2.1 = i.2.2.2)).toNat := by
  rw [eval_srcEqTgtT]
  have := fieldEq_slotSpan_iff h (r₁ := .source) (r₂ := .target) trivial trivial
  simp only [slotSpan, Slot.val] at this
  rw [Bool.eq_iff_iff.2 (this.trans decide_eq_true_iff.symm)]

/-- **The edge count on decodable inputs.** -/
theorem eval_edgeCountT_of_bitDecode {i : ℕ × List (ℕ × ℕ) × ℕ × ℕ}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some i) (env : Fin 0 → ℕ) :
    eval edgeCountT x env = i.2.1.length := by
  obtain ⟨n, E, s, t⟩ := i
  rw [eval_edgeCountT, edgeCount_eq_of_bitDecode h]

section CmpBounds

variable {env : Fin 0 → ℕ} (hB : 32 * (x.length + 1) ≤ B)
include hB

theorem bounded_srcLtT : Bounded B x srcLtT env :=
  bounded_fieldLtAt (bounded_sourceSpanT hB) (bounded_vertexCountSpanT hB)
    (by rw [evalSpan_sourceSpanT]; exact fits_sourceSpan x)
    (by rw [evalSpan_vertexCountSpanT]; exact fits_vertexCountSpan x)
    (by rw [evalSpan_sourceSpanT, stride_sourceSpan]; omega)
    (by rw [evalSpan_vertexCountSpanT, stride_vertexCountSpan]; omega) (by omega)

theorem bounded_tgtLtT : Bounded B x tgtLtT env :=
  bounded_fieldLtAt (bounded_targetSpanT hB) (bounded_vertexCountSpanT hB)
    (by rw [evalSpan_targetSpanT]; exact fits_targetSpan x)
    (by rw [evalSpan_vertexCountSpanT]; exact fits_vertexCountSpan x)
    (by rw [evalSpan_targetSpanT, stride_targetSpan]; omega)
    (by rw [evalSpan_vertexCountSpanT, stride_vertexCountSpan]; omega) (by omega)

theorem bounded_srcEqTgtT : Bounded B x srcEqTgtT env :=
  bounded_fieldEqAt (bounded_sourceSpanT hB) (bounded_targetSpanT hB)
    (by rw [evalSpan_sourceSpanT]; exact fits_sourceSpan x)
    (by rw [evalSpan_targetSpanT]; exact fits_targetSpan x)
    (by rw [evalSpan_sourceSpanT, stride_sourceSpan]; omega)
    (by rw [evalSpan_targetSpanT, stride_targetSpan]; omega) (by omega)

end CmpBounds

end Cslib.Complexity.USTCON.Program
