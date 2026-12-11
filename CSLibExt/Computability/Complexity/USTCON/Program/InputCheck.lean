/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Input

import Mathlib.Data.Fintype.Basic

/-!
# The checks of an instance as terms

Terms of `Cslib.Complexity.USTCON.Program.Tm`, built from the spans of `Program.Input`, that
compare numerals bit by bit (`BitstringSpan.fieldEq`, `BitstringSpan.fieldLt`), count the edges
(`edgeCount`), check well-formedness (`wellFormed`), and compare the source and target with the
vertex count and with each other.

## Main definitions

* `fieldEqAt`, `fieldLtAt`: the comparisons `fieldEq` and `fieldLt` of two spans of terms.
* `wellFormedT`, `edgeCountT`, `srcLtT`, `tgtLtT`, `srcEqTgtT`.

## Main results

* `eval_wellFormedT`, `eval_edgeCountT`, `eval_srcLtT`, `eval_tgtLtT`, `eval_srcEqTgtT`, their
  forms `eval_*_of_bitDecode` on decodable inputs, and their `bounded_*` lemmas under
  `32 * (x.length + 1) ≤ B`.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.BitstringSpan Cslib.Complexity.LogReg Tm

variable {B : ℕ} {x : List Bool}

/-! ### Comparing numerals -/

/-- **The span of the variables.** The span whose start, stride and length are the three
variables of a `Tm 3`. -/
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

/-- **First span of a comparison.** The span in variables `0, 1, 2` of a comparison of two
spans. -/
def fV0 : Fin 3 → Tm (3 + 3) := fun j => var (Fin.castAdd 3 j)

/-- **Second span of a comparison.** The span in variables `3, 4, 5` of a comparison of two
spans. -/
def gV0 : Fin 3 → Tm (3 + 3) := fun j => var (Fin.natAdd 3 j)

/-- **First span of a comparison loop.** The span in variables `0, 1, 2` of a loop body, with
`m` accumulators, of a comparison of two spans. -/
def fV {m : ℕ} : Fin 3 → Tm (3 + 3 + m) := fun j => var (Fin.castAdd m (Fin.castAdd 3 j))

/-- **Second span of a comparison loop.** The span in variables `3, 4, 5` of a loop body, with
`m` accumulators, of a comparison of two spans. -/
def gV {m : ℕ} : Fin 3 → Tm (3 + 3 + m) := fun j => var (Fin.castAdd m (Fin.natAdd 3 j))

theorem evalSpan_fV0 (f g : Span) : evalSpan fV0 x (pairEnv f g) = f := by
  apply Span.ext <;> simp only [evalSpan, fV0, eval_var, pairEnv, Fin.append_left, spanEnv_zero,
    spanEnv_one, spanEnv_two]

theorem evalSpan_gV0 (f g : Span) : evalSpan gV0 x (pairEnv f g) = g := by
  apply Span.ext <;> simp only [evalSpan, gV0, eval_var, pairEnv, Fin.append_right, spanEnv_zero,
    spanEnv_one, spanEnv_two]

theorem evalSpan_fV {m : ℕ} (f g : Span) (acc : Fin m → ℕ) :
    evalSpan fV x (Fin.append (pairEnv f g) acc) = f := by
  apply Span.ext <;> simp only [evalSpan, fV, eval_var, pairEnv, Fin.append_left, spanEnv_zero,
    spanEnv_one, spanEnv_two]

theorem evalSpan_gV {m : ℕ} (f g : Span) (acc : Fin m → ℕ) :
    evalSpan gV x (Fin.append (pairEnv f g) acc) = g := by
  apply Span.ext <;> simp only [evalSpan, gV, eval_var, pairEnv, Fin.append_left,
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

/-- **Decision of the order test.** For the result `optEnc o` of the search for the top
differing index in variable `6`: `(ltFinish (canonBit x g) o).toNat`, the canonical bit of the
second span there. -/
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

theorem fun_eval_append_eq_pairEnv {n : ℕ} (f g : Fin 3 → Tm n) (x : List Bool)
    (env : Fin n → ℕ) :
    (fun j => eval (Fin.append f g j) x env) =
      pairEnv (evalSpan f x env) (evalSpan g x env) := by
  funext j
  refine Fin.addCases (motive := fun j => eval (Fin.append f g j) x env =
    pairEnv (evalSpan f x env) (evalSpan g x env) j) (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, pairEnv, Fin.append_left]
    exact congrFun (fun_eval_eq_spanEnv f x env) i
  · rw [Fin.append_right, pairEnv, Fin.append_right]
    exact congrFun (fun_eval_eq_spanEnv g x env) i

theorem eval_cmpAt {n : ℕ} (T : Tm (3 + 3)) (f g : Fin 3 → Tm n) (x : List Bool)
    (env : Fin n → ℕ) :
    eval (cmpAt T f g) x env = eval T x (pairEnv (evalSpan f x env) (evalSpan g x env)) := by
  rw [cmpAt, eval_app, fun_eval_append_eq_pairEnv]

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
  · rw [fun_eval_append_eq_pairEnv]; exact hT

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

/-- **Test of the edge count.** The remainder of the edge list after the number of blocks in
variable `n` is empty. -/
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

/-- **Bounds of the edge count term.** -/
theorem bounded_edgeCountT {env : Fin 0 → ℕ} (hB : 32 * (x.length + 1) ≤ B) :
    Bounded B x edgeCountT env := by
  have hl := (fits_edgesSpan x).len_le
  have hlen : ∀ {n : ℕ} (e : Fin n → ℕ), Bounded B x ((edgesSpanT : Fin 3 → Tm n) 2) e :=
    fun e => bounded_edgesSpanT hB 2
  have hc0 : Bounded B x (const 0 : Tm 0) env := by rw [bounded_const]; omega
  refine bounded_letT
    (bounded_findUpT (p := fun i => (blocksFrom x (edgesSpan x) i).len == 0)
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

/-- **Failure of the per-edge test.** `1` if the edge remainder or the edge block at the edge
index in variable `n` is not a self-delimiting block (the negated per-edge test of
`wellFormedT`). -/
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
        · rw [evalSpan_edgeRestT, stride_edgeRest]; omega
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
