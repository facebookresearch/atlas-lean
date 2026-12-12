/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeCore
public import CSLibExt.Computability.Complexity.MapFirst
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# High-level polynomial-time combinator library

Built purely by composition on top of `Cslib.Complexity.PolyTimeCore` (with no direct
Turing-machine constructions):

* Length bounds for `IsPolyTime` functions (`isPolyTime_length_bound`);
* Boolean combinators (`not`, `and`, `or`, `xor`);
* List combinators (`reverse`, `length`, `map`, `mapWithEnv`, `filterWithEnv`, `flatten`,
  `flatMapWithEnv`, `allWithEnv`, `zip`, `take`, `drop`, `getD`);
* Natural-number arithmetic (`succ`, `add`, `sub`, `le`, `lt`, `mul`, `divMod`, `div`, `mod`,
  `log2`, `natPowConst`);
* Bounded power-of-two bitstring enumeration `allBitstrings` for `O(log n)` lengths.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeLib

open Turing Function MetaMathlibExt MetaMathlibExt.BitstringEncoding
  MetaMathlibExt.ComplexityTheory MetaMathlibExt.TM2Composition
  Cslib.Complexity.PolyTimeCore

/-! ### Extensionality and polynomial output-length bound -/

/-- **Extensionality for `IsPolyTime`.** -/
theorem isPolyTime_of_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f g : α → β} (hf : IsPolyTime f) (h : ∀ x, f x = g x) : IsPolyTime g := by
  rwa [show f = g from funext h] at hf

/-- **Every polynomial-time function has polynomially bounded output encoding length.** -/
theorem isPolyTime_length_bound {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    ∃ P : Polynomial ℕ, ∀ a : α, (bitEncode (f a)).length ≤ P.eval (bitEncode a).length :=
  let ⟨h⟩ := hf
  ⟨_, Cslib.Complexity.Preimage.output_length_le h⟩

/-! ### Boolean combinators -/

/-- **Boolean negation is polynomial-time.** -/
theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) :=
  isPolyTime_of_eq (isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true))
    (fun b => by cases b <;> rfl)

/-- **Boolean conjunction is polynomial-time.** -/
theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) :=
  isPolyTime_of_eq (isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false))
    (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)

/-- **Boolean disjunction is polynomial-time.** -/
theorem isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) :=
  isPolyTime_of_eq (isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd)
    (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)

/-- **Boolean exclusive-or is polynomial-time.** -/
theorem isPolyTime_xor : IsPolyTime (fun p : Bool × Bool => xor p.1 p.2) :=
  isPolyTime_of_eq
    (isPolyTime_ite isPolyTime_fst (isPolyTime_snd.comp isPolyTime_not) isPolyTime_snd)
    (fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl)

/-! ### List encoding length helpers -/

theorem length_bitEncode_reverse {α : Type} [BitstringEncoding α] (l : List α) :
    (bitEncode l.reverse).length = (bitEncode l).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.reverse_cons, bitEncode_append, List.length_append, ih, length_bitEncode_cons,
      length_bitEncode_cons, bitEncode_nil, List.length_nil]
    omega

theorem length_bitEncode_take_le {α : Type} [BitstringEncoding α] (l : List α) (i : ℕ) :
    (bitEncode (l.take i)).length ≤ (bitEncode l).length := by
  induction i generalizing l with
  | zero => simp [bitEncode_nil]
  | succ i ih =>
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.take_succ_cons, length_bitEncode_cons]
      have := ih t
      omega

theorem length_bitEncode_mem_le {α : Type} [BitstringEncoding α] {a : α} {l : List α}
    (h : a ∈ l) : (bitEncode a).length ≤ (bitEncode l).length := by
  induction l with
  | nil => cases h
  | cons b t ih =>
    rw [length_bitEncode_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht; omega

theorem length_bitEncode_map_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) (M : ℕ) (l : List α) (hM : ∀ a ∈ l, (bitEncode (f a)).length ≤ M) :
    (bitEncode (l.map f)).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [bitEncode_nil]
  | cons a t ih =>
    rw [List.map_cons, length_bitEncode_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := hM a List.mem_cons_self
    have ht := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
    omega

/-! ### List combinators (`reverse`, `mapWithEnv`, `filterWithEnv`, `flatMapWithEnv`, ...) -/

private theorem foldl_cons_eq_reverse_append {α : Type} (l acc : List α) :
    l.foldl (fun s a => a :: s) acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- **`List.reverse` is polynomial-time.** -/
theorem isPolyTime_reverse {α : Type} [BitstringEncoding α] [Inhabited α] :
    IsPolyTime (List.reverse : List α → List α) := by
  have hstep : IsPolyTime (fun p : List α × α => p.2 :: p.1) :=
    (isPolyTime_pair isPolyTime_snd isPolyTime_fst).comp isPolyTime_cons
  have hfold := isPolyTime_foldl_poly hstep Polynomial.X (fun s₀ l i _ => by
    rw [foldl_cons_eq_reverse_append, bitEncode_append, List.length_append,
      length_bitEncode_reverse, length_bitEncode_pair]
    have := length_bitEncode_take_le l i
    simp only [Polynomial.eval_X]
    omega)
  refine isPolyTime_of_eq ((isPolyTime_pair (isPolyTime_const ([] : List α)) isPolyTime_id).comp
    hfold) fun l => ?_
  simp only [Function.comp_apply, id_eq]
  rw [foldl_cons_eq_reverse_append, List.append_nil]

private theorem foldl_map_step {γ α β : Type} (f : γ × α → β) (l : List α) (env : γ)
    (acc : List β) :
    l.foldl (fun (st : γ × List β) a => (st.1, f (st.1, a) :: st.2)) (env, acc) =
      (env, (l.map fun a => f (env, a)).reverse ++ acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- **Mapping a polynomial-time function with environment over a list is polynomial-time.** -/
theorem isPolyTime_mapWithEnv {γ α β : Type} [BitstringEncoding γ] [BitstringEncoding α]
    [BitstringEncoding β] [Inhabited α] [Inhabited β]
    {f : γ × α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun p : γ × List α => p.2.map fun a => f (p.1, a)) := by
  obtain ⟨P, hP⟩ := isPolyTime_length_bound hf
  have hstep : IsPolyTime (fun p : (γ × List β) × α =>
      (p.1.1, f (p.1.1, p.2) :: p.1.2)) :=
    isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
      ((isPolyTime_pair ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst) isPolyTime_snd).comp
        hf) (isPolyTime_fst.comp isPolyTime_snd)).comp isPolyTime_cons)
  let B : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 1 +
      Polynomial.X * (Polynomial.C 2 * P.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 1) +
        Polynomial.C 1) + Polynomial.X
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨env, acc⟩ l i _ => by
    rw [foldl_map_step, length_bitEncode_pair, bitEncode_append, List.length_append,
      length_bitEncode_reverse]
    set N := (bitEncode ((env, acc), l)).length
    have hN_eq : N = 2 * (2 * (bitEncode env).length + 1 + (bitEncode acc).length) + 1 +
        (bitEncode l).length := by simp only [N, length_bitEncode_pair]
    have hN_env : (bitEncode env).length ≤ N := by omega
    have hN_acc : (bitEncode acc).length ≤ N := by omega
    have hN_l : (bitEncode l).length ≤ N := by omega
    have hlen_take : (l.take i).length ≤ N := by
      have := length_le_length_bitEncode_list l
      have : (l.take i).length ≤ l.length := by simp
      omega
    have hmap := length_bitEncode_map_le (fun a => f (env, a)) (P.eval (3 * N + 1)) (l.take i)
      (fun a ha => by
        have hal : a ∈ l := List.mem_of_mem_take ha
        have h1 := hP (env, a)
        have ha_le : (bitEncode a).length ≤ N := (length_bitEncode_mem_le hal).trans hN_l
        have hpair : (bitEncode (env, a)).length ≤ 3 * N + 1 := by
          rw [length_bitEncode_pair]; omega
        exact h1.trans (eval_mono P hpair))
    have hmul : (l.take i).length * (2 * P.eval (3 * N + 1) + 1) ≤
        N * (2 * P.eval (3 * N + 1) + 1) := Nat.mul_le_mul_right _ hlen_take
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp]
    omega)
  have hprep : IsPolyTime (fun p : γ × List α => ((p.1, ([] : List β)), p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const ([] : List β))) isPolyTime_snd
  refine isPolyTime_of_eq (((hprep.comp hfold).comp isPolyTime_snd).comp isPolyTime_reverse)
    fun ⟨env, l⟩ => ?_
  simp [foldl_map_step]

/-- **Mapping a polynomial-time function over a list is polynomial-time.** -/
theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    [Inhabited α] [Inhabited β] {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (List.map f) := by
  have h := isPolyTime_mapWithEnv (γ := Bool) (f := fun p : Bool × α => f p.2)
    (isPolyTime_snd.comp hf)
  exact (isPolyTime_pair (isPolyTime_const false) isPolyTime_id).comp h

private theorem foldl_filter_step {γ α : Type} (p : γ × α → Bool) (l : List α) (env : γ)
    (acc : List α) :
    l.foldl (fun (st : γ × List α) a =>
      (st.1, if p (st.1, a) then a :: st.2 else st.2)) (env, acc) =
      (env, (l.filter fun a => p (env, a)).reverse ++ acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases p (env, a) <;> simp [ih]

private theorem length_bitEncode_filter_le {α : Type} [BitstringEncoding α] (p : α → Bool)
    (l : List α) : (bitEncode (l.filter p)).length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases p a with
    | true => simp only [ite_true, length_bitEncode_cons]; omega
    | false => simp only [Bool.false_eq_true, ite_false, length_bitEncode_cons]; omega

/-- **Filtering a list by a polynomial-time predicate with environment is polynomial-time.** -/
theorem isPolyTime_filterWithEnv {γ α : Type} [BitstringEncoding γ] [BitstringEncoding α]
    [Inhabited α] {p : γ × α → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun x : γ × List α => x.2.filter fun a => p (x.1, a)) := by
  have hstep : IsPolyTime (fun q : (γ × List α) × α =>
      (q.1.1, if p (q.1.1, q.2) then q.2 :: q.1.2 else q.1.2)) :=
    isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
      (isPolyTime_ite
        ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst) isPolyTime_snd).comp hp)
        ((isPolyTime_pair isPolyTime_snd (isPolyTime_fst.comp isPolyTime_snd)).comp isPolyTime_cons)
        (isPolyTime_fst.comp isPolyTime_snd))
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 1
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨env, acc⟩ l i _ => by
    rw [foldl_filter_step, length_bitEncode_pair, bitEncode_append, List.length_append,
      length_bitEncode_reverse]
    set N := (bitEncode ((env, acc), l)).length
    have hN_eq : N = 2 * (2 * (bitEncode env).length + 1 + (bitEncode acc).length) + 1 +
        (bitEncode l).length := by simp only [N, length_bitEncode_pair]
    have hN_env : (bitEncode env).length ≤ N := by omega
    have hN_acc : (bitEncode acc).length ≤ N := by omega
    have hN_l : (bitEncode l).length ≤ N := by omega
    have hfilt : (bitEncode ((l.take i).filter fun a => p (env, a))).length ≤ N :=
      (length_bitEncode_filter_le _ _).trans ((length_bitEncode_take_le l i).trans hN_l)
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hprep : IsPolyTime (fun q : γ × List α => ((q.1, ([] : List α)), q.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const ([] : List α))) isPolyTime_snd
  refine isPolyTime_of_eq (((hprep.comp hfold).comp isPolyTime_snd).comp isPolyTime_reverse)
    fun ⟨env, l⟩ => ?_
  simp [foldl_filter_step]

private theorem foldl_flatten_step {α : Type} (ls : List (List α)) (acc : List α) :
    ls.foldl (fun s l => s ++ l) acc = acc ++ ls.flatten := by
  induction ls generalizing acc with
  | nil => simp
  | cons l t ih => simp [ih, List.append_assoc]

private theorem length_bitEncode_flatten_le {α : Type} [BitstringEncoding α]
    (ls : List (List α)) : (bitEncode ls.flatten).length ≤ (bitEncode ls).length := by
  induction ls with
  | nil => simp [bitEncode_nil]
  | cons l t ih =>
    rw [List.flatten_cons, bitEncode_append, List.length_append, length_bitEncode_cons]
    omega

/-- **`List.flatten` is polynomial-time.** -/
theorem isPolyTime_flatten {α : Type} [BitstringEncoding α] :
    IsPolyTime (List.flatten : List (List α) → List α) := by
  have hfold := isPolyTime_foldl_poly (σ := List α) (α := List α) isPolyTime_append
    (Polynomial.C 2 * Polynomial.X) (fun acc ls i _ => by
      rw [foldl_flatten_step, bitEncode_append, List.length_append]
      have h1 : (bitEncode acc).length ≤ (bitEncode (acc, ls)).length := by
        rw [length_bitEncode_pair]; omega
      have h2 : (bitEncode (ls.take i).flatten).length ≤ (bitEncode (acc, ls)).length := by
        have := length_bitEncode_flatten_le (ls.take i)
        have := length_bitEncode_take_le ls i
        have := length_bitEncode_pair acc ls
        omega
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  refine isPolyTime_of_eq ((isPolyTime_pair (isPolyTime_const ([] : List α)) isPolyTime_id).comp
    hfold) fun ls => ?_
  simp [foldl_flatten_step]

/-- **`List.flatMap` with environment is polynomial-time.** -/
theorem isPolyTime_flatMapWithEnv {γ α β : Type} [BitstringEncoding γ] [BitstringEncoding α]
    [BitstringEncoding β] [Inhabited α] {f : γ × α → List β} (hf : IsPolyTime f) :
    IsPolyTime (fun p : γ × List α => p.2.flatMap fun a => f (p.1, a)) := by
  refine isPolyTime_of_eq ((isPolyTime_mapWithEnv hf).comp isPolyTime_flatten) fun ⟨env, l⟩ => ?_
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [Function.comp_apply, List.map_cons, List.flatten_cons, List.flatMap_cons] at ih ⊢
      rw [ih]

private theorem foldl_all_step {γ α : Type} (p : γ × α → Bool) (l : List α) (env : γ) (b : Bool) :
    l.foldl (fun (st : γ × Bool) a => (st.1, st.2 && p (st.1, a))) (env, b) =
      (env, b && l.all fun a => p (env, a)) := by
  induction l generalizing b with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]

/-- **`List.all` with environment is polynomial-time.** -/
theorem isPolyTime_allWithEnv {γ α : Type} [BitstringEncoding γ] [BitstringEncoding α]
    [Inhabited α] {p : γ × α → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun x : γ × List α => x.2.all fun a => p (x.1, a)) := by
  have hstep : IsPolyTime (fun q : (γ × Bool) × α =>
      (q.1.1, q.1.2 && p (q.1.1, q.2))) :=
    isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
      ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_snd)
        ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst) isPolyTime_snd).comp hp)).comp
          isPolyTime_and)
  let B : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨env, b⟩ l i _ => by
    rw [foldl_all_step, length_bitEncode_pair, bitEncode_bool, List.length_singleton]
    have h1 : (bitEncode env).length ≤ (bitEncode ((env, b), l)).length := by
      rw [length_bitEncode_pair, length_bitEncode_pair]; omega
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hprep : IsPolyTime (fun x : γ × List α => ((x.1, true), x.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const true)) isPolyTime_snd
  refine isPolyTime_of_eq ((hprep.comp hfold).comp isPolyTime_snd) fun ⟨env, l⟩ => ?_
  simp [foldl_all_step]

private theorem foldl_zip_step {α β : Type} [Inhabited β] (l₁ : List α) (l₂ : List β)
    (acc : List (α × β)) :
    l₁.foldl (fun (st : List β × List (α × β)) a =>
      if st.1.isEmpty then st else (st.1.tail, (a, st.1.headD default) :: st.2)) (l₂, acc) =
      (l₂.drop l₁.length, (l₁.zip l₂).reverse ++ acc) := by
  induction l₁ generalizing l₂ acc with
  | nil => simp
  | cons a t ih =>
    cases l₂ with
    | nil =>
      simp only [List.foldl_cons, List.isEmpty_nil, ite_true, List.drop_nil, List.zip_nil_right,
        List.reverse_nil, List.nil_append]
      have h := ih [] acc
      simpa using h
    | cons b u =>
      simp only [List.foldl_cons, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons,
        List.headD_cons, List.length_cons, List.drop_succ_cons, List.zip_cons_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih u ((a, b) :: acc)

private theorem length_bitEncode_zip_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (l₁ : List α) (l₂ : List β) :
    (bitEncode (l₁.zip l₂)).length ≤ 2 * (bitEncode l₁).length + (bitEncode l₂).length := by
  induction l₁ generalizing l₂ with
  | nil => simp [bitEncode_nil]
  | cons a t ih =>
    cases l₂ with
    | nil => simp [bitEncode_nil]
    | cons b u =>
      simp only [List.zip_cons_cons, length_bitEncode_cons, length_bitEncode_pair]
      have := ih u
      omega

/-- **`List.zip` is polynomial-time.** -/
theorem isPolyTime_zip {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    [Inhabited α] [Inhabited β] :
    IsPolyTime (fun p : List α × List β => p.1.zip p.2) := by
  have hstep : IsPolyTime (fun q : (List β × List (α × β)) × α =>
      if q.1.1.isEmpty then q.1
      else (q.1.1.tail, (q.2, q.1.1.headD default) :: q.1.2)) :=
    isPolyTime_ite
      ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_isEmpty)
      isPolyTime_fst
      (isPolyTime_pair
        ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_tail)
        ((isPolyTime_pair
          (isPolyTime_pair isPolyTime_snd
            ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
              (isPolyTime_const default)).comp isPolyTime_headD))
          (isPolyTime_fst.comp isPolyTime_snd)).comp isPolyTime_cons))
  let B : Polynomial ℕ := Polynomial.C 6 * Polynomial.X + Polynomial.C 1
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨l₂, acc⟩ l₁ i _ => by
    rw [foldl_zip_step, length_bitEncode_pair, bitEncode_append, List.length_append,
      length_bitEncode_reverse]
    set N := (bitEncode ((l₂, acc), l₁)).length
    have hN_eq : N = 2 * (2 * (bitEncode l₂).length + 1 + (bitEncode acc).length) + 1 +
        (bitEncode l₁).length := by simp only [N, length_bitEncode_pair]
    have hN_l₂ : (bitEncode l₂).length ≤ N := by omega
    have hN_acc : (bitEncode acc).length ≤ N := by omega
    have hN_l₁ : (bitEncode l₁).length ≤ N := by omega
    have hdrop : (bitEncode (l₂.drop (l₁.take i).length)).length ≤ N := by
      have : ∀ (k : ℕ) (xs : List β), (bitEncode (xs.drop k)).length ≤ (bitEncode xs).length := by
        intro k
        induction k with
        | zero => intro xs; simp
        | succ k ihk =>
          intro xs; cases xs with
          | nil => simp
          | cons _ t =>
            simp only [List.drop_succ_cons]
            exact (ihk t).trans (by rw [length_bitEncode_cons]; omega)
      exact (this _ l₂).trans hN_l₂
    have hzip : (bitEncode ((l₁.take i).zip l₂)).length ≤ 3 * N := by
      have := length_bitEncode_zip_le (l₁.take i) l₂
      have := length_bitEncode_take_le l₁ i
      omega
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hprep : IsPolyTime (fun p : List α × List β => ((p.2, ([] : List (α × β))), p.1)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_snd (isPolyTime_const ([] : List (α × β))))
      isPolyTime_fst
  refine isPolyTime_of_eq (((hprep.comp hfold).comp isPolyTime_snd).comp isPolyTime_reverse)
    fun ⟨l₁, l₂⟩ => ?_
  simp only [Function.comp_apply, foldl_zip_step, List.append_nil, List.reverse_reverse]

/-! ### Natural-number arithmetic (`succ`, `add`, `sub`, `le`, `lt`, `mul`, `divMod`, `log2`) -/

private theorem bitsToNat_append_singleton (xs : List Bool) (d : Bool) :
    bitsToNat (xs ++ [d]) = bitsToNat xs + 2 ^ xs.length * (if d then 1 else 0) := by
  induction xs with
  | nil => cases d <;> simp [bitsToNat]
  | cons x xs ih =>
    simp only [List.cons_append, bitsToNat_cons, List.length_cons, ih, Nat.pow_succ]
    cases x <;> cases d <;> simp <;> ring

private def bitsSuccStep (st : Bool × List Bool) (b : Bool) : Bool × List Bool :=
  (b && st.1, xor b st.1 :: st.2)

private theorem foldl_bitsSuccStep (l : List Bool) :
    ∀ (carry : Bool) (acc : List Bool),
      let r := l.foldl bitsSuccStep (carry, acc)
      bitsToNat ((if r.1 then true :: r.2 else r.2).reverse) =
        bitsToNat acc.reverse + 2 ^ acc.length * (bitsToNat l + if carry then 1 else 0) := by
  induction l with
  | nil =>
      intro carry acc
      cases carry <;> simp [bitsToNat, List.reverse_cons, bitsToNat_append_singleton,
        List.length_reverse]
  | cons b t ih =>
      intro carry acc
      simp only [List.foldl_cons, bitsSuccStep]
      have h := ih (b && carry) (xor b carry :: acc)
      dsimp only at h ⊢
      erw [h]
      rw [List.reverse_cons, bitsToNat_append_singleton, List.length_reverse,
        List.length_cons, Nat.pow_succ]
      simp only [bitsToNat_cons]
      cases b <;> cases carry <;> simp <;> ring

/-- **Successor `Nat.succ` is polynomial-time.** -/
theorem isPolyTime_natSucc : IsPolyTime (Nat.succ : ℕ → ℕ) := by
  have hstep : IsPolyTime (fun p : (Bool × List Bool) × Bool => bitsSuccStep p.1 p.2) :=
    isPolyTime_pair
      ((isPolyTime_pair isPolyTime_snd (isPolyTime_fst.comp isPolyTime_fst)).comp isPolyTime_and)
      ((isPolyTime_pair
        ((isPolyTime_pair isPolyTime_snd (isPolyTime_fst.comp isPolyTime_fst)).comp isPolyTime_xor)
        (isPolyTime_fst.comp isPolyTime_snd)).comp isPolyTime_cons)
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨c, acc⟩ l i _ => by
    have hlen_acc : ∀ (xs : List Bool) (c0 : Bool) (a0 : List Bool),
        (xs.foldl bitsSuccStep (c0, a0)).2.length = a0.length + xs.length := by
      intro xs
      induction xs with
      | nil => intro c0 a0; simp
      | cons b t ih => intro c0 a0; simp [bitsSuccStep, ih]; omega
    rw [length_bitEncode_pair, bitEncode_bool, List.length_singleton, length_bitEncode_list_bool,
      hlen_acc]
    have h1 : 3 * acc.length ≤ (bitEncode ((c, acc), l)).length := by
      rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_list_bool]; omega
    have h2 : 3 * (l.take i).length ≤ (bitEncode ((c, acc), l)).length := by
      have : (l.take i).length ≤ l.length := by simp
      rw [length_bitEncode_pair, length_bitEncode_list_bool]; omega
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hpost : IsPolyTime (fun r : Bool × List Bool =>
      bitsToNat (if r.1 then true :: r.2 else r.2).reverse) :=
    ((isPolyTime_ite isPolyTime_fst
      ((isPolyTime_pair (isPolyTime_const true) isPolyTime_snd).comp isPolyTime_cons)
      isPolyTime_snd).comp isPolyTime_reverse).comp isPolyTime_bitsToNat
  have hprep : IsPolyTime (fun n : ℕ => ((true, ([] : List Bool)), Computability.encodeNat n)) :=
    isPolyTime_pair (isPolyTime_const (true, ([] : List Bool))) isPolyTime_encodeNatBits
  refine isPolyTime_of_eq ((hprep.comp hfold).comp hpost) fun n => ?_
  have h := foldl_bitsSuccStep (Computability.encodeNat n) true []
  simpa [bitsToNat] using h

private theorem foldl_length_step {α : Type} (l : List α) (k : ℕ) :
    l.foldl (fun n _ => n + 1) k = k + l.length := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih => simp [ih]; omega

/-- **`List.length` is polynomial-time.** -/
theorem isPolyTime_length {α : Type} [BitstringEncoding α] [Inhabited α] :
    IsPolyTime (List.length : List α → ℕ) := by
  have hstep : IsPolyTime (fun p : ℕ × α => p.1 + 1) := isPolyTime_fst.comp isPolyTime_natSucc
  let B : Polynomial ℕ := Polynomial.X + Polynomial.C 1
  have hfold := isPolyTime_foldl_poly hstep B (fun k l i _ => by
    rw [foldl_length_step, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have hkl : (k + (l.take i).length).size ≤ k.size + (l.take i).length := by
      have : ∀ n : ℕ, (k + n).size ≤ k.size + n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have hsucc : (k + n + 1).size ≤ (k + n).size + 1 := by
            rw [Nat.size_le]
            have hlt := Nat.lt_size_self (k + n)
            have hpow : 2 ^ ((k + n).size + 1) = 2 * 2 ^ (k + n).size := by
              rw [Nat.pow_succ]; ring
            have hpos : 1 ≤ 2 ^ (k + n).size := Nat.one_le_two_pow
            omega
          rw [← Nat.add_assoc]; omega
      exact this _
    have hpair := length_bitEncode_pair k l
    rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode] at hpair
    have hlen_l := length_le_length_bitEncode_list l
    have htake : (l.take i).length ≤ l.length := by simp
    simp only [B, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega)
  refine isPolyTime_of_eq ((isPolyTime_pair (isPolyTime_const (0 : ℕ)) isPolyTime_id).comp hfold)
    fun l => ?_
  simp only [Function.comp_apply, id_eq]
  rw [foldl_length_step, Nat.zero_add]

private abbrev AddSt := (List Bool × List Bool) × (Bool × List Bool)

private def addStep (st : AddSt) (_ : Bool) : AddSt :=
  let x := st.1.1.headD false
  let y := st.1.2.headD false
  let c := st.2.1
  let sumBit := xor (xor x y) c
  let carry := (x && y) || (c && xor x y)
  ((st.1.1.tail, st.1.2.tail), (carry, sumBit :: st.2.2))

private theorem foldl_addStep (fuel : List Bool) :
    ∀ (la lb : List Bool) (c : Bool) (acc : List Bool),
      la.length ≤ fuel.length → lb.length ≤ fuel.length →
      let r := fuel.foldl addStep ((la, lb), (c, acc))
      bitsToNat ((if r.2.1 then true :: r.2.2 else r.2.2).reverse) =
        bitsToNat acc.reverse + 2 ^ acc.length *
          (bitsToNat la + bitsToNat lb + if c then 1 else 0) := by
  induction fuel with
  | nil =>
      intro la lb c acc hla hlb
      obtain rfl : la = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hla)
      obtain rfl : lb = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlb)
      cases c <;> simp [bitsToNat, List.reverse_cons, bitsToNat_append_singleton,
        List.length_reverse]
  | cons _ ft ih =>
      intro la lb c acc hla hlb
      simp only [List.foldl_cons, addStep]
      have hla' : la.tail.length ≤ ft.length := by cases la <;> simp at hla ⊢; omega
      have hlb' : lb.tail.length ≤ ft.length := by cases lb <;> simp at hlb ⊢; omega
      have h := ih la.tail lb.tail ((la.headD false && lb.headD false) ||
        (c && xor (la.headD false) (lb.headD false)))
        (xor (xor (la.headD false) (lb.headD false)) c :: acc) hla' hlb'
      dsimp only at h ⊢
      erw [h]
      rw [List.reverse_cons, bitsToNat_append_singleton, List.length_reverse,
        List.length_cons, Nat.pow_succ]
      have hda : bitsToNat la = 2 * bitsToNat la.tail + if la.headD false then 1 else 0 := by
        cases la <;> simp [bitsToNat]
      have hdb : bitsToNat lb = 2 * bitsToNat lb.tail + if lb.headD false then 1 else 0 := by
        cases lb <;> simp [bitsToNat]
      rw [hda, hdb]
      rcases Bool.eq_false_or_eq_true (la.headD false) with hba | hba <;>
        rcases Bool.eq_false_or_eq_true (lb.headD false) with hbb | hbb <;>
        cases c <;>
        simp only [hba, hbb, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.true_or, Bool.false_or, Bool.xor_true, Bool.xor_false, Bool.false_eq_true,
          ite_true, ite_false] <;> ring

private theorem foldl_addStep_len (fuel : List Bool) :
    ∀ (la lb : List Bool) (c : Bool) (acc : List Bool),
      let r := fuel.foldl addStep ((la, lb), (c, acc))
      r.1.1.length ≤ la.length ∧ r.1.2.length ≤ lb.length ∧
        r.2.2.length = acc.length + fuel.length := by
  induction fuel with
  | nil => intro la lb c acc; simp
  | cons _ ft ih =>
      intro la lb c acc
      simp only [List.foldl_cons, addStep]
      have h := ih la.tail lb.tail ((la.headD false && lb.headD false) ||
        (c && xor (la.headD false) (lb.headD false)))
        (xor (xor (la.headD false) (lb.headD false)) c :: acc)
      have h1 : la.tail.length ≤ la.length := by cases la <;> simp
      have h2 : lb.tail.length ≤ lb.length := by cases lb <;> simp
      simp only [List.length_cons] at h ⊢
      omega

/-- **Natural-number addition is polynomial-time.** -/
theorem isPolyTime_natAdd : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  have hx : IsPolyTime (fun q : AddSt × Bool => q.1.1.1.headD false) :=
    (isPolyTime_pair ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_fst)
      (isPolyTime_const false)).comp isPolyTime_headD
  have hy : IsPolyTime (fun q : AddSt × Bool => q.1.1.2.headD false) :=
    (isPolyTime_pair ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_snd)
      (isPolyTime_const false)).comp isPolyTime_headD
  have hc : IsPolyTime (fun q : AddSt × Bool => q.1.2.1) :=
    (isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_fst
  have hxy : IsPolyTime (fun q : AddSt × Bool => xor (q.1.1.1.headD false) (q.1.1.2.headD false)) :=
    (isPolyTime_pair hx hy).comp isPolyTime_xor
  have hsumBit : IsPolyTime (fun q : AddSt × Bool =>
      xor (xor (q.1.1.1.headD false) (q.1.1.2.headD false)) q.1.2.1) :=
    (isPolyTime_pair hxy hc).comp isPolyTime_xor
  have hcarry : IsPolyTime (fun q : AddSt × Bool =>
      (q.1.1.1.headD false && q.1.1.2.headD false) ||
        (q.1.2.1 && xor (q.1.1.1.headD false) (q.1.1.2.headD false))) :=
    (isPolyTime_pair ((isPolyTime_pair hx hy).comp isPolyTime_and)
      ((isPolyTime_pair hc hxy).comp isPolyTime_and)).comp isPolyTime_or
  have hstep : IsPolyTime (fun q : AddSt × Bool => addStep q.1 q.2) :=
    isPolyTime_pair
      (isPolyTime_pair (((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_fst).comp
        isPolyTime_tail)
        (((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_tail))
      (isPolyTime_pair hcarry
        ((isPolyTime_pair hsumBit ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_snd)).comp
          isPolyTime_cons))
  let B : Polynomial ℕ := Polynomial.C 12 * Polynomial.X + Polynomial.C 10
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨⟨la, lb⟩, ⟨c, acc⟩⟩ fuel i _ => by
    have hl := foldl_addStep_len (fuel.take i) la lb c acc
    rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair,
      length_bitEncode_list_bool, length_bitEncode_list_bool, bitEncode_bool,
      List.length_singleton, length_bitEncode_list_bool]
    have hN : (bitEncode (((la, lb), (c, acc)), fuel)).length =
        2 * (2 * (2 * (3 * la.length) + 1 + 3 * lb.length) + 1 + (3 + 3 * acc.length)) + 1 +
          3 * fuel.length := by
      simp only [length_bitEncode_pair, length_bitEncode_list_bool, bitEncode_bool,
        List.length_singleton]
    have hti : (fuel.take i).length ≤ fuel.length := by simp
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    set r := (fuel.take i).foldl addStep ((la, lb), (c, acc))
    change 2 * (2 * (3 * r.1.1.length) + 1 + 3 * r.1.2.length) + 1 +
      (2 * 1 + 1 + 3 * r.2.2.length) ≤ _
    omega)
  have hpost : IsPolyTime (fun r : AddSt =>
      bitsToNat (if r.2.1 then true :: r.2.2 else r.2.2).reverse) :=
    ((isPolyTime_ite (isPolyTime_snd.comp isPolyTime_fst)
      ((isPolyTime_pair (isPolyTime_const true) (isPolyTime_snd.comp isPolyTime_snd)).comp
        isPolyTime_cons)
      (isPolyTime_snd.comp isPolyTime_snd)).comp isPolyTime_reverse).comp isPolyTime_bitsToNat
  have hprep : IsPolyTime (fun p : ℕ × ℕ =>
      (((Computability.encodeNat p.1, Computability.encodeNat p.2), (false, ([] : List Bool))),
        Computability.encodeNat p.1 ++ Computability.encodeNat p.2)) :=
    isPolyTime_pair
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_fst.comp isPolyTime_encodeNatBits)
        (isPolyTime_snd.comp isPolyTime_encodeNatBits))
        (isPolyTime_const (false, ([] : List Bool))))
      ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_encodeNatBits)
        (isPolyTime_snd.comp isPolyTime_encodeNatBits)).comp isPolyTime_append)
  refine isPolyTime_of_eq ((hprep.comp hfold).comp hpost) fun ⟨a, b⟩ => ?_
  have h := foldl_addStep (Computability.encodeNat a ++ Computability.encodeNat b)
    (Computability.encodeNat a) (Computability.encodeNat b) false []
    (by simp) (by simp)
  simpa [bitsToNat] using h

private def subStep (st : AddSt) (_ : Bool) : AddSt :=
  let x := st.1.1.headD false
  let y := st.1.2.headD false
  let br := st.2.1
  let diffBit := xor (xor x y) br
  let borrow := (!x && (y || br)) || (y && br)
  ((st.1.1.tail, st.1.2.tail), (borrow, diffBit :: st.2.2))

private theorem foldl_subStep (fuel : List Bool) :
    ∀ (la lb : List Bool) (br : Bool) (acc : List Bool),
      la.length ≤ fuel.length → lb.length ≤ fuel.length →
      let r := fuel.foldl subStep ((la, lb), (br, acc))
      bitsToNat r.2.2.reverse + 2 ^ acc.length * (bitsToNat lb + if br then 1 else 0) =
        bitsToNat acc.reverse + 2 ^ acc.length * bitsToNat la +
          (if r.2.1 then 2 ^ (acc.length + fuel.length) else 0) ∧
      r.2.2.length = acc.length + fuel.length := by
  induction fuel with
  | nil =>
      intro la lb br acc hla hlb
      obtain rfl : la = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hla)
      obtain rfl : lb = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlb)
      cases br <;> simp [bitsToNat]
  | cons _ ft ih =>
      intro la lb br acc hla hlb
      simp only [List.foldl_cons, subStep]
      have hla' : la.tail.length ≤ ft.length := by cases la <;> simp at hla ⊢; omega
      have hlb' : lb.tail.length ≤ ft.length := by cases lb <;> simp at hlb ⊢; omega
      obtain ⟨h1, h2⟩ := ih la.tail lb.tail
        ((!(la.headD false) && (lb.headD false || br)) || (lb.headD false && br))
        (xor (xor (la.headD false) (lb.headD false)) br :: acc) hla' hlb'
      refine ⟨?_, by simp only [List.length_cons] at h2 ⊢; omega⟩
      rw [List.reverse_cons, bitsToNat_append_singleton, List.length_reverse,
        List.length_cons] at h1
      have hda : bitsToNat la = 2 * bitsToNat la.tail + if la.headD false then 1 else 0 := by
        cases la <;> simp [bitsToNat]
      have hdb : bitsToNat lb = 2 * bitsToNat lb.tail + if lb.headD false then 1 else 0 := by
        cases lb <;> simp [bitsToNat]
      rw [hda, hdb]
      have hp1 : 2 ^ (acc.length + 1) = 2 * 2 ^ acc.length := by rw [Nat.pow_succ]; ring
      have hp2 : acc.length + 1 + ft.length = acc.length + (ft.length + 1) := by omega
      rw [hp1, hp2] at h1
      simp only [List.length_cons]
      rcases Bool.eq_false_or_eq_true (la.headD false) with hba | hba <;>
        rcases Bool.eq_false_or_eq_true (lb.headD false) with hbb | hbb <;> cases br <;>
        simp only [hba, hbb, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.true_or, Bool.false_or, Bool.xor_true, Bool.xor_false, Bool.false_eq_true,
          ite_true, ite_false] at h1 ⊢ <;> linarith

private theorem bitsToNat_lt_two_pow (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b l ih =>
    have hp : 2 ^ (l.length + 1) = 2 * 2 ^ l.length := by rw [Nat.pow_succ]; ring
    simp only [bitsToNat_cons, List.length_cons, hp]
    cases b <;> simp <;> omega

private theorem foldl_subStep_len (fuel : List Bool) :
    ∀ (la lb : List Bool) (br : Bool) (acc : List Bool),
      let r := fuel.foldl subStep ((la, lb), (br, acc))
      r.1.1.length ≤ la.length ∧ r.1.2.length ≤ lb.length ∧
        r.2.2.length = acc.length + fuel.length := by
  induction fuel with
  | nil => intro la lb br acc; simp
  | cons _ ft ih =>
      intro la lb br acc
      simp only [List.foldl_cons, subStep]
      have h := ih la.tail lb.tail
        ((!(la.headD false) && (lb.headD false || br)) || (lb.headD false && br))
        (xor (xor (la.headD false) (lb.headD false)) br :: acc)
      have h1 : la.tail.length ≤ la.length := by cases la <;> simp
      have h2 : lb.tail.length ≤ lb.length := by cases lb <;> simp
      simp only [List.length_cons] at h ⊢
      omega

private theorem isPolyTime_subBorrowAux :
    IsPolyTime (fun p : ℕ × ℕ => (decide (p.1 < p.2), p.1 - p.2)) := by
  have hx : IsPolyTime (fun q : AddSt × Bool => q.1.1.1.headD false) :=
    (isPolyTime_pair ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_fst)
      (isPolyTime_const false)).comp isPolyTime_headD
  have hy : IsPolyTime (fun q : AddSt × Bool => q.1.1.2.headD false) :=
    (isPolyTime_pair ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_snd)
      (isPolyTime_const false)).comp isPolyTime_headD
  have hbr : IsPolyTime (fun q : AddSt × Bool => q.1.2.1) :=
    (isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_fst
  have hdiff : IsPolyTime (fun q : AddSt × Bool =>
      xor (xor (q.1.1.1.headD false) (q.1.1.2.headD false)) q.1.2.1) :=
    (isPolyTime_pair ((isPolyTime_pair hx hy).comp isPolyTime_xor) hbr).comp isPolyTime_xor
  have hborrow : IsPolyTime (fun q : AddSt × Bool =>
      (!(q.1.1.1.headD false) && (q.1.1.2.headD false || q.1.2.1)) ||
        (q.1.1.2.headD false && q.1.2.1)) :=
    (isPolyTime_pair
      ((isPolyTime_pair (hx.comp isPolyTime_not) ((isPolyTime_pair hy hbr).comp isPolyTime_or)).comp
        isPolyTime_and)
      ((isPolyTime_pair hy hbr).comp isPolyTime_and)).comp isPolyTime_or
  have hstep : IsPolyTime (fun q : AddSt × Bool => subStep q.1 q.2) :=
    isPolyTime_pair
      (isPolyTime_pair (((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_fst).comp
        isPolyTime_tail)
        (((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_tail))
      (isPolyTime_pair hborrow
        ((isPolyTime_pair hdiff ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_snd)).comp
          isPolyTime_cons))
  let B : Polynomial ℕ := Polynomial.C 12 * Polynomial.X + Polynomial.C 10
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨⟨la, lb⟩, ⟨br, acc⟩⟩ fuel i _ => by
    have hl := foldl_subStep_len (fuel.take i) la lb br acc
    rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair,
      length_bitEncode_list_bool, length_bitEncode_list_bool, bitEncode_bool,
      List.length_singleton, length_bitEncode_list_bool]
    have hN : (bitEncode (((la, lb), (br, acc)), fuel)).length =
        2 * (2 * (2 * (3 * la.length) + 1 + 3 * lb.length) + 1 + (3 + 3 * acc.length)) + 1 +
          3 * fuel.length := by
      simp only [length_bitEncode_pair, length_bitEncode_list_bool, bitEncode_bool,
        List.length_singleton]
    have hti : (fuel.take i).length ≤ fuel.length := by simp
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    set r := (fuel.take i).foldl subStep ((la, lb), (br, acc))
    change 2 * (2 * (3 * r.1.1.length) + 1 + 3 * r.1.2.length) + 1 +
      (2 * 1 + 1 + 3 * r.2.2.length) ≤ _
    omega)
  have hpost : IsPolyTime (fun r : AddSt =>
      (r.2.1, if r.2.1 then (0 : ℕ) else bitsToNat r.2.2.reverse)) :=
    isPolyTime_pair (isPolyTime_snd.comp isPolyTime_fst)
      (isPolyTime_ite (isPolyTime_snd.comp isPolyTime_fst)
        (isPolyTime_const (0 : ℕ))
        (((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_reverse).comp isPolyTime_bitsToNat))
  have hprep : IsPolyTime (fun p : ℕ × ℕ =>
      (((Computability.encodeNat p.1, Computability.encodeNat p.2), (false, ([] : List Bool))),
        Computability.encodeNat p.1 ++ Computability.encodeNat p.2)) :=
    isPolyTime_pair
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_fst.comp isPolyTime_encodeNatBits)
        (isPolyTime_snd.comp isPolyTime_encodeNatBits))
        (isPolyTime_const (false, ([] : List Bool))))
      ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_encodeNatBits)
        (isPolyTime_snd.comp isPolyTime_encodeNatBits)).comp isPolyTime_append)
  refine isPolyTime_of_eq ((hprep.comp hfold).comp hpost) fun ⟨a, b⟩ => ?_
  obtain ⟨h1, h2⟩ := foldl_subStep (Computability.encodeNat a ++ Computability.encodeNat b)
    (Computability.encodeNat a) (Computability.encodeNat b) false []
    (by simp) (by simp)
  set r := (Computability.encodeNat a ++ Computability.encodeNat b).foldl subStep
    ((Computability.encodeNat a, Computability.encodeNat b), (false, []))
  simp only [bitsToNat_encodeNat, bitsToNat_nil, List.reverse_nil, List.length_nil, pow_zero,
    Nat.one_mul, Nat.zero_add, Bool.false_eq_true, ite_false, Nat.add_zero] at h1 h2
  have hlt_pow : bitsToNat r.2.2.reverse < 2 ^ r.2.2.length := by
    simpa [List.length_reverse] using bitsToNat_lt_two_pow r.2.2.reverse
  rw [h2] at hlt_pow
  cases hbr : r.2.1 with
  | true =>
    simp only [hbr, ite_true] at h1
    have hab : a < b := by omega
    change (r.2.1, if r.2.1 = true then 0 else bitsToNat r.2.2.reverse) = (decide (a < b), a - b)
    simp [hbr, hab, Nat.sub_eq_zero_of_le (Nat.le_of_lt hab)]
  | false =>
    simp only [hbr, Bool.false_eq_true, ite_false, Nat.add_zero] at h1
    have hab : ¬ a < b := by omega
    change (r.2.1, if r.2.1 = true then 0 else bitsToNat r.2.2.reverse) = (decide (a < b), a - b)
    simp only [hbr, hab, decide_false, Bool.false_eq_true, ite_false]
    congr 1; omega

/-- **Natural-number truncated subtraction is polynomial-time.** -/
theorem isPolyTime_natSub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) :=
  isPolyTime_subBorrowAux.comp isPolyTime_snd

/-- **Natural-number `<` comparison is polynomial-time.** -/
theorem isPolyTime_natLt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
  isPolyTime_subBorrowAux.comp isPolyTime_fst

/-- **Natural-number `≤` comparison is polynomial-time.** -/
theorem isPolyTime_natLe : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine isPolyTime_of_eq
    (((isPolyTime_pair isPolyTime_snd isPolyTime_fst).comp isPolyTime_natLt).comp isPolyTime_not)
    fun ⟨a, b⟩ => ?_
  by_cases h : a ≤ b
  · simp [h]
  · simp [h]; omega

private theorem foldl_mul_step (l : List Bool) :
    ∀ (acc sh : ℕ),
      l.foldl (fun (st : ℕ × ℕ) bit => (if bit then st.1 + st.2 else st.1, st.2 + st.2))
        (acc, sh) = (acc + bitsToNat l * sh, 2 ^ l.length * sh) := by
  induction l with
  | nil => intro acc sh; simp [bitsToNat]
  | cons bit t ih =>
    intro acc sh
    simp only [List.foldl_cons, ih, bitsToNat_cons, List.length_cons, Nat.pow_succ]
    cases bit <;> simp only [Bool.false_eq_true, ite_true, ite_false, Nat.add_zero,
      Prod.mk.injEq] <;> constructor <;> ring

private theorem size_le_add_of_le_pow_mul (n k m : ℕ) (h : n ≤ 2 ^ k * m) :
    n.size ≤ k + m.size := by
  by_cases hm : m = 0
  · subst hm
    have hn : n = 0 := by simpa using h
    subst hn; simp
  · rw [Nat.size_le]
    have hlt := Nat.lt_size_self m
    have hpow : 2 ^ (k + m.size) = 2 ^ k * 2 ^ m.size := Nat.pow_add 2 k m.size
    rw [hpow]
    have h1 : 2 ^ k * m < 2 ^ k * 2 ^ m.size :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos k)
    omega

/-- **Natural-number multiplication is polynomial-time.** -/
theorem isPolyTime_natMul : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hstep : IsPolyTime (fun q : (ℕ × ℕ) × Bool =>
      (if q.2 then q.1.1 + q.1.2 else q.1.1, q.1.2 + q.1.2)) :=
    isPolyTime_pair
      (isPolyTime_ite isPolyTime_snd (isPolyTime_fst.comp isPolyTime_natAdd)
        (isPolyTime_fst.comp isPolyTime_fst))
      ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_snd)
        (isPolyTime_fst.comp isPolyTime_snd)).comp isPolyTime_natAdd)
  let B : Polynomial ℕ := Polynomial.C 6 * Polynomial.X + Polynomial.C 4
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨acc, sh⟩ l i _ => by
    rw [foldl_mul_step, length_bitEncode_pair,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    set N := (bitEncode ((acc, sh), l)).length
    have hN_eq : N = 2 * (2 * acc.size + 1 + sh.size) + 1 + 3 * l.length := by
      simp only [N, length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
        length_bitEncode_list_bool]
    have hacc : acc.size ≤ N := by omega
    have hsh : sh.size ≤ N := by omega
    have hl : (l.take i).length ≤ N := by
      have : (l.take i).length ≤ l.length := by simp
      omega
    have hsh' : (2 ^ (l.take i).length * sh).size ≤ (l.take i).length + sh.size :=
      size_le_add_of_le_pow_mul _ _ _ le_rfl
    have hacc' : (acc + bitsToNat (l.take i) * sh).size ≤
        acc.size + (l.take i).length + sh.size + 1 := by
      rw [Nat.size_le]
      have h1 := Nat.lt_size_self acc
      have h2 := bitsToNat_lt_two_pow (l.take i)
      have h3 := Nat.lt_size_self sh
      have hprod : bitsToNat (l.take i) * sh < 2 ^ ((l.take i).length + sh.size) := by
        rw [Nat.pow_add]
        exact Nat.mul_lt_mul'' h2 h3
      have hle1 : 2 ^ acc.size ≤ 2 ^ (acc.size + (l.take i).length + sh.size) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle2 : 2 ^ ((l.take i).length + sh.size) ≤
          2 ^ (acc.size + (l.take i).length + sh.size) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp : 2 ^ (acc.size + (l.take i).length + sh.size + 1) =
          2 * 2 ^ (acc.size + (l.take i).length + sh.size) := by rw [Nat.pow_succ]; ring
      omega
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hprep : IsPolyTime (fun p : ℕ × ℕ => (((0 : ℕ), p.2), Computability.encodeNat p.1)) :=
    isPolyTime_pair (isPolyTime_pair (isPolyTime_const (0 : ℕ)) isPolyTime_snd)
      (isPolyTime_fst.comp isPolyTime_encodeNatBits)
  refine isPolyTime_of_eq ((hprep.comp hfold).comp isPolyTime_fst) fun ⟨a, b⟩ => ?_
  simp [foldl_mul_step]

private abbrev DivSt := ℕ × (ℕ × ℕ)

private def divStep (st : DivSt) (bit : Bool) : DivSt :=
  let b := st.1
  let q := st.2.1
  let r1 := st.2.2 + st.2.2 + if bit then 1 else 0
  if decide (b ≤ r1) then (b, (q + q + 1, r1 - b)) else (b, (q + q, r1))

private theorem foldl_divStep (bits : List Bool) :
    ∀ (b q r : ℕ), 0 < b → r < b →
      let st := bits.foldl divStep (b, (q, r))
      st.1 = b ∧ st.2.2 < b ∧
        st.2.1 * b + st.2.2 = (q * b + r) * 2 ^ bits.length + bitsToNat bits.reverse := by
  induction bits with
  | nil => intro b q r _ hr; simp [bitsToNat, hr]
  | cons bit t ih =>
      intro b q r hb hr
      simp only [List.foldl_cons, divStep]
      set r1 := r + r + if bit then 1 else 0
      have hr1_lt : r1 < 2 * b := by cases bit <;> simp [r1] <;> omega
      by_cases hle : b ≤ r1
      · simp only [hle, decide_true, ite_true]
        obtain ⟨h1, h2, h3⟩ := ih b (q + q + 1) (r1 - b) hb (by omega)
        refine ⟨h1, h2, ?_⟩
        rw [h3, List.reverse_cons, bitsToNat_append_singleton, List.length_reverse,
          List.length_cons, Nat.pow_succ]
        have hstep : (q + q + 1) * b + (r1 - b) = 2 * (q * b + r) + if bit then 1 else 0 := by
          have : (q + q + 1) * b = 2 * (q * b) + b := by ring
          omega
        rw [hstep]
        ring
      · simp only [hle, decide_false, Bool.false_eq_true, ite_false]
        obtain ⟨h1, h2, h3⟩ := ih b (q + q) r1 hb (by omega)
        refine ⟨h1, h2, ?_⟩
        rw [h3, List.reverse_cons, bitsToNat_append_singleton, List.length_reverse,
          List.length_cons, Nat.pow_succ]
        have hstep : (q + q) * b + r1 = 2 * (q * b + r) + if bit then 1 else 0 := by
          have : (q + q) * b = 2 * (q * b) := by ring
          omega
        rw [hstep]
        ring

private theorem foldl_divStep_bound (bits : List Bool) :
    ∀ (b q r : ℕ),
      let st := bits.foldl divStep (b, (q, r))
      st.1 = b ∧ st.2.1 ≤ 2 ^ bits.length * (q + 1) ∧ st.2.2 ≤ 2 ^ bits.length * (r + 1) := by
  induction bits with
  | nil => intro b q r; simp
  | cons bit t ih =>
      intro b q r
      simp only [List.foldl_cons, divStep, List.length_cons, Nat.pow_succ]
      set r1 := r + r + if bit then 1 else 0
      by_cases hle : b ≤ r1
      · simp only [hle, decide_true, ite_true]
        obtain ⟨h1, h2, h3⟩ := ih b (q + q + 1) (r1 - b)
        refine ⟨h1, ?_, ?_⟩
        · calc _ ≤ 2 ^ t.length * (q + q + 1 + 1) := h2
            _ = 2 ^ t.length * 2 * (q + 1) := by ring
        · calc _ ≤ 2 ^ t.length * (r1 - b + 1) := h3
            _ ≤ 2 ^ t.length * (2 * (r + 1)) :=
              Nat.mul_le_mul_left _ (by cases bit <;> simp [r1] <;> omega)
            _ = 2 ^ t.length * 2 * (r + 1) := by ring
      · simp only [hle, decide_false, Bool.false_eq_true, ite_false]
        obtain ⟨h1, h2, h3⟩ := ih b (q + q) r1
        refine ⟨h1, ?_, ?_⟩
        · calc _ ≤ 2 ^ t.length * (q + q + 1) := h2
            _ ≤ 2 ^ t.length * (2 * (q + 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 ^ t.length * 2 * (q + 1) := by ring
        · calc _ ≤ 2 ^ t.length * (r1 + 1) := h3
            _ ≤ 2 ^ t.length * (2 * (r + 1)) :=
              Nat.mul_le_mul_left _ (by cases bit <;> simp [r1] <;> omega)
            _ = 2 ^ t.length * 2 * (r + 1) := by ring

/-- **Natural-number Euclidean division and remainder `(a, b) ↦ (a / b, a % b)` is
polynomial-time.** -/
theorem isPolyTime_natDivMod : IsPolyTime (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2)) := by
  have hb : IsPolyTime (fun x : DivSt × Bool => x.1.1) := isPolyTime_fst.comp isPolyTime_fst
  have hq : IsPolyTime (fun x : DivSt × Bool => x.1.2.1) :=
    (isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_fst
  have hr : IsPolyTime (fun x : DivSt × Bool => x.1.2.2) :=
    (isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_snd
  have hr1 : IsPolyTime (fun x : DivSt × Bool =>
      x.1.2.2 + x.1.2.2 + if x.2 then 1 else 0) :=
    (isPolyTime_pair ((isPolyTime_pair hr hr).comp isPolyTime_natAdd)
      (isPolyTime_ite isPolyTime_snd (isPolyTime_const (1 : ℕ)) (isPolyTime_const (0 : ℕ)))).comp
      isPolyTime_natAdd
  have hq2 : IsPolyTime (fun x : DivSt × Bool => x.1.2.1 + x.1.2.1) :=
    (isPolyTime_pair hq hq).comp isPolyTime_natAdd
  have hstep : IsPolyTime (fun x : DivSt × Bool => divStep x.1 x.2) :=
    isPolyTime_ite
      ((isPolyTime_pair hb hr1).comp isPolyTime_natLe)
      (isPolyTime_pair hb
        (isPolyTime_pair
          ((isPolyTime_pair hq2 (isPolyTime_const (1 : ℕ))).comp isPolyTime_natAdd)
          ((isPolyTime_pair hr1 hb).comp isPolyTime_natSub)))
      (isPolyTime_pair hb (isPolyTime_pair hq2 hr1))
  let B : Polynomial ℕ := Polynomial.C 12 * Polynomial.X + Polynomial.C 12
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨b, ⟨q, r⟩⟩ bits i _ => by
    obtain ⟨h1, h2, h3⟩ := foldl_divStep_bound (bits.take i) b q r
    rw [length_bitEncode_pair, length_bitEncode_pair,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode, h1]
    set N := (bitEncode ((b, (q, r)), bits)).length
    have hN_eq : N = 2 * (2 * b.size + 1 + (2 * q.size + 1 + r.size)) + 1 + 3 * bits.length := by
      simp only [N, length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
        length_bitEncode_list_bool]
    have hb_le : b.size ≤ N := by omega
    have hq_le : q.size ≤ N := by omega
    have hr_le : r.size ≤ N := by omega
    have hbits_le : (bits.take i).length ≤ N := by
      have : (bits.take i).length ≤ bits.length := by simp
      omega
    have hq1_sz : (q + 1).size ≤ q.size + 1 := by
      rw [Nat.size_le]
      have hlt := Nat.lt_size_self q
      have hpos : 1 ≤ 2 ^ q.size := Nat.one_le_two_pow
      have hp : 2 ^ (q.size + 1) = 2 * 2 ^ q.size := by rw [Nat.pow_succ]; ring
      omega
    have hr1_sz : (r + 1).size ≤ r.size + 1 := by
      rw [Nat.size_le]
      have hlt := Nat.lt_size_self r
      have hpos : 1 ≤ 2 ^ r.size := Nat.one_le_two_pow
      have hp : 2 ^ (r.size + 1) = 2 * 2 ^ r.size := by rw [Nat.pow_succ]; ring
      omega
    have hq'_le : ((bits.take i).foldl divStep (b, (q, r))).2.1.size ≤
        (bits.take i).length + q.size + 1 :=
      (size_le_add_of_le_pow_mul _ _ _ h2).trans (by omega)
    have hr'_le : ((bits.take i).foldl divStep (b, (q, r))).2.2.size ≤
        (bits.take i).length + r.size + 1 :=
      (size_le_add_of_le_pow_mul _ _ _ h3).trans (by omega)
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change 2 * b.size + 1 + (2 * ((bits.take i).foldl divStep (b, (q, r))).2.1.size + 1 +
      ((bits.take i).foldl divStep (b, (q, r))).2.2.size) ≤ _
    omega)
  have hprep : IsPolyTime (fun p : ℕ × ℕ =>
      ((p.2, ((0 : ℕ), (0 : ℕ))), (Computability.encodeNat p.1).reverse)) :=
    isPolyTime_pair
      (isPolyTime_pair isPolyTime_snd (isPolyTime_const ((0 : ℕ), (0 : ℕ))))
      ((isPolyTime_fst.comp isPolyTime_encodeNatBits).comp isPolyTime_reverse)
  have hcore := (hprep.comp hfold).comp isPolyTime_snd
  refine isPolyTime_of_eq
    (isPolyTime_ite
      ((isPolyTime_pair isPolyTime_snd (isPolyTime_const (0 : ℕ))).comp isPolyTime_beq)
      (isPolyTime_pair (isPolyTime_const (0 : ℕ)) isPolyTime_fst)
      hcore)
    fun ⟨a, b⟩ => ?_
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
    simp only [Function.comp_apply, hb0, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨_, hlt, heq⟩ := foldl_divStep (Computability.encodeNat a).reverse b 0 0 hbpos hbpos
    simp only [Nat.zero_mul, Nat.add_zero, List.reverse_reverse, bitsToNat_encodeNat] at heq
    set st := (Computability.encodeNat a).reverse.foldl divStep (b, (0, 0))
    have ha : a = st.2.1 * b + st.2.2 := by omega
    have hdiv : a / b = st.2.1 := by
      rw [ha, Nat.mul_comm st.2.1 b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmod : a % b = st.2.2 := by
      rw [ha, Nat.mul_comm st.2.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact Prod.ext hdiv.symm hmod.symm

/-- **Natural-number division is polynomial-time.** -/
theorem isPolyTime_natDiv : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) :=
  isPolyTime_natDivMod.comp isPolyTime_fst

/-- **Natural-number remainder is polynomial-time.** -/
theorem isPolyTime_natMod : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) :=
  isPolyTime_natDivMod.comp isPolyTime_snd

/-- **Binary logarithm `Nat.log 2` is polynomial-time.** -/
theorem isPolyTime_natLog2 : IsPolyTime (fun n : ℕ => Nat.log 2 n) := by
  refine isPolyTime_of_eq
    ((isPolyTime_pair (isPolyTime_encodeNatBits.comp isPolyTime_length)
      (isPolyTime_const (1 : ℕ))).comp isPolyTime_natSub)
    fun n => ?_
  simp only [Function.comp_apply, MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  by_cases h0 : n = 0
  · subst h0; simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero h0
    have hsz : n.size = Nat.log 2 n + 1 := by
      have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 h0
      have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
      have hle : n.size ≤ Nat.log 2 n + 1 := Nat.size_le.mpr h2
      have hge : Nat.log 2 n + 1 ≤ n.size := by
        by_contra hlt
        have hlt' : n.size ≤ Nat.log 2 n := by omega
        have h3 : n < 2 ^ n.size := Nat.lt_size_self n
        have h4 : 2 ^ n.size ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by omega) hlt'
        omega
      omega
    omega

/-! ### Indexed list access, `take`, `drop`, and bounded bitstring enumeration -/

private theorem foldl_take_step {α : Type} (l : List α) :
    ∀ (k : ℕ) (acc : List α),
      l.foldl (fun (st : ℕ × List α) a =>
        if decide (0 < st.1) then (st.1 - 1, a :: st.2) else st) (k, acc) =
        (k - l.length, (l.take k).reverse ++ acc) := by
  induction l with
  | nil => intro k acc; simp
  | cons a t ih =>
      intro k acc
      cases k with
      | zero =>
          simp only [List.foldl_cons, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false,
            ih, Nat.zero_sub, List.take_zero, List.reverse_nil, List.nil_append]
      | succ k =>
          simp only [List.foldl_cons, Nat.zero_lt_succ, decide_true, ite_true, Nat.add_sub_cancel,
            ih, List.length_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
            List.singleton_append]
          congr 1; omega

/-- **`List.take` is polynomial-time.** -/
theorem isPolyTime_take {α : Type} [BitstringEncoding α] [Inhabited α] :
    IsPolyTime (fun p : ℕ × List α => p.2.take p.1) := by
  have hstep : IsPolyTime (fun q : (ℕ × List α) × α =>
      if decide (0 < q.1.1) then (q.1.1 - 1, q.2 :: q.1.2) else q.1) :=
    isPolyTime_ite
      ((isPolyTime_pair (isPolyTime_const (0 : ℕ)) (isPolyTime_fst.comp isPolyTime_fst)).comp
        isPolyTime_natLt)
      (isPolyTime_pair
        ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst) (isPolyTime_const (1 : ℕ))).comp
          isPolyTime_natSub)
        ((isPolyTime_pair isPolyTime_snd (isPolyTime_fst.comp isPolyTime_snd)).comp
          isPolyTime_cons))
      isPolyTime_fst
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨k, acc⟩ l i _ => by
    rw [foldl_take_step, length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      bitEncode_append, List.length_append, length_bitEncode_reverse]
    set N := (bitEncode ((k, acc), l)).length
    have hN_eq : N = 2 * (2 * k.size + 1 + (bitEncode acc).length) + 1 + (bitEncode l).length := by
      simp only [N, length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have hk_le : (k - (l.take i).length).size ≤ k.size :=
      Nat.size_le_size (Nat.sub_le k _)
    have hkN : k.size ≤ N := by omega
    have haccN : (bitEncode acc).length ≤ N := by omega
    have hlN : (bitEncode ((l.take i).take k)).length ≤ N := by
      have h1 := length_bitEncode_take_le (l.take i) k
      have h2 := length_bitEncode_take_le l i
      omega
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hprep : IsPolyTime (fun p : ℕ × List α => ((p.1, ([] : List α)), p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const ([] : List α))) isPolyTime_snd
  refine isPolyTime_of_eq (((hprep.comp hfold).comp isPolyTime_snd).comp isPolyTime_reverse)
    fun ⟨k, l⟩ => ?_
  change (l.foldl (fun (st : ℕ × List α) a =>
      if decide (0 < st.1) then (st.1 - 1, a :: st.2) else st) (k, [])).2.reverse = l.take k
  rw [foldl_take_step]; simp

private theorem foldl_drop_step {α : Type} (l : List α) :
    ∀ (k : ℕ) (acc : List α),
      l.foldl (fun (st : ℕ × List α) a =>
        if decide (0 < st.1) then (st.1 - 1, st.2) else (0, a :: st.2)) (k, acc) =
        (k - l.length, (l.drop k).reverse ++ acc) := by
  induction l with
  | nil => intro k acc; simp
  | cons a t ih =>
      intro k acc
      cases k with
      | zero =>
          simp only [List.foldl_cons, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false,
            ih, Nat.zero_sub, List.drop_zero, List.reverse_cons, List.append_assoc,
            List.singleton_append]
      | succ k =>
          simp only [List.foldl_cons, Nat.zero_lt_succ, decide_true, ite_true, Nat.add_sub_cancel,
            ih, List.length_cons, List.drop_succ_cons]
          congr 1; omega

/-- **`List.drop` is polynomial-time.** -/
theorem isPolyTime_drop {α : Type} [BitstringEncoding α] [Inhabited α] :
    IsPolyTime (fun p : ℕ × List α => p.2.drop p.1) := by
  have hstep : IsPolyTime (fun q : (ℕ × List α) × α =>
      if decide (0 < q.1.1) then (q.1.1 - 1, q.1.2) else ((0 : ℕ), q.2 :: q.1.2)) :=
    isPolyTime_ite
      ((isPolyTime_pair (isPolyTime_const (0 : ℕ)) (isPolyTime_fst.comp isPolyTime_fst)).comp
        isPolyTime_natLt)
      (isPolyTime_pair
        ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst) (isPolyTime_const (1 : ℕ))).comp
          isPolyTime_natSub)
        (isPolyTime_fst.comp isPolyTime_snd))
      (isPolyTime_pair (isPolyTime_const (0 : ℕ))
        ((isPolyTime_pair isPolyTime_snd (isPolyTime_fst.comp isPolyTime_snd)).comp
          isPolyTime_cons))
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨k, acc⟩ l i _ => by
    rw [foldl_drop_step, length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      bitEncode_append, List.length_append, length_bitEncode_reverse]
    set N := (bitEncode ((k, acc), l)).length
    have hN_eq : N = 2 * (2 * k.size + 1 + (bitEncode acc).length) + 1 + (bitEncode l).length := by
      simp only [N, length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have hk_le : (k - (l.take i).length).size ≤ k.size :=
      Nat.size_le_size (Nat.sub_le k _)
    have hkN : k.size ≤ N := by omega
    have haccN : (bitEncode acc).length ≤ N := by omega
    have hdrop_le : ∀ (m : ℕ) (xs : List α),
        (bitEncode (xs.drop m)).length ≤ (bitEncode xs).length := by
      intro m
      induction m with
      | zero => intro xs; simp
      | succ m ihm =>
          intro xs; cases xs with
          | nil => simp
          | cons _ t =>
            simp only [List.drop_succ_cons]
            exact (ihm t).trans (by rw [length_bitEncode_cons]; omega)
    have hlN : (bitEncode ((l.take i).drop k)).length ≤ N := by
      have h1 := hdrop_le k (l.take i)
      have h2 := length_bitEncode_take_le l i
      omega
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hprep : IsPolyTime (fun p : ℕ × List α => ((p.1, ([] : List α)), p.2)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst (isPolyTime_const ([] : List α))) isPolyTime_snd
  refine isPolyTime_of_eq (((hprep.comp hfold).comp isPolyTime_snd).comp isPolyTime_reverse)
    fun ⟨k, l⟩ => ?_
  change (l.foldl (fun (st : ℕ × List α) a =>
      if decide (0 < st.1) then (st.1 - 1, st.2) else (0, a :: st.2)) (k, [])).2.reverse = l.drop k
  rw [foldl_drop_step]; simp

/-- **Indexed element lookup `(l, i, d) ↦ l.getD i d` is polynomial-time.** -/
theorem isPolyTime_getD {α : Type} [BitstringEncoding α] [Inhabited α] :
    IsPolyTime (fun p : List α × ℕ × α => p.1.getD p.2.1 p.2.2) := by
  have hdrop : IsPolyTime (fun p : List α × ℕ × α => p.1.drop p.2.1) :=
    (isPolyTime_pair (isPolyTime_snd.comp isPolyTime_fst) isPolyTime_fst).comp isPolyTime_drop
  have h : IsPolyTime (fun p : List α × ℕ × α => (p.1.drop p.2.1).headD p.2.2) :=
    (isPolyTime_pair hdrop (isPolyTime_snd.comp isPolyTime_snd)).comp isPolyTime_headD
  refine isPolyTime_of_eq h fun ⟨l, i, d⟩ => ?_
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i => simp

/-- **All `2 ^ m` bitstrings of length `m`, in canonical order.** -/
def allBitstrings : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 =>
      let prev := allBitstrings m
      prev.map (false :: ·) ++ prev.map (true :: ·)

theorem length_allBitstrings (m : ℕ) : (allBitstrings m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [allBitstrings, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

theorem mem_allBitstrings {m : ℕ} {l : List Bool} :
    l ∈ allBitstrings m ↔ l.length = m := by
  induction m generalizing l with
  | zero => simp [allBitstrings]
  | succ m ih =>
      simp only [allBitstrings, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · simp [ih.mp hr]
        · simp [ih.mp hr]
      · intro hlen
        cases l with
        | nil => simp at hlen
        | cons b r =>
          have hr : r.length = m := by simpa using hlen
          cases b
          · exact Or.inl ⟨r, ih.mpr hr, rfl⟩
          · exact Or.inr ⟨r, ih.mpr hr, rfl⟩

theorem nodup_allBitstrings (m : ℕ) : (allBitstrings m).Nodup := by
  induction m with
  | zero => simp [allBitstrings]
  | succ m ih =>
      simp only [allBitstrings, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
        ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
      intro x hx1 y hy2 hxy
      rw [List.mem_map] at hx1 hy2
      obtain ⟨_, _, rfl⟩ := hx1
      obtain ⟨_, _, rfl⟩ := hy2
      simp at hxy

private theorem length_bitEncode_allBitstrings (m : ℕ) :
    (bitEncode (allBitstrings m)).length = 2 ^ m * (6 * m + 1) := by
  have h_all : ∀ (xs : List (List Bool)), (∀ r ∈ xs, r.length = m) →
      (bitEncode xs).length = xs.length * (6 * m + 1) := by
    intro xs hxs
    induction xs with
    | nil => simp [bitEncode_nil]
    | cons r t ih =>
      rw [length_bitEncode_cons, length_bitEncode_list_bool,
        hxs r List.mem_cons_self, ih (fun y hy => hxs y (List.mem_cons_of_mem r hy)),
        List.length_cons]
      ring
  rw [h_all (allBitstrings m) (fun r hr => mem_allBitstrings.mp hr), length_allBitstrings]

private theorem foldl_double_allBitstrings (u : List Bool) (k : ℕ) :
    u.foldl (fun (acc : List (List Bool)) _ =>
      acc.map (false :: ·) ++ acc.map (true :: ·)) (allBitstrings k) =
      allBitstrings (k + u.length) := by
  induction u generalizing k with
  | nil => simp
  | cons _ t ih =>
      simp only [List.foldl_cons, List.length_cons]
      change t.foldl _ (allBitstrings (k + 1)) = _
      rw [ih (k + 1)]
      congr 1; omega

/-- **Fixed-exponent power `n ↦ n ^ k` is polynomial-time.** -/
theorem isPolyTime_natPowConst (k : ℕ) : IsPolyTime (fun n : ℕ => n ^ k) := by
  induction k with
  | zero => exact isPolyTime_of_eq (isPolyTime_const (1 : ℕ)) (fun n => by simp)
  | succ k ih =>
    refine isPolyTime_of_eq ((isPolyTime_pair ih isPolyTime_id).comp isPolyTime_natMul)
      fun n => by simp [Nat.pow_succ]

/-- **Enumerating all `2 ^ (c * Nat.log 2 (x.length + 1))` bitstrings of length
`c * Nat.log 2 (x.length + 1)` is polynomial-time in `x`.** -/
theorem isPolyTime_allBitstrings_log (c : ℕ) :
    IsPolyTime (fun x : List Bool => allBitstrings (c * Nat.log 2 (x.length + 1))) := by
  have hlen_x : IsPolyTime (fun x : List Bool => c * Nat.log 2 (x.length + 1)) :=
    (isPolyTime_pair (isPolyTime_const c)
      (((isPolyTime_pair isPolyTime_length (isPolyTime_const (1 : ℕ))).comp
        isPolyTime_natAdd).comp isPolyTime_natLog2)).comp isPolyTime_natMul
  have hpad : IsPolyTime (fun x : List Bool =>
      (false :: x).flatMap (fun _ => List.replicate c false)) :=
    (isPolyTime_pair (isPolyTime_const false)
      ((isPolyTime_pair (isPolyTime_const false) isPolyTime_id).comp isPolyTime_cons)).comp
      (isPolyTime_flatMapWithEnv (isPolyTime_const (List.replicate c false)))
  have hunary : IsPolyTime (fun x : List Bool =>
      List.replicate (c * Nat.log 2 (x.length + 1)) false) := by
    refine isPolyTime_of_eq ((isPolyTime_pair hlen_x hpad).comp isPolyTime_take) fun x => ?_
    have hlog_le : Nat.log 2 (x.length + 1) ≤ x.length + 1 :=
      Nat.log_le_self 2 (x.length + 1)
    have hflat : ((false :: x).flatMap (fun _ => List.replicate c false)) =
        List.replicate (c * (x.length + 1)) false := by
      have h : ∀ (l : List Bool), l.flatMap (fun _ => List.replicate c false) =
          List.replicate (c * l.length) false := by
        intro l
        induction l with
        | nil => simp
        | cons _ t ih =>
          simp only [List.flatMap_cons, ih, List.length_cons, Nat.mul_add, Nat.mul_one,
            Nat.add_comm (c * t.length) c, List.replicate_add]
      simpa [List.length_cons] using h (false :: x)
    simp only [Function.comp_apply]
    rw [hflat, List.take_replicate, Nat.min_eq_left (Nat.mul_le_mul_left c hlog_le)]
  have hdouble : IsPolyTime (fun acc : List (List Bool) =>
      acc.map (false :: ·) ++ acc.map (true :: ·)) :=
    (isPolyTime_pair
      (isPolyTime_map ((isPolyTime_pair (isPolyTime_const false) isPolyTime_id).comp
        isPolyTime_cons))
      (isPolyTime_map ((isPolyTime_pair (isPolyTime_const true) isPolyTime_id).comp
        isPolyTime_cons))).comp isPolyTime_append
  have hcap : IsPolyTime (fun x : List Bool => (x.length + 1) ^ c) :=
    ((isPolyTime_pair isPolyTime_length (isPolyTime_const (1 : ℕ))).comp isPolyTime_natAdd).comp
      (isPolyTime_natPowConst c)
  have hmaxStrLen : IsPolyTime (fun x : List Bool => c * (x.length + 1)) :=
    (isPolyTime_pair (isPolyTime_const c)
      ((isPolyTime_pair isPolyTime_length (isPolyTime_const (1 : ℕ))).comp
        isPolyTime_natAdd)).comp isPolyTime_natMul
  let guardFn : List Bool × List (List Bool) → Bool := fun p =>
    decide (p.2.length ≤ (p.1.length + 1) ^ c) &&
      p.2.all (fun r => decide (r.length ≤ c * (p.1.length + 1)))
  have hguard : IsPolyTime guardFn :=
    (isPolyTime_pair
      ((isPolyTime_pair (isPolyTime_snd.comp isPolyTime_length)
        (isPolyTime_fst.comp hcap)).comp isPolyTime_natLe)
      ((isPolyTime_pair (isPolyTime_fst.comp hmaxStrLen) isPolyTime_snd).comp
        (isPolyTime_allWithEnv
          ((isPolyTime_pair (isPolyTime_snd.comp isPolyTime_length) isPolyTime_fst).comp
            isPolyTime_natLe)))).comp isPolyTime_and
  let stepFn : (List Bool × List (List Bool)) × Bool → List Bool × List (List Bool) := fun q =>
    (q.1.1, if guardFn q.1 then q.1.2.map (false :: ·) ++ q.1.2.map (true :: ·) else q.1.2)
  have hstep : IsPolyTime stepFn :=
    isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
      (isPolyTime_ite (isPolyTime_fst.comp hguard)
        ((isPolyTime_fst.comp isPolyTime_snd).comp hdouble)
        (isPolyTime_fst.comp isPolyTime_snd))
  -- Size bound on `stepFn`: at every step, either `acc` stayed equal to `s₀.2`, or it was produced
  -- by doubling a guarded `acc` whose length was `≤ (|x|+1)^c` and element lengths `≤ c*(|x|+1)`.
  have hstep_size : ∀ (x : List Bool) (acc : List (List Bool)) (b : Bool),
      (bitEncode (stepFn ((x, acc), b)).2).length ≤
        max (bitEncode acc).length
          (2 * (x.length + 1) ^ c * (6 * (c * (x.length + 1) + 1) + 1)) := by
    intro x acc b
    simp only [stepFn]
    cases hg : guardFn (x, acc) with
    | false => exact le_max_left _ _
    | true =>
      simp only [ite_true]
      refine le_trans ?_ (le_max_right _ _)
      simp only [guardFn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
      obtain ⟨hlen_acc, hall_acc⟩ := hg
      rw [bitEncode_append, List.length_append]
      have hm1 : (bitEncode (acc.map (false :: ·))).length ≤
          acc.length * (6 * (c * (x.length + 1) + 1) + 1) := by
        have h := length_bitEncode_map_le (false :: ·) (3 * (c * (x.length + 1) + 1)) acc
          (fun r hr => by
            rw [length_bitEncode_list_bool, List.length_cons]
            have := hall_acc r hr; omega)
        exact h.trans (Nat.mul_le_mul_left _ (by omega))
      have hm2 : (bitEncode (acc.map (true :: ·))).length ≤
          acc.length * (6 * (c * (x.length + 1) + 1) + 1) := by
        have h := length_bitEncode_map_le (true :: ·) (3 * (c * (x.length + 1) + 1)) acc
          (fun r hr => by
            rw [length_bitEncode_list_bool, List.length_cons]
            have := hall_acc r hr; omega)
        exact h.trans (Nat.mul_le_mul_left _ (by omega))
      have hmul : acc.length * (6 * (c * (x.length + 1) + 1) + 1) ≤
          (x.length + 1) ^ c * (6 * (c * (x.length + 1) + 1) + 1) :=
        Nat.mul_le_mul_right _ hlen_acc
      have h2eq : 2 * (x.length + 1) ^ c * (6 * (c * (x.length + 1) + 1) + 1) =
          (x.length + 1) ^ c * (6 * (c * (x.length + 1) + 1) + 1) +
            (x.length + 1) ^ c * (6 * (c * (x.length + 1) + 1) + 1) := by ring
      omega
  let B : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 +
      Polynomial.C 2 * (Polynomial.X + 1) ^ c *
        (Polynomial.C 6 * (Polynomial.C c * (Polynomial.X + 1) + 1) + 1)
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨x, acc⟩ u i _ => by
    have hinv : ∀ (l : List Bool),
        (l.foldl (fun st b => stepFn (st, b)) (x, acc)).1 = x ∧
        (bitEncode (l.foldl (fun st b => stepFn (st, b)) (x, acc)).2).length ≤
          max (bitEncode acc).length
            (2 * (x.length + 1) ^ c * (6 * (c * (x.length + 1) + 1) + 1)) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => exact ⟨rfl, le_max_left _ _⟩
      | append_singleton l b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases hprev : l.foldl (fun st b => stepFn (st, b)) (x, acc) with ⟨px, pacc⟩
        rw [hprev] at ih
        obtain ⟨rfl, hpacc⟩ := ih
        refine ⟨rfl, ?_⟩
        exact (hstep_size px pacc b).trans (max_le hpacc (le_max_right _ _))
    obtain ⟨hx_eq, hacc_le⟩ := hinv (u.take i)
    rw [length_bitEncode_pair, hx_eq]
    set N := (bitEncode ((x, acc), u)).length
    have hN_eq : N = 2 * (2 * (bitEncode x).length + 1 + (bitEncode acc).length) + 1 +
        (bitEncode u).length := by
      simp only [N, length_bitEncode_pair]
    have hxN : (bitEncode x).length ≤ N := by omega
    have haccN : (bitEncode acc).length ≤ N := by omega
    have hxlen : x.length ≤ N := by
      rw [length_bitEncode_list_bool] at hxN; omega
    have hpow_le : (x.length + 1) ^ c ≤ (N + 1) ^ c :=
      Nat.pow_le_pow_left (by omega) c
    have hlin_le : 6 * (c * (x.length + 1) + 1) + 1 ≤ 6 * (c * (N + 1) + 1) + 1 := by
      have := Nat.mul_le_mul_left c (show x.length + 1 ≤ N + 1 by omega); omega
    have hprod_le : 2 * (x.length + 1) ^ c * (6 * (c * (x.length + 1) + 1) + 1) ≤
        2 * (N + 1) ^ c * (6 * (c * (N + 1) + 1) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpow_le) hlin_le
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    have hmax_le : max (bitEncode acc).length
        (2 * (x.length + 1) ^ c * (6 * (c * (x.length + 1) + 1) + 1)) ≤
        N + 2 * (N + 1) ^ c * (6 * (c * (N + 1) + 1) + 1) := by
      exact max_le (by omega) (by omega)
    omega)
  have hprep : IsPolyTime (fun x : List Bool =>
      ((x, ([[]] : List (List Bool))), List.replicate (c * Nat.log 2 (x.length + 1)) false)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_id (isPolyTime_const ([[]] : List (List Bool))))
      hunary
  refine isPolyTime_of_eq ((hprep.comp hfold).comp isPolyTime_snd) fun x => ?_
  have hlog : 2 ^ (c * Nat.log 2 (x.length + 1)) ≤ (x.length + 1) ^ c := by
    have h1 : 2 ^ Nat.log 2 (x.length + 1) ≤ x.length + 1 := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ (c * Nat.log 2 (x.length + 1))
        = (2 ^ Nat.log 2 (x.length + 1)) ^ c := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ (x.length + 1) ^ c := Nat.pow_le_pow_left h1 c
  have hlog_lin : Nat.log 2 (x.length + 1) ≤ x.length + 1 :=
    Nat.log_le_self 2 (x.length + 1)
  have hrun : ∀ (k d : ℕ), k + d ≤ c * Nat.log 2 (x.length + 1) →
      (List.replicate d false).foldl (fun st b => stepFn (st, b)) (x, allBitstrings k) =
        (x, allBitstrings (k + d)) := by
    intro k d
    induction d generalizing k with
    | zero => intro _; simp
    | succ d ih =>
      intro hkd
      rw [List.replicate_succ, List.foldl_cons]
      have hguard_true : guardFn (x, allBitstrings k) = true := by
        simp only [guardFn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          length_allBitstrings]
        refine ⟨?_, fun r hr => ?_⟩
        · have hk_le : k ≤ c * Nat.log 2 (x.length + 1) := by omega
          exact (Nat.pow_le_pow_right (by omega) hk_le).trans hlog
        · rw [mem_allBitstrings.mp hr]
          have := Nat.mul_le_mul_left c hlog_lin
          omega
      simp only [stepFn, hguard_true, ite_true]
      change (List.replicate d false).foldl _ (x, allBitstrings (k + 1)) = _
      rw [ih (k + 1) (by omega)]
      congr 2; omega
  have := hrun 0 (c * Nat.log 2 (x.length + 1)) (by omega)
  simpa [allBitstrings] using congrArg Prod.snd this

end Cslib.Complexity.PolyTimeLib
