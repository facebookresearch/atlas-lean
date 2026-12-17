/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import Mathlib.Tactic.Ring

/-!
# Left folds and list operations in polynomial time

On types with polynomial-time decoding (`PolyDecode`):

* `isPolyTime_foldl`: a left fold `a ↦ (l a).foldl (step a) (init a)` is polynomial-time when
  `l`, `init` and the step are, and the accumulators reached have encodings of polynomially
  bounded length. It runs `foldStep`, which consumes one element per application, with
  `isPolyTime_iterate_start`.
* List operations: emptiness, head, tail, cons, append, `map`, `all`, `reverse`, `find?`, `zip`,
  unary length, and `take`, `drop` and `getD` at an index given in unary as a `List Unit`.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse StreamScan

/-! ### Encodings of lists -/

theorem encode_list_append {γ : Type} [BitstringEncoding γ] (l₁ l₂ : List γ) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  induction l₁ with
  | nil => simp [encode_nil]
  | cons x l ih => rw [List.cons_append, encode_cons, encode_cons, ih, List.append_assoc]

theorem length_encode_cons {γ : Type} [BitstringEncoding γ] (x : γ) (l : List γ) :
    (bitEncode (x :: l)).length = 2 * (bitEncode x).length + 1 + (bitEncode l).length := by
  rw [encode_cons, List.length_append, length_delimit]

theorem length_encode_le_of_mem {γ : Type} [BitstringEncoding γ] {x : γ} {l : List γ}
    (h : x ∈ l) : (bitEncode x).length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [length_encode_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

theorem length_encode_drop_le {γ : Type} [BitstringEncoding γ] (l : List γ) (k : ℕ) :
    (bitEncode (l.drop k)).length ≤ (bitEncode l).length := by
  conv_rhs => rw [← List.take_append_drop k l]
  rw [encode_list_append, List.length_append]
  omega

theorem length_encode_take_le {γ : Type} [BitstringEncoding γ] (l : List γ) (k : ℕ) :
    (bitEncode (l.take k)).length ≤ (bitEncode l).length := by
  conv_rhs => rw [← List.take_append_drop k l]
  rw [encode_list_append, List.length_append]
  omega

theorem length_encode_list_le {γ : Type} [BitstringEncoding γ] (l : List γ) (c : ℕ)
    (h : ∀ x ∈ l, (bitEncode x).length ≤ c) :
    (bitEncode l).length ≤ l.length * (2 * c + 1) := by
  induction l with
  | nil => simp [encode_nil]
  | cons x l ih =>
    rw [length_encode_cons, List.length_cons, add_one_mul]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

theorem length_encode_unit_list (u : List Unit) : (bitEncode u).length = u.length := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [length_encode_cons, ih]
    simp [bitEncode_unit]
    omega

/-! ### List operations -/

section lists

variable {γ δ : Type} [BitstringEncoding γ] [BitstringEncoding δ]

theorem isPolyTime_list_isEmpty : IsPolyTime fun l : List γ => l.isEmpty :=
  polyFromRaw isPolyTime_isEmpty_bits (fun l => by
    cases l <;> simp [encode_cons, encode_nil, isEmpty_delimit])

theorem isPolyTime_list_tail : IsPolyTime fun l : List γ => l.tail :=
  polyEncoded (polyField false true) (fun l => by
    cases l <;> simp [encode_cons, encode_nil, field_delimit])

/-- **Head with a decoded default.** `listHead l` decodes the payload of the first frame of the
encoding of `l`: `decodeD (field true false (bitEncode l))`, so that
`listHead (x :: l) = x` (`listHead_cons`). -/
def listHead [Inhabited γ] (l : List γ) : γ := decodeD (field true false (bitEncode l))

@[simp]
theorem listHead_cons [Inhabited γ] (x : γ) (l : List γ) : listHead (x :: l) = x := by
  simp [listHead, encode_cons, field_delimit]

theorem isPolyTime_listHead [Inhabited γ] [PolyDecode γ] :
    IsPolyTime fun l : List γ => listHead l :=
  (polyEncode (α := List γ)).comp ((polyField true false).comp PolyDecode.isPolyTime_decodeD)

theorem isPolyTime_list_cons : IsPolyTime fun q : γ × List γ => q.1 :: q.2 :=
  polyEncoded isPolyTime_bits_id (fun _ => rfl)

theorem isPolyTime_list_singleton : IsPolyTime fun x : γ => [x] :=
  polyEncoded polyDelimit (fun x => by simp [encode_cons, encode_nil])

theorem isPolyTime_list_append : IsPolyTime fun q : List γ × List γ => q.1 ++ q.2 :=
  polyEncoded (polyAppend (polyField true false) (polyField false true))
    (fun q => by rcases q with ⟨x, y⟩; simp [encode_prod, field_delimit, encode_list_append])

theorem isPolyTime_list_concat : IsPolyTime fun q : List γ × γ => q.1 ++ [q.2] :=
  polyEncoded (polyAppend (polyField true false) ((polyField false true).comp polyDelimit))
    (fun q => by
      rcases q with ⟨x, y⟩
      simp [encode_prod, field_delimit, encode_append_singleton])

/-- The unary length `l.map fun _ => ()` of a list is polynomial-time. -/
theorem isPolyTime_unaryLength : IsPolyTime fun l : List γ => l.map fun _ => () := by
  refine polyEncoded (polyBlocks [] (fun _ => []) (fun _ => [false])) (fun l => ?_)
  have he : ∀ p : List Bool, p.flatMap (fun _ => ([] : List Bool)) = [] := by
    intro p
    induction p <;> simp_all
  induction l with
  | nil => simp [encode_nil]
  | cons x l ih =>
    rw [encode_cons, blocks_frame, he, ih]
    simp [encode_cons, bitEncode_unit, delimit]

end lists

/-! ### Left folds -/

/-- **One step of a left fold.** `foldStep step (a, s, [])` is `(a, s, [])` and
`foldStep step (a, s, x :: r)` is `(a, step a s x, r)`. -/
def foldStep {α σ γ : Type} (step : α → σ → γ → σ) : α × σ × List γ → α × σ × List γ
  | (a, s, []) => (a, s, [])
  | (a, s, x :: r) => (a, step a s x, r)

theorem foldStep_iterate {α σ γ : Type} (step : α → σ → γ → σ) (a : α) :
    ∀ (r : List γ) (s : σ) (k : ℕ),
      (foldStep step)^[k] (a, s, r) = (a, (r.take k).foldl (step a) s, r.drop k)
  | [], s, k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      simpa [foldStep] using ih
  | x :: r, s, 0 => rfl
  | x :: r, s, k + 1 => by
    rw [Function.iterate_succ_apply]
    simp only [foldStep]
    rw [foldStep_iterate step a r]
    simp

section fold

variable {α σ γ δ : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
  [BitstringEncoding σ] [Inhabited σ] [PolyDecode σ]
  [BitstringEncoding γ] [Inhabited γ] [PolyDecode γ]
  [BitstringEncoding δ] [Inhabited δ] [PolyDecode δ]

theorem isPolyTime_foldStep {step : α → σ → γ → σ}
    (hs : IsPolyTime fun q : α × σ × γ => step q.1 q.2.1 q.2.2) :
    IsPolyTime (foldStep step) := by
  have hr : IsPolyTime fun q : α × σ × List γ => q.2.2 :=
    isPolyTime_prod_snd.comp isPolyTime_prod_snd
  have hhd : IsPolyTime fun q : α × σ × List γ => step q.1 q.2.1 (listHead q.2.2) :=
    (isPolyTime_fun_pair isPolyTime_prod_fst (isPolyTime_fun_pair
      (isPolyTime_prod_snd.comp isPolyTime_prod_fst) (hr.comp isPolyTime_listHead))).comp hs
  have hnew : IsPolyTime fun q : α × σ × List γ =>
      ((q.1, step q.1 q.2.1 (listHead q.2.2), q.2.2.tail) : α × σ × List γ) :=
    isPolyTime_fun_pair isPolyTime_prod_fst (isPolyTime_fun_pair hhd (hr.comp isPolyTime_list_tail))
  refine isPolyTime_congr (isPolyTime_fun_ite (hr.comp isPolyTime_list_isEmpty)
    isPolyTime_fun_id hnew) ?_
  rintro ⟨a, s, _ | ⟨x, r⟩⟩ <;> simp [foldStep]

/-- **Left folds are polynomial-time.** Let `l`, `init` and the step `(a, s, x) ↦ step a s x`
be polynomial-time, and let `B` be a polynomial bounding the encoded length of every accumulator
`((l a).take k).foldl (step a) (init a)` by `B` of the encoded length of `a`. Then
`a ↦ (l a).foldl (step a) (init a)` is polynomial-time. -/
theorem isPolyTime_foldl {l : α → List γ} {init : α → σ} {step : α → σ → γ → σ}
    (hl : IsPolyTime l) (hi : IsPolyTime init)
    (hs : IsPolyTime fun q : α × σ × γ => step q.1 q.2.1 q.2.2) (B : Polynomial ℕ)
    (hB : ∀ a k, (bitEncode (((l a).take k).foldl (step a) (init a))).length ≤
      B.eval (bitEncode a).length) :
    IsPolyTime fun a => (l a).foldl (step a) (init a) := by
  have hstart : IsPolyTime fun a => ((a, init a, l a) : α × σ × List γ) :=
    isPolyTime_fun_pair isPolyTime_fun_id (isPolyTime_fun_pair hi hl)
  have hit := isPolyTime_iterate_start hstart (isPolyTime_foldStep hs)
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 2) (by
      intro a i _
      rw [foldStep_iterate]
      set N := (bitEncode ((a, init a, l a) : α × σ × List γ)).length with hNdef
      have hN : N = 2 * (bitEncode a).length + 1 +
          (2 * (bitEncode (init a)).length + 1 + (bitEncode (l a)).length) := by
        simp only [hNdef, encode_prod, List.length_append, length_delimit]
      have hd := length_encode_drop_le (l a) i
      have hb := hB a i
      have hm := TM2Composition.eval_mono B (show (bitEncode a).length ≤ N by omega)
      simp only [encode_prod, List.length_append, length_delimit, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  refine isPolyTime_congr (hit.comp ((isPolyTime_prod_snd (α := α) (β := σ × List γ)).comp
    (isPolyTime_prod_fst (α := σ) (β := List γ)))) (fun a => ?_)
  simp only [Function.comp_apply, foldStep_iterate]
  rw [List.take_of_length_le]
  have := length_le_encode_list (l a)
  simp only [encode_prod, List.length_append, length_delimit]
  omega

/-- **Maps are polynomial-time.** If `l` and `(a, x) ↦ g a x` are polynomial-time, so is
`a ↦ (l a).map (g a)`. -/
theorem isPolyTime_map {l : α → List γ} {g : α → γ → δ} (hl : IsPolyTime l)
    (hg : IsPolyTime fun q : α × γ => g q.1 q.2) : IsPolyTime fun a => (l a).map (g a) := by
  obtain ⟨ql, hql⟩ := PolyDecode.length_bound hl
  obtain ⟨qg, hqg⟩ := PolyDecode.length_bound hg
  have hs : IsPolyTime fun q : α × List δ × γ => q.2.1 ++ [g q.1 q.2.2] :=
    (isPolyTime_fun_pair (isPolyTime_prod_snd.comp isPolyTime_prod_fst) ((isPolyTime_fun_pair
      isPolyTime_prod_fst (isPolyTime_prod_snd.comp isPolyTime_prod_snd)).comp hg)).comp
        isPolyTime_list_concat
  refine isPolyTime_congr (isPolyTime_foldl (init := fun _ => ([] : List δ))
    (step := fun a acc x => acc ++ [g a x]) hl (isPolyTime_fun_const []) hs
    (ql * (Polynomial.C 2 * qg.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + ql) +
      Polynomial.C 1)) ?_) ?_
  · intro a k
    have hfold : ∀ (r : List γ) (acc : List δ),
        r.foldl (fun acc x => acc ++ [g a x]) acc = acc ++ r.map (g a) := by
      intro r
      induction r with
      | nil => simp
      | cons x r ih => intro acc; simp [ih]
    rw [hfold, List.nil_append]
    have hlen := length_encode_list_le (((l a).take k).map (g a))
      (qg.eval (2 * (bitEncode a).length + 1 + ql.eval (bitEncode a).length)) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        have h1 := hqg (a, x)
        have h2 := length_encode_le_of_mem (List.mem_of_mem_take hx)
        have h3 := hql a
        refine h1.trans (TM2Composition.eval_mono qg ?_)
        simp only [encode_prod, List.length_append, length_delimit]
        omega)
    have hk : (((l a).take k).map (g a)).length ≤ ql.eval (bitEncode a).length := by
      simp only [List.length_map]
      have : ((l a).take k).length ≤ (l a).length := by simp
      exact this.trans ((length_le_encode_list _).trans (hql a))
    refine hlen.trans ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ hk
  · intro a
    have hfold : ∀ (r : List γ) (acc : List δ),
        r.foldl (fun acc x => acc ++ [g a x]) acc = acc ++ r.map (g a) := by
      intro r
      induction r with
      | nil => simp
      | cons x r ih => intro acc; simp [ih]
    simp [hfold]

/-- **Universal tests over a list are polynomial-time.** If `l : α → List γ` and the test
`(a, x) ↦ p a x` are polynomial-time, then `a ↦ (l a).all (p a)` is polynomial-time. -/
theorem isPolyTime_all {l : α → List γ} {p : α → γ → Bool} (hl : IsPolyTime l)
    (hp : IsPolyTime fun q : α × γ => p q.1 q.2) : IsPolyTime fun a => (l a).all (p a) := by
  have hs : IsPolyTime fun q : α × Bool × γ => q.2.1 && p q.1 q.2.2 :=
    isPolyTime_fun_and (isPolyTime_prod_snd.comp isPolyTime_prod_fst)
      ((isPolyTime_fun_pair isPolyTime_prod_fst (isPolyTime_prod_snd.comp isPolyTime_prod_snd)).comp
        hp)
  refine isPolyTime_congr (isPolyTime_foldl (init := fun _ => true)
    (step := fun a acc x => acc && p a x) hl (isPolyTime_fun_const true) hs 1
    (fun a k => by simp [encode_bool])) (fun a => ?_)
  have hfold : ∀ (r : List γ) (acc : Bool),
      r.foldl (fun acc x => acc && p a x) acc = (acc && r.all (p a)) := by
    intro r
    induction r with
    | nil => simp
    | cons x r ih => intro acc; simp [ih, Bool.and_assoc]
  simp [hfold]

/-- **Reversal is polynomial-time.** If `l : α → List γ` is polynomial-time, then
`a ↦ (l a).reverse` is polynomial-time. -/
theorem isPolyTime_reverse {l : α → List γ} (hl : IsPolyTime l) :
    IsPolyTime fun a => (l a).reverse := by
  obtain ⟨ql, hql⟩ := PolyDecode.length_bound hl
  have hs : IsPolyTime fun q : α × List γ × γ => q.2.2 :: q.2.1 :=
    (isPolyTime_fun_pair (isPolyTime_prod_snd.comp isPolyTime_prod_snd)
      (isPolyTime_prod_snd.comp isPolyTime_prod_fst)).comp isPolyTime_list_cons
  refine isPolyTime_congr (isPolyTime_foldl (init := fun _ => ([] : List γ))
    (step := fun _ acc x => x :: acc) hl (isPolyTime_fun_const []) hs ql (fun a k => ?_))
    (fun a => ?_)
  · have h : ((l a).take k).foldl (fun acc x => x :: acc) [] = ((l a).take k).reverse := by
      simp [List.foldl_flip_cons_eq_append]
    rw [h]
    have h2 : (bitEncode ((l a).take k).reverse).length = (bitEncode ((l a).take k)).length := by
      have : ∀ r : List γ, (bitEncode r.reverse).length = (bitEncode r).length := by
        intro r
        induction r with
        | nil => rfl
        | cons x r ih =>
          rw [List.reverse_cons, encode_append_singleton, List.length_append, ih,
            length_encode_cons, length_delimit]
          omega
      exact this _
    rw [h2]
    exact (length_encode_take_le _ _).trans (hql a)
  · simp [List.foldl_flip_cons_eq_append]

/-- **Searching a list is polynomial-time.** If `l`, the test `(a, x) ↦ p a x` and the default
`d` are polynomial-time, so is `a ↦ ((l a).find? (p a)).getD (d a)`. -/
theorem isPolyTime_find_getD {l : α → List γ} {p : α → γ → Bool} {d : α → γ}
    (hl : IsPolyTime l) (hp : IsPolyTime fun q : α × γ => p q.1 q.2) (hd : IsPolyTime d) :
    IsPolyTime fun a => ((l a).find? (p a)).getD (d a) := by
  obtain ⟨ql, hql⟩ := PolyDecode.length_bound hl
  obtain ⟨qd, hqd⟩ := PolyDecode.length_bound hd
  let step : α → Bool × γ → γ → Bool × γ := fun a st x =>
    if st.1 then st else if p a x then (true, x) else (false, st.2)
  have hst : IsPolyTime fun q : α × (Bool × γ) × γ => step q.1 q.2.1 q.2.2 := by
    have h21 : IsPolyTime fun q : α × (Bool × γ) × γ => q.2.1 :=
      isPolyTime_prod_snd.comp isPolyTime_prod_fst
    have h22 : IsPolyTime fun q : α × (Bool × γ) × γ => q.2.2 :=
      isPolyTime_prod_snd.comp isPolyTime_prod_snd
    exact isPolyTime_fun_ite (h21.comp isPolyTime_prod_fst) h21 (isPolyTime_fun_ite
      ((isPolyTime_fun_pair isPolyTime_prod_fst h22).comp hp)
      (isPolyTime_fun_pair (isPolyTime_fun_const true) h22)
      (isPolyTime_fun_pair (isPolyTime_fun_const false) (h21.comp isPolyTime_prod_snd)))
  have htrue : ∀ a (r : List γ) (v : γ), r.foldl (step a) (true, v) = (true, v) := by
    intro a r
    induction r with
    | nil => intro v; rfl
    | cons x r ih => intro v; simpa [step] using ih v
  have hfalse : ∀ a (r : List γ) (v : γ), (r.foldl (step a) (false, v)).2 =
      (r.find? (p a)).getD v := by
    intro a r
    induction r with
    | nil => intro v; rfl
    | cons x r ih =>
      intro v
      by_cases hx : p a x = true
      · simp [step, hx, htrue, List.find?_cons_of_pos]
      · simp [step, hx, ih, List.find?_cons_of_neg]
  have hmem : ∀ a (r : List γ) (o : Bool) (v : γ),
      (r.foldl (step a) (o, v)).2 = v ∨ (r.foldl (step a) (o, v)).2 ∈ r := by
    intro a r
    induction r with
    | nil => intro o v; simp
    | cons x r ih =>
      intro o v
      simp only [List.foldl_cons]
      have hs : step a (o, v) x = (true, x) ∨ step a (o, v) x = (o, v) ∨
          step a (o, v) x = (false, v) := by
        simp only [step]
        split_ifs <;> simp
      rcases hs with hs | hs | hs
      · rw [hs]
        rcases ih true x with h | h <;> simp [h]
      · rw [hs]
        rcases ih o v with h | h <;> simp [h]
      · rw [hs]
        rcases ih false v with h | h <;> simp [h]
  refine isPolyTime_congr ((isPolyTime_foldl (init := fun a => ((false, d a) : Bool × γ))
    (step := step) hl (isPolyTime_fun_pair (isPolyTime_fun_const false) hd) hst
    (qd + ql + Polynomial.C 3) (fun a k => ?_)).comp isPolyTime_prod_snd) (fun a => ?_)
  · have hlen : ∀ st : Bool × γ, (bitEncode st).length = (bitEncode st.2).length + 3 := by
      rintro ⟨b, v⟩
      simp [encode_prod, encode_bool]
      omega
    rw [hlen]
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    rcases hmem a ((l a).take k) false (d a) with h | h
    · rw [h]
      have := hqd a
      omega
    · have h1 := (length_encode_le_of_mem (List.mem_of_mem_take h)).trans (hql a)
      omega
  · exact hfalse a (l a) (d a)

/-- **Zipping is polynomial-time.** If `l₁ : α → List γ` and `l₂ : α → List δ` are
polynomial-time, then `a ↦ (l₁ a).zip (l₂ a)` is polynomial-time. -/
theorem isPolyTime_zip {l₁ : α → List γ} {l₂ : α → List δ} (h₁ : IsPolyTime l₁)
    (h₂ : IsPolyTime l₂) : IsPolyTime fun a => (l₁ a).zip (l₂ a) := by
  obtain ⟨q₁, hq₁⟩ := PolyDecode.length_bound h₁
  obtain ⟨q₂, hq₂⟩ := PolyDecode.length_bound h₂
  let step : α → List δ × List (γ × δ) → γ → List δ × List (γ × δ) := fun _ st x =>
    if st.1.isEmpty then st else (st.1.tail, st.2 ++ [(x, listHead st.1)])
  have hst : IsPolyTime fun q : α × (List δ × List (γ × δ)) × γ => step q.1 q.2.1 q.2.2 := by
    have h21 : IsPolyTime fun q : α × (List δ × List (γ × δ)) × γ => q.2.1 :=
      isPolyTime_prod_snd.comp isPolyTime_prod_fst
    have hr : IsPolyTime fun q : α × (List δ × List (γ × δ)) × γ => q.2.1.1 :=
      h21.comp isPolyTime_prod_fst
    exact isPolyTime_fun_ite (hr.comp isPolyTime_list_isEmpty) h21
      (isPolyTime_fun_pair (hr.comp isPolyTime_list_tail) ((isPolyTime_fun_pair
        (h21.comp isPolyTime_prod_snd) (isPolyTime_fun_pair (isPolyTime_prod_snd.comp
          isPolyTime_prod_snd)
          (hr.comp isPolyTime_listHead))).comp isPolyTime_list_concat))
  have hfold : ∀ a (r : List γ) (rest : List δ) (acc : List (γ × δ)),
      r.foldl (step a) (rest, acc) = (rest.drop r.length, acc ++ r.zip rest) := by
    intro a r
    induction r with
    | nil => intro rest acc; simp
    | cons x r ih =>
      intro rest acc
      rcases rest with _ | ⟨y, rest⟩
      · simpa [step] using ih [] acc
      · simp only [List.foldl_cons, step, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, listHead_cons]
        rw [ih]
        simp
  refine isPolyTime_congr ((isPolyTime_foldl (init := fun a => ((l₂ a, []) : List δ × List (γ × δ)))
    (step := step) h₁ (isPolyTime_fun_pair h₂ (isPolyTime_fun_const [])) hst
    (Polynomial.C 2 * q₂ + q₁ * (Polynomial.C 2 * (Polynomial.C 2 * q₁ + Polynomial.C 1 + q₂) +
      Polynomial.C 1) + Polynomial.C 1) (fun a k => ?_)).comp isPolyTime_prod_snd) (fun a => ?_)
  · rw [hfold a]
    simp only [encode_prod, List.length_append, length_delimit, List.nil_append,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have h1 := (length_encode_drop_le (l₂ a) (((l₁ a).take k).length)).trans (hq₂ a)
    have h2 := length_encode_list_le (((l₁ a).take k).zip (l₂ a))
      (2 * q₁.eval (bitEncode a).length + 1 + q₂.eval (bitEncode a).length) (by
        intro y hy
        obtain ⟨hx, hy'⟩ := List.of_mem_zip hy
        have e1 := (length_encode_le_of_mem (List.mem_of_mem_take hx)).trans (hq₁ a)
        have e2 := (length_encode_le_of_mem hy').trans (hq₂ a)
        rcases y with ⟨u, v⟩
        simp only [encode_prod, List.length_append, length_delimit] at e1 e2 ⊢
        omega)
    have h3 : (((l₁ a).take k).zip (l₂ a)).length ≤ q₁.eval (bitEncode a).length := by
      rw [List.length_zip]
      exact (Nat.min_le_left _ _).trans ((List.length_take_le' _ _).trans
        ((length_le_encode_list _).trans (hq₁ a)))
    have h4 := Nat.mul_le_mul_right
      (2 * (2 * q₁.eval (bitEncode a).length + 1 + q₂.eval (bitEncode a).length) + 1) h3
    omega
  · simp only [Function.comp_apply]
    rw [hfold a]
    simp

end fold

/-! ### Operations at a unary index -/

section index

variable {α γ : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
  [BitstringEncoding γ] [Inhabited γ] [PolyDecode γ]

/-- **Dropping a unary number of elements is polynomial-time.** If `l : α → List γ` and the
unary number `n : α → List Unit` are polynomial-time, then `a ↦ (l a).drop (n a).length` is
polynomial-time. -/
theorem isPolyTime_drop {l : α → List γ} {n : α → List Unit} (hl : IsPolyTime l)
    (hn : IsPolyTime n) : IsPolyTime fun a => (l a).drop (n a).length := by
  obtain ⟨ql, hql⟩ := PolyDecode.length_bound hl
  have hs : IsPolyTime fun q : α × List γ × Unit => q.2.1.tail :=
    (isPolyTime_prod_snd.comp isPolyTime_prod_fst).comp isPolyTime_list_tail
  refine isPolyTime_congr (isPolyTime_foldl (init := l) (step := fun _ acc (_ : Unit) => acc.tail)
    hn hl hs ql (fun a k => ?_)) (fun a => ?_)
  · have h : ∀ (r : List Unit) (acc : List γ),
        r.foldl (fun acc (_ : Unit) => acc.tail) acc = acc.drop r.length := by
      intro r
      induction r with
      | nil => simp
      | cons x r ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        rw [ih, List.drop_tail]
    rw [h]
    exact (length_encode_drop_le _ _).trans (hql a)
  · have h : ∀ (r : List Unit) (acc : List γ),
        r.foldl (fun acc (_ : Unit) => acc.tail) acc = acc.drop r.length := by
      intro r
      induction r with
      | nil => simp
      | cons x r ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        rw [ih, List.drop_tail]
    exact h _ _

/-- **Element at a unary index, with a default.** If `l : α → List γ`, the unary index
`n : α → List Unit` and the default `d : α → γ` are polynomial-time, then
`a ↦ (l a).getD (n a).length (d a)` is polynomial-time. -/
theorem isPolyTime_getD {l : α → List γ} {n : α → List Unit} {d : α → γ} (hl : IsPolyTime l)
    (hn : IsPolyTime n) (hd : IsPolyTime d) :
    IsPolyTime fun a => (l a).getD (n a).length (d a) := by
  have hr := isPolyTime_drop hl hn
  refine isPolyTime_congr (isPolyTime_fun_ite (hr.comp isPolyTime_list_isEmpty) hd
    (hr.comp isPolyTime_listHead)) (fun a => ?_)
  rcases h : (l a).drop (n a).length with _ | ⟨x, r⟩
  · have hle : (l a).length ≤ (n a).length := List.drop_eq_nil_iff.1 h
    simp only [Function.comp_apply, h, List.isEmpty_nil, ↓reduceIte]
    exact (List.getD_eq_default _ _ hle).symm
  · have hlt : (n a).length < (l a).length := by
      by_contra hc
      rw [List.drop_eq_nil_of_le (by omega)] at h
      simp at h
    simp only [Function.comp_apply, h, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      listHead_cons]
    rw [List.getD_eq_getElem _ _ hlt]
    have h2 := List.drop_eq_getElem_cons hlt
    rw [h] at h2
    exact (List.cons.inj h2).1

/-- **Taking a unary number of elements is polynomial-time.** If `l : α → List γ` and the
unary number `n : α → List Unit` are polynomial-time, then `a ↦ (l a).take (n a).length` is
polynomial-time. -/
theorem isPolyTime_take {l : α → List γ} {n : α → List Unit} (hl : IsPolyTime l)
    (hn : IsPolyTime n) : IsPolyTime fun a => (l a).take (n a).length := by
  obtain ⟨ql, hql⟩ := PolyDecode.length_bound hl
  -- state: the rest of the list and the prefix taken so far
  have hs : IsPolyTime fun q : α × (List γ × List γ) × Unit =>
      (if q.2.1.1.isEmpty then q.2.1 else (q.2.1.1.tail, q.2.1.2 ++ [listHead q.2.1.1]) :
        List γ × List γ) := by
    have hrest : IsPolyTime fun q : α × (List γ × List γ) × Unit => q.2.1.1 :=
      (isPolyTime_prod_snd.comp isPolyTime_prod_fst).comp isPolyTime_prod_fst
    have hacc : IsPolyTime fun q : α × (List γ × List γ) × Unit => q.2.1.2 :=
      (isPolyTime_prod_snd.comp isPolyTime_prod_fst).comp isPolyTime_prod_snd
    exact isPolyTime_fun_ite (hrest.comp isPolyTime_list_isEmpty)
      (isPolyTime_prod_snd.comp isPolyTime_prod_fst) (isPolyTime_fun_pair
        (hrest.comp isPolyTime_list_tail) ((isPolyTime_fun_pair hacc
          (hrest.comp isPolyTime_listHead)).comp isPolyTime_list_concat))
  have hfold : ∀ (r : List Unit) (rest acc : List γ),
      r.foldl (fun st (_ : Unit) => (if st.1.isEmpty then st else
        (st.1.tail, st.2 ++ [listHead st.1]) : List γ × List γ)) (rest, acc) =
        (rest.drop r.length, acc ++ rest.take r.length) := by
    intro r
    induction r with
    | nil => simp
    | cons x r ih =>
      intro rest acc
      rcases rest with _ | ⟨y, rest⟩
      · simpa using ih [] acc
      · simp only [List.foldl_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, listHead_cons, List.length_cons, List.drop_succ_cons,
          List.take_succ_cons]
        rw [ih]
        simp
  have hf := isPolyTime_foldl (init := fun a => ((l a, []) : List γ × List γ))
    (step := fun _ st (_ : Unit) => (if st.1.isEmpty then st else
      (st.1.tail, st.2 ++ [listHead st.1]) : List γ × List γ)) hn
    (isPolyTime_fun_pair hl (isPolyTime_fun_const [])) hs
    (Polynomial.C 3 * ql + Polynomial.C 1) (fun a k => by
      rw [hfold]
      simp only [encode_prod, List.length_append, length_delimit, List.nil_append,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 := (length_encode_drop_le (l a) ((n a).take k).length).trans (hql a)
      have h2 := (length_encode_take_le (l a) ((n a).take k).length).trans (hql a)
      omega)
  refine isPolyTime_congr (hf.comp isPolyTime_prod_snd) (fun a => ?_)
  simp only [Function.comp_apply]
  rw [hfold]
  simp

end index

end Cslib.Complexity.PolynomialEncoding
