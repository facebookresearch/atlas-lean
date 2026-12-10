/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Fold
import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import Mathlib.Tactic.FunProp

/-!
# `fun_prop` for polynomial time

`IsPolyTime` is registered as a `fun_prop` property, with its closure lemmas in compositional form
on types with polynomial-time decoding (`PolyDecode`): identity, constants, composition, pairing,
projections, `cond` and the Boolean connectives, the list constructors and accessors, `List.map`
(`isPolyTime_map`), and the flat maps and filters `isPolyTime_flatMap` and `isPolyTime_filter`,
which are left folds (`isPolyTime_foldl`). A function assembled from these is then proved
polynomial-time by `fun_prop`.

`isPolyTime_iterate_measure` iterates a polynomial-time step as many times as a measure that
decreases at every step and is polynomially bounded, from `isPolyTime_iterate_start` on a padded
start.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

attribute [fun_prop] IsPolyTime
attribute [fun_prop] isPolyTime_fun_id isPolyTime_fun_const isPolyTime_fun_pair isPolyTime_map

theorem length_encode_prod {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ] (b : β)
    (c : γ) : (bitEncode (b, c)).length = 2 * (bitEncode b).length + 1 + (bitEncode c).length := by
  rw [encode_prod, List.length_append, length_delimit]

section closure

variable {α β γ δ : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
  [BitstringEncoding β] [BitstringEncoding γ] [BitstringEncoding δ]

omit [Inhabited α] [PolyDecode α] in
@[fun_prop]
theorem isPolyTime_fun_comp {f : β → γ} {g : α → β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f (g a) :=
  hg.comp hf

omit [Inhabited α] [PolyDecode α] in
@[fun_prop]
theorem isPolyTime_fun_fst {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime fun a => (f a).1 :=
  hf.comp isPolyTime_prod_fst

omit [Inhabited α] [PolyDecode α] in
@[fun_prop]
theorem isPolyTime_fun_snd {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime fun a => (f a).2 :=
  hf.comp isPolyTime_prod_snd

@[fun_prop]
theorem isPolyTime_fun_cond {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun a => cond (c a) (f a) (g a) :=
  isPolyTime_congr (isPolyTime_fun_ite hc hf hg) (fun a => by cases c a <;> rfl)

@[fun_prop]
theorem isPolyTime_fun_bnot {f : α → Bool} (hf : IsPolyTime f) : IsPolyTime fun a => !f a :=
  isPolyTime_fun_not hf

@[fun_prop]
theorem isPolyTime_fun_band {f g : α → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a && g a :=
  isPolyTime_fun_and hf hg

@[fun_prop]
theorem isPolyTime_fun_bor {f g : α → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a || g a :=
  isPolyTime_fun_combine (· || ·) hf hg

@[fun_prop]
theorem isPolyTime_fun_xor {f g : α → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => xor (f a) (g a) :=
  isPolyTime_fun_combine xor hf hg

@[fun_prop]
theorem isPolyTime_fun_beq {f g : α → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a == g a :=
  isPolyTime_fun_combine (· == ·) hf hg

@[fun_prop]
theorem isPolyTime_fun_cons {f : α → β} {g : α → List β} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun a => f a :: g a :=
  (isPolyTime_fun_pair hf hg).comp isPolyTime_list_cons

@[fun_prop]
theorem isPolyTime_fun_append {f g : α → List β} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a ++ g a :=
  (isPolyTime_fun_pair hf hg).comp isPolyTime_list_append

omit [Inhabited α] [PolyDecode α] in
@[fun_prop]
theorem isPolyTime_fun_tail {f : α → List β} (hf : IsPolyTime f) :
    IsPolyTime fun a => (f a).tail :=
  hf.comp isPolyTime_list_tail

omit [Inhabited α] [PolyDecode α] in
@[fun_prop]
theorem isPolyTime_fun_isEmpty {f : α → List β} (hf : IsPolyTime f) :
    IsPolyTime fun a => (f a).isEmpty :=
  hf.comp isPolyTime_list_isEmpty

@[fun_prop]
theorem isPolyTime_fun_headD [Inhabited β] [PolyDecode β] {f : α → List β} (hf : IsPolyTime f)
    (d : β) : IsPolyTime fun a => (f a).headD d := by
  have e : ∀ l : List β, cond l.isEmpty d (listHead l) = l.headD d := by
    intro l
    cases l with
    | nil => rfl
    | cons x t => simp only [List.isEmpty_cons, Bool.cond_false, listHead_cons, List.headD_cons]
  exact isPolyTime_congr (isPolyTime_fun_cond (hf.comp isPolyTime_list_isEmpty)
    (isPolyTime_fun_const d) (hf.comp isPolyTime_listHead)) (fun a => e (f a))

end closure

/-! ### Flat maps and filters -/

section flat

variable {α γ δ : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
  [BitstringEncoding γ] [Inhabited γ] [PolyDecode γ]
  [BitstringEncoding δ] [Inhabited δ] [PolyDecode δ]

omit [Inhabited γ] [PolyDecode γ] [Inhabited δ] [PolyDecode δ] in
theorem length_encode_flatten_le (L : List (List δ)) (M : ℕ)
    (hM : ∀ l ∈ L, (bitEncode l).length ≤ M) :
    (bitEncode L.flatten).length ≤ L.length * M := by
  induction L with
  | nil => simp [encode_nil]
  | cons l L ih =>
    rw [List.flatten_cons, encode_list_append, List.length_append, List.length_cons,
      Nat.succ_mul]
    have := hM l (by simp)
    have := ih (fun m hm => hM m (by simp [hm]))
    omega

omit [BitstringEncoding α] [Inhabited α] [PolyDecode α] [BitstringEncoding γ] [Inhabited γ]
  [PolyDecode γ] [BitstringEncoding δ] [Inhabited δ] [PolyDecode δ] in
theorem flatMap_eq_flatten_map (l : List γ) (g : γ → List δ) :
    l.flatMap g = (l.map g).flatten := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

omit [BitstringEncoding α] [Inhabited α] [PolyDecode α] [BitstringEncoding γ] [Inhabited γ]
  [PolyDecode γ] [BitstringEncoding δ] [Inhabited δ] [PolyDecode δ] in
theorem foldl_append_eq_flatMap (l : List γ) (g : γ → List δ) (t : List δ) :
    l.foldl (fun t x => t ++ g x) t = t ++ l.flatMap g := by
  induction l generalizing t with
  | nil => simp
  | cons x l ih => simp [ih, List.flatMap_cons, List.append_assoc]

/-- **Flat maps are polynomial-time.** If `l` and `(a, x) ↦ g a x` are polynomial-time, so is
`a ↦ (l a).flatMap (g a)`. -/
@[fun_prop]
theorem isPolyTime_flatMap {l : α → List γ} {g : α → γ → List δ} (hl : IsPolyTime l)
    (hg : IsPolyTime fun q : α × γ => g q.1 q.2) :
    IsPolyTime fun a => (l a).flatMap (g a) := by
  obtain ⟨ql, hql⟩ := PolyDecode.length_bound hl
  obtain ⟨qg, hqg⟩ := PolyDecode.length_bound hg
  have hs : IsPolyTime fun q : α × List δ × γ => q.2.1 ++ g q.1 q.2.2 :=
    isPolyTime_fun_append (isPolyTime_fun_fst (isPolyTime_fun_snd isPolyTime_fun_id))
      ((isPolyTime_fun_pair (isPolyTime_fun_fst isPolyTime_fun_id)
        (isPolyTime_fun_snd (isPolyTime_fun_snd isPolyTime_fun_id))).comp hg)
  refine isPolyTime_congr (isPolyTime_foldl (init := fun _ => ([] : List δ))
    (step := fun a acc x => acc ++ g a x) hl (isPolyTime_fun_const []) hs
    (ql * qg.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + ql)) (fun a k => ?_))
    (fun a => by simp only [foldl_append_eq_flatMap, List.nil_append])
  rw [foldl_append_eq_flatMap, List.nil_append, flatMap_eq_flatten_map]
  have hM : ∀ m ∈ ((l a).take k).map (g a), (bitEncode m).length ≤
      qg.eval (2 * (bitEncode a).length + 1 + ql.eval (bitEncode a).length) := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    refine (hqg (a, x)).trans (TM2Composition.eval_mono qg ?_)
    have h1 := length_encode_le_of_mem (List.mem_of_mem_take hx)
    have h2 := hql a
    rw [length_encode_prod]
    omega
  refine (length_encode_flatten_le _ _ hM).trans ?_
  have hlen : (((l a).take k).map (g a)).length ≤ ql.eval (bitEncode a).length := by
    have := length_le_encode_list (l a)
    have := hql a
    simp only [List.length_map, List.length_take]
    omega
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X]
  exact Nat.mul_le_mul hlen le_rfl

/-- **Filters are polynomial-time.** If `l` and `(a, x) ↦ p a x` are polynomial-time, so is
`a ↦ (l a).filter (p a)`. -/
@[fun_prop]
theorem isPolyTime_filter {l : α → List γ} {p : α → γ → Bool} (hl : IsPolyTime l)
    (hp : IsPolyTime fun q : α × γ => p q.1 q.2) :
    IsPolyTime fun a => (l a).filter (p a) := by
  have h := isPolyTime_flatMap (g := fun a x => cond (p a x) [x] []) hl
    (isPolyTime_fun_cond hp (isPolyTime_fun_cons (isPolyTime_fun_snd isPolyTime_fun_id)
      (isPolyTime_fun_const [])) (isPolyTime_fun_const []))
  refine isPolyTime_congr h (fun a => ?_)
  induction l a with
  | nil => rfl
  | cons x t ih =>
    cases hx : p a x <;> rw [List.flatMap_cons, ih, List.filter_cons, hx] <;> rfl

omit [Inhabited γ] [PolyDecode γ] [Inhabited δ] [PolyDecode δ] in
/-- **Unrolling a fixed list of indices.** For a fixed list $L$ and polynomial-time maps $h_i$,
the map $a \mapsto \mathrm{flatMap}\,(i \mapsto h_i(a))\,L$ is polynomial-time. -/
theorem isPolyTime_flatMap_const {ι : Type} (L : List ι) {h : ι → α → List δ}
    (hh : ∀ i ∈ L, IsPolyTime (h i)) : IsPolyTime fun a => L.flatMap fun i => h i a := by
  induction L with
  | nil => exact isPolyTime_fun_const []
  | cons i L ih =>
    simp only [List.flatMap_cons]
    exact isPolyTime_fun_append (hh i (by simp)) (ih (fun j hj => hh j (by simp [hj])))

omit [Inhabited γ] [PolyDecode γ] [Inhabited δ] [PolyDecode δ] in
/-- **Mapping a fixed list of indices.** For a fixed list $L$ and polynomial-time maps $h_i$, the
map $a \mapsto \mathrm{map}\,(i \mapsto h_i(a))\,L$ is polynomial-time. -/
theorem isPolyTime_map_const {ι : Type} (L : List ι) {h : ι → α → δ}
    (hh : ∀ i ∈ L, IsPolyTime (h i)) : IsPolyTime fun a => L.map fun i => h i a := by
  induction L with
  | nil => exact isPolyTime_fun_const []
  | cons i L ih =>
    simp only [List.map_cons]
    exact isPolyTime_fun_cons (hh i (by simp)) (ih (fun j hj => hh j (by simp [hj])))

end flat

/-! ### Iteration along a measure -/

/-- Iterating `f` beyond the first zero of a measure `μ` that decreases at every step while it is
nonzero, and at whose zeros `f` is the identity, changes nothing. -/
theorem iterate_eq_of_measure_le {β : Type} {f : β → β} (μ : β → ℕ)
    (hfix : ∀ b, μ b = 0 → f b = b) (hdec : ∀ b, μ b ≠ 0 → μ (f b) < μ b) (b : β) {n : ℕ}
    (hn : μ b ≤ n) : f^[n] b = f^[μ b] b := by
  have hle : ∀ j, μ (f^[j] b) ≤ μ b - j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      by_cases h0 : μ (f^[j] b) = 0
      · rw [hfix _ h0, h0]
        exact Nat.zero_le _
      · have := hdec _ h0
        omega
  have h0 : μ (f^[μ b] b) = 0 := by have := hle (μ b); omega
  obtain ⟨t, rfl⟩ : ∃ t, n = μ b + t := ⟨n - μ b, by omega⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega), hfix _ h0]

section iterate

variable {β : Type} [BitstringEncoding β] [Inhabited β] [PolyDecode β]

omit [BitstringEncoding β] [Inhabited β] [PolyDecode β] in
theorem iterate_pad_snd (step : β → β) (u : List Bool) (b : β) (i : ℕ) :
    (fun p : List Bool × β => (p.1, step p.2))^[i] (u, b) = (u, step^[i] b) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']

/-- **Iteration along a polynomially bounded measure.** Let `step` be polynomial-time and let
`μ` be a measure that decreases at every step while it is nonzero, with `step` the identity at
its zeros. If $\mu(b) \le q(|b|)$ and the encodings of `step^[i] b` for `i ≤ μ b` have length at
most $q(|b|)$, then `b ↦ step^[μ b] b` is polynomial-time. -/
theorem isPolyTime_iterate_measure {step : β → β} (hs : IsPolyTime step) (μ : β → ℕ)
    (q : Polynomial ℕ) (hfix : ∀ b, μ b = 0 → step b = b)
    (hdec : ∀ b, μ b ≠ 0 → μ (step b) < μ b)
    (hμ : ∀ b, μ b ≤ q.eval (bitEncode b).length)
    (hlen : ∀ b, ∀ i ≤ μ b, (bitEncode (step^[i] b)).length ≤ q.eval (bitEncode b).length) :
    IsPolyTime fun b => step^[μ b] b := by
  have hpad : IsPolyTime fun b : β => List.replicate (q.eval (bitEncode b).length) false :=
    polyEncode.comp (polySize q)
  have hstart : IsPolyTime fun b : β =>
      ((List.replicate (q.eval (bitEncode b).length) false, b) : List Bool × β) :=
    isPolyTime_fun_pair hpad isPolyTime_fun_id
  have hf : IsPolyTime fun p : List Bool × β => (p.1, step p.2) :=
    isPolyTime_fun_pair (isPolyTime_fun_fst isPolyTime_fun_id)
      (isPolyTime_fun_comp hs (isPolyTime_fun_snd isPolyTime_fun_id))
  have hit := isPolyTime_iterate_start hstart hf (Polynomial.C 2 * Polynomial.X) (by
    intro b i _
    rw [iterate_pad_snd]
    have hQ := hμ b
    have hb : (bitEncode (step^[i] b)).length ≤ q.eval (bitEncode b).length := by
      by_cases hi : i ≤ μ b
      · exact hlen b i hi
      · rw [iterate_eq_of_measure_le μ hfix hdec b (by omega : μ b ≤ i)]
        exact hlen b _ le_rfl
    simp only [length_encode_prod, length_encode_bits, List.length_replicate,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  refine isPolyTime_congr (isPolyTime_fun_snd hit) (fun b => ?_)
  simp only [iterate_pad_snd]
  apply iterate_eq_of_measure_le μ hfix hdec b
  have := hμ b
  simp only [length_encode_prod, length_encode_bits, List.length_replicate]
  omega

/-- **Iteration with constant growth.** As `isPolyTime_iterate_measure`, when the measure is at
most the encoding length and each step lengthens the encoding by at most a constant $c$. -/
theorem isPolyTime_iterate_measure_const {step : β → β} (hs : IsPolyTime step) (μ : β → ℕ)
    (c : ℕ) (hfix : ∀ b, μ b = 0 → step b = b) (hdec : ∀ b, μ b ≠ 0 → μ (step b) < μ b)
    (hμ : ∀ b, μ b ≤ (bitEncode b).length)
    (hgrow : ∀ b, (bitEncode (step b)).length ≤ (bitEncode b).length + c) :
    IsPolyTime fun b => step^[μ b] b := by
  refine isPolyTime_iterate_measure hs μ (Polynomial.C (c + 1) * Polynomial.X) hfix hdec
    (fun b => ?_) (fun b i hi => ?_)
  · have := hμ b
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  · have h : ∀ j, (bitEncode (step^[j] b)).length ≤ (bitEncode b).length + c * j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := hgrow (step^[j] b)
        rw [Nat.mul_succ]
        omega
    have := h i
    have := hμ b
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have : c * i ≤ c * (bitEncode b).length := Nat.mul_le_mul_left c (by omega)
    nlinarith

end iterate

end Cslib.Complexity.PolynomialEncoding
