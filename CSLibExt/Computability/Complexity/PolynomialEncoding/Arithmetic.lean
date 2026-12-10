/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Fold
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unary arithmetic in polynomial time

A natural number $k$ is written in unary as `List.replicate k ()`, a `List Unit` whose encoding is
$k$ bits. `UPoly f` says that $a \mapsto$ `List.replicate (f a) ()` is polynomial-time. On a type
with polynomial-time decoding, `UPoly` is closed under constants, addition, truncated subtraction,
multiplication, division and remainder, `max` and conditionals, and comparisons of `UPoly`
functions are polynomial-time. Lengths of polynomial-time lists are `UPoly`, and so are the value
of a bit string (least significant bit first) modulo a `UPoly` number and its value capped at one.
Binary numbers are bit strings (`bitsVal_encodeNat`).
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse StreamScan MetaMathlibExt.BinaryNatEncoding

theorem eq_replicate_unit (u : List Unit) : u = List.replicate u.length () := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [List.length_cons, List.replicate_succ, ← ih]

/-- **Unary polynomial time.** A function $f : \alpha \to \mathbb{N}$ is computable in unary in
polynomial time when $a \mapsto$ `List.replicate (f a) ()` is polynomial-time. -/
abbrev UPoly {α : Type} [BitstringEncoding α] (f : α → ℕ) : Prop :=
  IsPolyTime fun a => List.replicate (f a) ()

theorem UPoly.congr {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : UPoly f)
    (h : ∀ a, f a = g a) : UPoly g :=
  isPolyTime_congr hf (fun a => by rw [h a])

section basic

variable {α β : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α] [BitstringEncoding β]

omit [Inhabited α] [PolyDecode α] in
theorem UPoly.comp {g : α → β} {f : β → ℕ} (hg : IsPolyTime g) (hf : UPoly f) :
    UPoly fun a => f (g a) :=
  hg.comp hf

omit [Inhabited α] [PolyDecode α] in
theorem upoly_const (k : ℕ) : UPoly fun _ : α => k := isPolyTime_fun_const _

theorem UPoly.length_bound {f : α → ℕ} (hf : UPoly f) :
    ∃ q : Polynomial ℕ, ∀ a, f a ≤ q.eval (bitEncode a).length := by
  obtain ⟨q, hq⟩ := PolyDecode.length_bound hf
  exact ⟨q, fun a => by simpa [length_encode_unit_list] using hq a⟩

omit [Inhabited α] [PolyDecode α] in
theorem upoly_length {l : α → List β} (hl : IsPolyTime l) : UPoly fun a => (l a).length :=
  isPolyTime_congr (hl.comp isPolyTime_unaryLength)
    (fun a => by
      change (l a).map (fun _ => ()) = _
      exact (eq_replicate_unit _).trans (by rw [List.length_map]))

omit [Inhabited α] [PolyDecode α] in
theorem upoly_of_unit {l : α → List Unit} (hl : IsPolyTime l) : UPoly fun a => (l a).length :=
  isPolyTime_congr hl (fun _ => eq_replicate_unit _)

theorem UPoly.add {f g : α → ℕ} (hf : UPoly f) (hg : UPoly g) : UPoly fun a => f a + g a :=
  isPolyTime_congr ((isPolyTime_fun_pair hf hg).comp isPolyTime_list_append)
    (fun a => by simp)

theorem UPoly.sub {f g : α → ℕ} (hf : UPoly f) (hg : UPoly g) : UPoly fun a => f a - g a :=
  isPolyTime_congr (isPolyTime_drop hf hg) (fun a => by simp [List.drop_replicate])

theorem UPoly.ite {c : α → Bool} {f g : α → ℕ} (hc : IsPolyTime c) (hf : UPoly f)
    (hg : UPoly g) : UPoly fun a => if c a then f a else g a :=
  isPolyTime_congr (isPolyTime_fun_ite hc hf hg) (fun a => by cases h : c a <;> simp [h])

theorem isPolyTime_ule_pair :
    IsPolyTime fun q : List Unit × List Unit => decide (q.1.length ≤ q.2.length) :=
  polyFromRaw (isPolyTime_length_le (polyField true false) (polyField false true))
    (fun q => by
      rcases q with ⟨x, y⟩
      simp [encode_prod, field_delimit, length_encode_unit_list])

theorem isPolyTime_ule {f g : α → ℕ} (hf : UPoly f) (hg : UPoly g) :
    IsPolyTime fun a => decide (f a ≤ g a) :=
  isPolyTime_congr ((isPolyTime_fun_pair hf hg).comp isPolyTime_ule_pair) (fun a => by simp)

theorem isPolyTime_ult {f g : α → ℕ} (hf : UPoly f) (hg : UPoly g) :
    IsPolyTime fun a => decide (f a < g a) :=
  isPolyTime_congr (isPolyTime_fun_not (isPolyTime_ule hg hf)) (fun a => by
    rcases Nat.lt_or_ge (f a) (g a) with h | h
    · simp [h, Nat.not_le.2 h]
    · simp [h, Nat.not_lt.2 h])

theorem isPolyTime_ueq {f g : α → ℕ} (hf : UPoly f) (hg : UPoly g) :
    IsPolyTime fun a => decide (f a = g a) :=
  isPolyTime_congr (isPolyTime_fun_and (isPolyTime_ule hf hg) (isPolyTime_ule hg hf))
    (fun a => by
      by_cases h : f a = g a
      · simp [h]
      · simp only [h, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega)

theorem UPoly.max {f g : α → ℕ} (hf : UPoly f) (hg : UPoly g) : UPoly fun a => max (f a) (g a) :=
  isPolyTime_congr (UPoly.ite (isPolyTime_ule hf hg) hg hf) (fun a => by
    by_cases h : f a ≤ g a
    · simp [h]
    · simp [h, Nat.max_eq_left (by omega : g a ≤ f a)])

theorem UPoly.min {f g : α → ℕ} (hf : UPoly f) (hg : UPoly g) : UPoly fun a => min (f a) (g a) :=
  isPolyTime_congr (UPoly.ite (isPolyTime_ule hf hg) hf hg) (fun a => by
    by_cases h : f a ≤ g a
    · simp [h]
    · simp [h, Nat.min_eq_right (by omega : g a ≤ f a)])

theorem UPoly.mul {f g : α → ℕ} (hf : UPoly f) (hg : UPoly g) : UPoly fun a => f a * g a := by
  obtain ⟨qf, hqf⟩ := hf.length_bound
  obtain ⟨qg, hqg⟩ := hg.length_bound
  have hs : IsPolyTime fun q : α × List Unit × Unit => q.2.1 ++ List.replicate (f q.1) () :=
    (isPolyTime_fun_pair (isPolyTime_fun_snd.comp isPolyTime_fun_fst)
      (isPolyTime_fun_fst.comp hf)).comp isPolyTime_list_append
  have hfold : ∀ a (r : List Unit) (acc : List Unit),
      r.foldl (fun acc (_ : Unit) => acc ++ List.replicate (f a) ()) acc =
        acc ++ List.replicate (r.length * f a) () := by
    intro a r
    induction r with
    | nil => simp
    | cons x r ih =>
      intro acc
      rw [List.foldl_cons, ih, List.append_assoc, ← List.replicate_add]
      congr 2
      simp only [List.length_cons]
      ring
  refine isPolyTime_congr (isPolyTime_foldl (init := fun _ => ([] : List Unit))
    (step := fun a acc (_ : Unit) => acc ++ List.replicate (f a) ()) hg
    (isPolyTime_fun_const []) hs (qg * qf) (fun a k => ?_)) (fun a => ?_)
  · rw [hfold, List.nil_append, length_encode_unit_list, List.length_replicate,
      Polynomial.eval_mul]
    have h1 : ((List.replicate (g a) ()).take k).length ≤ qg.eval (bitEncode a).length := by
      simpa using (Nat.min_le_right _ _).trans (hqg a)
    exact Nat.mul_le_mul h1 (hqf a)
  · simp [hfold, Nat.mul_comm]

/-- **States of unary division.** For a divisor $m$, `udivStep m (r, q)` is `([], q ++ [()])` if
$|r| + 1 = m$ and `(r ++ [()], q)` otherwise: counting $k$ steps from `([], [])` gives
$k \bmod m$ and $\lfloor k / m \rfloor$ in unary (`udivStep_foldl`). -/
def udivStep (m : ℕ) (st : List Unit × List Unit) : List Unit × List Unit :=
  if st.1.length + 1 = m then ([], st.2 ++ [()]) else (st.1 ++ [()], st.2)

theorem udivStep_foldl (m : ℕ) : ∀ k : ℕ,
    (List.replicate k ()).foldl (fun st (_ : Unit) => udivStep m st) ([], []) =
      (List.replicate (k % m) (), List.replicate (k / m) ())
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ', List.foldl_append, udivStep_foldl m k]
    simp only [List.foldl_cons, List.foldl_nil, udivStep, List.length_replicate]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [List.replicate_succ']
    · have hlt := Nat.mod_lt k hm
      have hdm := Nat.div_add_mod k m
      split_ifs with h
      · have hq : (k + 1) / m = k / m + 1 ∧ (k + 1) % m = 0 := by
          refine (Nat.div_mod_unique hm).2 ⟨?_, hm⟩
          linarith
        rw [hq.1, hq.2, List.replicate_succ']
        simp
      · have hq : (k + 1) / m = k / m ∧ (k + 1) % m = k % m + 1 := by
          refine (Nat.div_mod_unique hm).2 ⟨?_, by omega⟩
          linarith
        rw [hq.1, hq.2, List.replicate_succ']

theorem upoly_divmod {f m : α → ℕ} (hf : UPoly f) (hm : UPoly m) :
    IsPolyTime fun a => ((List.replicate (f a % m a) (), List.replicate (f a / m a) ()) :
      List Unit × List Unit) := by
  obtain ⟨qf, hqf⟩ := hf.length_bound
  have hs : IsPolyTime fun q : α × (List Unit × List Unit) × Unit => udivStep (m q.1) q.2.1 := by
    have h21 : IsPolyTime fun q : α × (List Unit × List Unit) × Unit => q.2.1 :=
      isPolyTime_fun_snd.comp isPolyTime_fun_fst
    have hr : IsPolyTime fun q : α × (List Unit × List Unit) × Unit => q.2.1.1 :=
      h21.comp isPolyTime_fun_fst
    have hq : IsPolyTime fun q : α × (List Unit × List Unit) × Unit => q.2.1.2 :=
      h21.comp isPolyTime_fun_snd
    refine isPolyTime_congr (isPolyTime_fun_ite (isPolyTime_ueq
      ((upoly_of_unit hr).add (upoly_const 1)) (isPolyTime_fun_fst.comp hm))
      (isPolyTime_fun_pair (isPolyTime_fun_const []) ((isPolyTime_fun_pair hq
        (isPolyTime_fun_const ())).comp isPolyTime_list_concat))
      (isPolyTime_fun_pair ((isPolyTime_fun_pair hr (isPolyTime_fun_const ())).comp
        isPolyTime_list_concat) hq)) (fun q => ?_)
    simp only [udivStep]
    split_ifs <;> simp_all
  refine isPolyTime_congr (isPolyTime_foldl (init := fun _ => (([], []) : List Unit × List Unit))
    (step := fun a st (_ : Unit) => udivStep (m a) st) hf (isPolyTime_fun_const ([], [])) hs
    (Polynomial.C 4 * qf + Polynomial.C 1) (fun a k => ?_)) (fun a => ?_)
  · rw [List.take_replicate, udivStep_foldl]
    simp only [encode_prod, List.length_append, length_delimit, length_encode_unit_list,
      List.length_replicate, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have h1 := hqf a
    have h2 : min k (f a) % m a ≤ f a := (Nat.mod_le _ _).trans (Nat.min_le_right _ _)
    have h3 : min k (f a) / m a ≤ f a := (Nat.div_le_self _ _).trans (Nat.min_le_right _ _)
    omega
  · exact udivStep_foldl (m a) (f a)

theorem UPoly.mod {f m : α → ℕ} (hf : UPoly f) (hm : UPoly m) : UPoly fun a => f a % m a :=
  (upoly_divmod hf hm).comp isPolyTime_fun_fst

theorem UPoly.div {f m : α → ℕ} (hf : UPoly f) (hm : UPoly m) : UPoly fun a => f a / m a :=
  (upoly_divmod hf hm).comp isPolyTime_fun_snd

/-- **Unary ranges are polynomial-time.** For a `UPoly` number $n$, the list
$[0, 1, \dots, n - 1]$ of unary numbers. -/
theorem isPolyTime_urange {n : α → ℕ} (hn : UPoly n) :
    IsPolyTime fun a => (List.range (n a)).map fun k => List.replicate k () := by
  obtain ⟨qn, hqn⟩ := hn.length_bound
  have hacc : IsPolyTime fun q : α × List (List Unit) × Unit => q.2.1 :=
    isPolyTime_fun_snd.comp isPolyTime_fun_fst
  have hs : IsPolyTime fun q : α × List (List Unit) × Unit =>
      q.2.1 ++ [List.replicate q.2.1.length ()] :=
    (isPolyTime_fun_pair hacc (upoly_length hacc)).comp isPolyTime_list_concat
  have hfold : ∀ k : ℕ, (List.replicate k ()).foldl
      (fun acc (_ : Unit) => acc ++ [List.replicate acc.length ()]) [] =
        (List.range k).map fun j => List.replicate j () := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ', List.foldl_append, ih]
      simp [List.range_succ]
  refine isPolyTime_congr (isPolyTime_foldl (init := fun _ => ([] : List (List Unit)))
    (step := fun _ acc (_ : Unit) => acc ++ [List.replicate acc.length ()]) hn
    (isPolyTime_fun_const []) hs (qn * (Polynomial.C 2 * qn + Polynomial.C 1))
    (fun a k => ?_)) (fun a => hfold (n a))
  rw [List.take_replicate, hfold]
  refine (length_encode_list_le _ (n a) ?_).trans ?_
  · intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [length_encode_unit_list, List.length_replicate]
    omega
  · simp only [List.length_map, List.length_range, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C]
    have h1 := hqn a
    exact Nat.mul_le_mul ((Nat.min_le_right _ _).trans h1) (by omega)

/-- The unary number $n$ as a list of `false`, `List.replicate n false`. -/
theorem isPolyTime_replicate_false {n : α → ℕ} (hn : UPoly n) :
    IsPolyTime fun a => List.replicate (n a) false :=
  isPolyTime_congr (isPolyTime_map (g := fun _ _ => false) hn (isPolyTime_fun_const false))
    (fun a => by simp)

/-- **Right folds with bounded values are `UPoly`.** If `l` is polynomial-time, the step
`(a, acc, x) ↦ f a x |acc|` and the start are `UPoly`, and every value of the step and the start
is at most a `UPoly` bound, then `a ↦ (l a).foldr (f a) (init a)` is `UPoly`. -/
theorem upoly_foldr {γ : Type} [BitstringEncoding γ] [Inhabited γ] [PolyDecode γ]
    {l : α → List γ} {f : α → γ → ℕ → ℕ} {init b : α → ℕ} (hl : IsPolyTime l)
    (hf : UPoly fun q : α × List Unit × γ => f q.1 q.2.2 q.2.1.length) (hi : UPoly init)
    (hb : UPoly b) (hinit : ∀ a, init a ≤ b a) (hfb : ∀ a x n, f a x n ≤ b a) :
    UPoly fun a => (l a).foldr (f a) (init a) := by
  obtain ⟨qb, hqb⟩ := hb.length_bound
  have hfold : ∀ a (r : List γ) (n : ℕ),
      r.foldl (fun acc x => List.replicate (f a x acc.length) ()) (List.replicate n ()) =
        List.replicate (r.foldl (fun n x => f a x n) n) () := by
    intro a r
    induction r with
    | nil => intro n; rfl
    | cons x r ih =>
      intro n
      simp only [List.foldl_cons, List.length_replicate]
      exact ih _
  refine isPolyTime_congr (isPolyTime_foldl (init := fun a => List.replicate (init a) ())
    (step := fun a acc x => List.replicate (f a x acc.length) ()) (isPolyTime_reverse hl) hi hf
    qb (fun a k => ?_)) (fun a => ?_)
  · rw [hfold, length_encode_unit_list, List.length_replicate]
    have : ∀ (r : List γ) (n : ℕ), n ≤ b a → r.foldl (fun n x => f a x n) n ≤ b a := by
      intro r
      induction r with
      | nil => intro n h; exact h
      | cons x r ih => intro n _; exact ih _ (hfb a x n)
    exact (this _ _ (hinit a)).trans (hqb a)
  · rw [hfold, List.foldl_reverse]

/-- **Replacing an element at a unary index is polynomial-time.** -/
theorem isPolyTime_set {γ : Type} [BitstringEncoding γ] [Inhabited γ] [PolyDecode γ]
    {l : α → List γ} {n : α → List Unit} {x : α → γ} (hl : IsPolyTime l) (hn : IsPolyTime n)
    (hx : IsPolyTime x) : IsPolyTime fun a => (l a).set (n a).length (x a) := by
  have hn1 : IsPolyTime fun a => n a ++ [()] :=
    (isPolyTime_fun_pair hn (isPolyTime_fun_const ())).comp isPolyTime_list_concat
  have hA : IsPolyTime fun a => (l a).take (n a).length ++ x a :: (l a).drop (n a ++ [()]).length :=
    (isPolyTime_fun_pair (isPolyTime_take hl hn) ((isPolyTime_fun_pair hx
      (isPolyTime_drop hl hn1)).comp isPolyTime_list_cons)).comp isPolyTime_list_append
  refine isPolyTime_congr (isPolyTime_fun_ite (isPolyTime_ult (upoly_of_unit hn)
    (upoly_length hl)) hA hl) (fun a => ?_)
  rw [List.set_eq_take_append_cons_drop]
  simp

/-- **Right folds with bounded suffix values are `UPoly`.** As `upoly_foldr`, with the bound
required only of the folds `((l a).drop j).foldr (f a) (init a)` over the suffixes of `l a`. -/
theorem upoly_foldr_drop {γ : Type} [BitstringEncoding γ] [Inhabited γ] [PolyDecode γ]
    {l : α → List γ} {f : α → γ → ℕ → ℕ} {init b : α → ℕ} (hl : IsPolyTime l)
    (hf : UPoly fun q : α × List Unit × γ => f q.1 q.2.2 q.2.1.length) (hi : UPoly init)
    (hb : UPoly b) (hB : ∀ a j, ((l a).drop j).foldr (f a) (init a) ≤ b a) :
    UPoly fun a => (l a).foldr (f a) (init a) := by
  obtain ⟨qb, hqb⟩ := hb.length_bound
  have hfold : ∀ a (r : List γ) (n : ℕ),
      r.foldl (fun acc x => List.replicate (f a x acc.length) ()) (List.replicate n ()) =
        List.replicate (r.foldl (fun n x => f a x n) n) () := by
    intro a r
    induction r with
    | nil => intro n; rfl
    | cons x r ih =>
      intro n
      simp only [List.foldl_cons, List.length_replicate]
      exact ih _
  refine isPolyTime_congr (isPolyTime_foldl (init := fun a => List.replicate (init a) ())
    (step := fun a acc x => List.replicate (f a x acc.length) ()) (isPolyTime_reverse hl) hi hf
    qb (fun a k => ?_)) (fun a => ?_)
  · rw [hfold, length_encode_unit_list, List.length_replicate, List.take_reverse,
      List.foldl_reverse]
    exact (hB a _).trans (hqb a)
  · rw [hfold, List.foldl_reverse]

end basic

/-! ### Bit strings -/

/-- **Value of a bit string.** For bits $b_0, b_1, \dots$ (least significant first),
`bitsVal [] = 0` and `bitsVal (b :: bs) = b.toNat + 2 * bitsVal bs`. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsVal bs

theorem bitsVal_encodePosNum : ∀ p : PosNum, bitsVal (Computability.encodePosNum p) = p
  | .one => rfl
  | .bit0 p => by
    simp only [Computability.encodePosNum, bitsVal, bitsVal_encodePosNum p, PosNum.cast_bit0,
      Bool.toNat_false]
    ring
  | .bit1 p => by
    simp only [Computability.encodePosNum, bitsVal, bitsVal_encodePosNum p, PosNum.cast_bit1,
      Bool.toNat_true]
    ring

/-- Mathlib's binary encoding of a natural number lists its bits, least significant first. -/
theorem bitsVal_encodeNat (n : ℕ) : bitsVal (Computability.encodeNat n) = n := by
  rw [Computability.encodeNat]
  rcases h : (n : Num) with _ | p
  · have : n = 0 := by simpa using congrArg (fun x : Num => (x : ℕ)) h
    simp [Computability.encodeNum, bitsVal, this]
  · have : n = (p : ℕ) := by simpa using congrArg (fun x : Num => (x : ℕ)) h
    simp [Computability.encodeNum, bitsVal_encodePosNum, this]

theorem foldl_reverse_mod (m : ℕ) (l : List Bool) :
    l.reverse.foldl (fun acc b => (2 * acc + b.toNat) % m) 0 = bitsVal l % m := by
  rw [List.foldl_reverse]
  induction l with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    rw [List.foldr_cons, ih, bitsVal]
    have h : 2 * bitsVal bs + b.toNat =
        (2 * (bitsVal bs % m) + b.toNat) + m * (2 * (bitsVal bs / m)) := by
      linarith [Nat.div_add_mod (bitsVal bs) m]
    rw [show b.toNat + 2 * bitsVal bs = 2 * bitsVal bs + b.toNat by ring, h,
      Nat.add_mul_mod_self_left]

theorem foldl_reverse_min (c : ℕ) (l : List Bool) :
    l.reverse.foldl (fun acc b => min (2 * acc + b.toNat) c) 0 = min (bitsVal l) c := by
  rw [List.foldl_reverse]
  induction l with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    rw [List.foldr_cons, ih, bitsVal]
    have := Bool.toNat_le b
    omega

section bits

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]

theorem upoly_bitsVal_mod {l : α → List Bool} {m : α → ℕ} (hl : IsPolyTime l) (hm : UPoly m)
    (hpos : ∀ a, 0 < m a) : UPoly fun a => bitsVal (l a) % m a := by
  obtain ⟨qm, hqm⟩ := hm.length_bound
  have hacc : UPoly fun q : α × List Unit × Bool => q.2.1.length :=
    upoly_of_unit (isPolyTime_fun_snd.comp isPolyTime_fun_fst)
  have hb : UPoly fun q : α × List Unit × Bool => q.2.2.toNat :=
    UPoly.congr (UPoly.ite (isPolyTime_fun_snd.comp isPolyTime_fun_snd) (upoly_const 1)
      (upoly_const 0)) (fun q => by
      rcases q with ⟨x, y, b⟩
      cases b <;> rfl)
  have hs : UPoly fun q : α × List Unit × Bool => (2 * q.2.1.length + q.2.2.toNat) % m q.1 := by
    have h2 : UPoly fun q : α × List Unit × Bool => 2 * q.2.1.length :=
      UPoly.congr (hacc.add hacc) (fun q => (two_mul _).symm)
    exact (h2.add hb).mod (hm.comp isPolyTime_fun_fst)
  have hfold : ∀ a (r : List Bool) (n : ℕ),
      r.foldl (fun acc b => List.replicate ((2 * acc.length + b.toNat) % m a) ())
        (List.replicate n ()) =
        List.replicate (r.foldl (fun acc b => (2 * acc + b.toNat) % m a) n) () := by
    intro a r
    induction r with
    | nil => simp
    | cons b r ih => intro n; simp [ih]
  refine isPolyTime_congr (isPolyTime_foldl (init := fun _ => ([] : List Unit))
    (step := fun a acc b => List.replicate ((2 * acc.length + b.toNat) % m a) ())
    (isPolyTime_reverse hl) (isPolyTime_fun_const []) hs qm (fun a k => ?_)) (fun a => ?_)
  · rw [show ([] : List Unit) = List.replicate 0 () from rfl, hfold, length_encode_unit_list,
      List.length_replicate]
    have hle : ∀ (r : List Bool) (n : ℕ), n ≤ m a →
        r.foldl (fun acc b => (2 * acc + b.toNat) % m a) n ≤ m a := by
      intro r
      induction r with
      | nil => intro n h; exact h
      | cons c r ih => intro n _; exact ih _ (Nat.mod_lt _ (hpos a)).le
    exact (hle _ 0 (Nat.zero_le _)).trans (hqm a)
  · rw [show ([] : List Unit) = List.replicate 0 () from rfl, hfold, foldl_reverse_mod]

theorem upoly_bitsVal_min {l : α → List Bool} {c : α → ℕ} (hl : IsPolyTime l) (hc : UPoly c) :
    UPoly fun a => min (bitsVal (l a)) (c a) := by
  obtain ⟨qc, hqc⟩ := hc.length_bound
  have hacc : UPoly fun q : α × List Unit × Bool => q.2.1.length :=
    upoly_of_unit (isPolyTime_fun_snd.comp isPolyTime_fun_fst)
  have hb : UPoly fun q : α × List Unit × Bool => q.2.2.toNat :=
    UPoly.congr (UPoly.ite (isPolyTime_fun_snd.comp isPolyTime_fun_snd) (upoly_const 1)
      (upoly_const 0)) (fun q => by
      rcases q with ⟨x, y, b⟩
      cases b <;> rfl)
  have hs : UPoly fun q : α × List Unit × Bool =>
      min (2 * q.2.1.length + q.2.2.toNat) (c q.1) := by
    have h2 : UPoly fun q : α × List Unit × Bool => 2 * q.2.1.length :=
      UPoly.congr (hacc.add hacc) (fun q => (two_mul _).symm)
    exact (h2.add hb).min (hc.comp isPolyTime_fun_fst)
  have hfold : ∀ a (r : List Bool) (n : ℕ),
      r.foldl (fun acc b => List.replicate (min (2 * acc.length + b.toNat) (c a)) ())
        (List.replicate n ()) =
        List.replicate (r.foldl (fun acc b => min (2 * acc + b.toNat) (c a)) n) () := by
    intro a r
    induction r with
    | nil => simp
    | cons b r ih => intro n; simp [ih]
  refine isPolyTime_congr (isPolyTime_foldl (init := fun _ => ([] : List Unit))
    (step := fun a acc b => List.replicate (min (2 * acc.length + b.toNat) (c a)) ())
    (isPolyTime_reverse hl) (isPolyTime_fun_const []) hs qc (fun a k => ?_)) (fun a => ?_)
  · rw [show ([] : List Unit) = List.replicate 0 () from rfl, hfold, length_encode_unit_list,
      List.length_replicate]
    have hle : ∀ (r : List Bool) (n : ℕ), n ≤ c a →
        r.foldl (fun acc b => min (2 * acc + b.toNat) (c a)) n ≤ c a := by
      intro r
      induction r with
      | nil => intro n h; exact h
      | cons d r ih => intro n _; exact ih _ (Nat.min_le_right _ _)
    exact (hle _ 0 (Nat.zero_le _)).trans (hqc a)
  · rw [show ([] : List Unit) = List.replicate 0 () from rfl, hfold, foldl_reverse_min]

/-- A binary natural number capped at a `UPoly` bound is `UPoly`. -/
theorem upoly_min_nat {v : α → ℕ} {c : α → ℕ} (hv : IsPolyTime v) (hc : UPoly c) :
    UPoly fun a => min (v a) (c a) :=
  isPolyTime_congr (upoly_bitsVal_min (hv.comp polyEncode) hc) (fun a => by
    simp [bitEncode_nat, bitsVal_encodeNat])

end bits

end Cslib.Complexity.PolynomialEncoding
