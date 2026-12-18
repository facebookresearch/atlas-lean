/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListLoops
public import MathlibExt.Data.List.ReachClosure
import Mathlib.Tactic.Linarith

/-!
# Polynomially realized standard list functions

Quantifiers, counts, indexing, first-occurrence positions, appending, indexed maps, quantifiers
and counts over the indices of a list, pairwise tests and relaxation closures, each with a context,
as left folds with bounded growth (`PolyFun.foldlCtx`) or clamped folds (`PolyFun.foldlClamp`).
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.NatArith Cslib.Complexity.PolynomialEncoding.StreamScan

namespace PolyFun

variable {δ β γ : Type} [BitstringEncoding δ] [BitstringEncoding β] [BitstringEncoding γ]
  [Inhabited γ]

theorem length_bitEncode_bool (b : Bool) : (bitEncode b).length = 1 := rfl

theorem size_succ_le (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self n
  omega

theorem length_bitEncode_succ (n : ℕ) : (bitEncode (n + 1)).length ≤ (bitEncode n).length + 1 := by
  rw [length_bitEncode_nat, length_bitEncode_nat]; exact size_succ_le n

/-! ### Quantifiers and counts -/

omit [BitstringEncoding γ] [Inhabited γ] in
theorem all_eq_foldl (f : γ → Bool) : ∀ (l : List γ) (s : Bool),
    l.foldl (fun s x => s && f x) s = (s && l.all f)
  | [], s => by simp
  | x :: l, s => by rw [List.foldl_cons, all_eq_foldl f l]; simp [Bool.and_assoc]

/- **Universal quantification over a list, with a context.** -/
theorem allCtx {P : δ × γ → Bool} (hP : PolyFun P) :
    PolyFun (fun p : δ × List γ => p.2.all fun x => P (p.1, x)) := by
  have h1 : PolyFun (fun q : (δ × Bool) × γ => q.1.2) := fst.comp snd
  have h2 : PolyFun (fun q : (δ × Bool) × γ => P (q.1.1, q.2)) := (pair (fst.comp fst) snd).comp hP
  have hstep : PolyFun (fun q : (δ × Bool) × γ => q.1.2 && P (q.1.1, q.2)) :=
    (ite h1 h2 (const false)).congr fun q => by cases q.1.2 <;> simp
  have h := foldlCtx hstep 0 fun t s x => by
    rw [length_bitEncode_bool, length_bitEncode_bool]; omega
  refine ((pair fst (pair (const true) snd)).comp h).congr fun p => ?_
  simp only
  rw [all_eq_foldl (fun x => P (p.1, x)), Bool.true_and]

omit [BitstringEncoding γ] [Inhabited γ] in
theorem count_eq_foldl (f : γ → Bool) : ∀ (l : List γ) (s : ℕ),
    l.foldl (fun s x => s + if f x then 1 else 0) s = s + (l.filter f).length
  | [], s => by simp
  | x :: l, s => by
    rw [List.foldl_cons, count_eq_foldl f l, List.filter_cons]
    split <;> simp
    omega

/- **Counting the elements of a list satisfying a predicate, with a context.** -/
theorem countCtx {P : δ × γ → Bool} (hP : PolyFun P) :
    PolyFun (fun p : δ × List γ => (p.2.filter fun x => P (p.1, x)).length) := by
  have hA : PolyFun (fun q : (δ × ℕ) × γ => q.1.2) := fst.comp snd
  have h2 : PolyFun (fun q : (δ × ℕ) × γ => P (q.1.1, q.2)) := (pair (fst.comp fst) snd).comp hP
  have hB : PolyFun (fun q : (δ × ℕ) × γ => if P (q.1.1, q.2) then 1 else 0) :=
    ite h2 (const 1) (const 0)
  have hstep : PolyFun (fun q : (δ × ℕ) × γ => q.1.2 + if P (q.1.1, q.2) then 1 else 0) :=
    ((pair hA hB).comp polyFun_add).congr fun q => rfl
  have h := foldlCtx hstep 1 fun t s x => by
    dsimp only
    split
    · have := length_bitEncode_succ s; omega
    · simp only [add_zero]; omega
  refine ((pair fst (pair (const 0) snd)).comp h).congr fun p => ?_
  simp only
  rw [count_eq_foldl (fun x => P (p.1, x)), zero_add]

/-! ### Indexing -/

omit [BitstringEncoding γ] [Inhabited γ] in
theorem getD_eq_foldl (k : ℕ) (d : γ) : ∀ (l : List γ) (j : ℕ) (r : γ), j ≤ k →
    (l.foldl (fun s x => (s.1 + 1, if s.1 = k then x else s.2)) (j, r)).2 =
      if k < j + l.length then l.getD (k - j) d else r
  | [], j, r, hj => by simp; omega
  | x :: l, j, r, hj => by
    rw [List.foldl_cons]
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true]
      have : ∀ (l : List γ) (j' : ℕ) (x : γ), j < j' →
          (l.foldl (fun s x => (s.1 + 1, if s.1 = j then x else s.2)) (j', x)).2 = x := by
        intro l
        induction l with
        | nil => intro _ _ _; rfl
        | cons y l ih =>
          intro j' x hj'
          rw [List.foldl_cons]
          simp only [show j' ≠ j by omega, ite_false]
          exact ih _ _ (by omega)
      rw [this l (j + 1) x (by omega)]
      simp
    · simp only [hjk, ite_false]
      rw [getD_eq_foldl k d l (j + 1) r (by omega)]
      have hk : k - j = (k - (j + 1)) + 1 := by omega
      simp only [List.length_cons]
      split_ifs with h1 h2 h2
      · rw [hk, List.getD_cons_succ]
      · omega
      · omega
      · rfl

/- **Indexing a list with a default.** -/
theorem getD (d : γ) : PolyFun (fun p : List γ × ℕ => p.1.getD p.2 d) := by
  have hj : PolyFun (fun q : (ℕ × (ℕ × γ)) × γ => q.1.2.1) := fst.comp (snd.comp fst)
  have hk : PolyFun (fun q : (ℕ × (ℕ × γ)) × γ => q.1.1) := fst.comp fst
  have hr : PolyFun (fun q : (ℕ × (ℕ × γ)) × γ => q.1.2.2) := fst.comp (snd.comp snd)
  have hx : PolyFun (fun q : (ℕ × (ℕ × γ)) × γ => q.2) := snd
  have hinc : PolyFun (fun q : (ℕ × (ℕ × γ)) × γ => q.1.2.1 + 1) :=
    ((pair hj (const 1)).comp polyFun_add).congr fun q => rfl
  have heq : PolyFun (fun q : (ℕ × (ℕ × γ)) × γ => decide (q.1.2.1 = q.1.1)) :=
    ((pair hj hk).comp polyFun_eq).congr fun q => rfl
  have hstep : PolyFun (fun q : (ℕ × (ℕ × γ)) × γ =>
      (q.1.2.1 + 1, if q.1.2.1 = q.1.1 then q.2 else q.1.2.2)) :=
    (pair hinc (ite heq hx hr)).congr fun q => by simp
  have h := foldlCtx hstep 2 fun t s x => by
    obtain ⟨j, r⟩ := s
    simp only [length_bitEncode_pair]
    have := length_bitEncode_succ j
    split <;> omega
  refine ((pair snd (pair (pair (const 0) (const d)) fst)).comp (h.comp snd)).congr fun p => ?_
  obtain ⟨l, k⟩ := p
  simp only
  rw [getD_eq_foldl k d l 0 d (Nat.zero_le _)]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]

/-! ### First occurrences -/

theorem idxOf_eq_foldl (k : ℕ) : ∀ (l : List ℕ) (c : ℕ),
    (l.foldl (fun s x => if s.2 then s else if x = k then (s.1, true) else (s.1 + 1, false))
      (c, false)).1 = c + l.idxOf k
  | [], c => by simp
  | x :: l, c => by
    rw [List.foldl_cons]
    by_cases hx : x = k
    · subst hx
      simp only [ite_true, List.idxOf_cons_self, add_zero]
      have : ∀ (l : List ℕ) (c : ℕ), (l.foldl (fun s y => if s.2 then s else
          if y = x then (s.1, true) else (s.1 + 1, false)) (c, true)).1 = c := by
        intro l
        induction l with
        | nil => intro c; rfl
        | cons y l ih => intro c; rw [List.foldl_cons]; simp only [ite_true]; exact ih c
      exact this l c
    · simp only [Bool.false_eq_true, ite_false, hx]
      rw [idxOf_eq_foldl k l (c + 1), List.idxOf_cons]
      simp only [beq_iff_eq, hx, ite_false]
      omega

/- **The position of the first occurrence of a number in a list.** -/
theorem idxOf : PolyFun (fun p : List ℕ × ℕ => p.1.idxOf p.2) := by
  have hc : PolyFun (fun q : (ℕ × (ℕ × Bool)) × ℕ => q.1.2.1) := fst.comp (snd.comp fst)
  have hb : PolyFun (fun q : (ℕ × (ℕ × Bool)) × ℕ => q.1.2.2) := fst.comp (snd.comp snd)
  have hs : PolyFun (fun q : (ℕ × (ℕ × Bool)) × ℕ => q.1.2) := fst.comp snd
  have heq : PolyFun (fun q : (ℕ × (ℕ × Bool)) × ℕ => decide (q.2 = q.1.1)) :=
    ((pair snd (fst.comp fst)).comp polyFun_eq).congr fun q => rfl
  have hinc : PolyFun (fun q : (ℕ × (ℕ × Bool)) × ℕ => q.1.2.1 + 1) :=
    ((pair hc (const 1)).comp polyFun_add).congr fun q => rfl
  have hstep : PolyFun (fun q : (ℕ × (ℕ × Bool)) × ℕ =>
      if q.1.2.2 then q.1.2 else if q.2 = q.1.1 then (q.1.2.1, true) else (q.1.2.1 + 1, false)) :=
    (ite hb hs (ite heq (pair hc (const true)) (pair hinc (const false)))).congr fun q => by simp
  have h := foldlCtx hstep 2 fun t s x => by
    obtain ⟨c, b⟩ := s
    simp only [length_bitEncode_pair, length_bitEncode_bool]
    have := length_bitEncode_succ c
    split_ifs <;> simp only [length_bitEncode_pair, length_bitEncode_bool] <;> omega
  refine ((pair snd (pair (pair (const 0) (const false)) fst)).comp (h.comp fst)).congr
    fun p => ?_
  obtain ⟨l, k⟩ := p
  simp only
  rw [idxOf_eq_foldl k l 0, zero_add]

/-! ### Appending and indexed maps -/

omit [Inhabited γ] in
theorem bitEncode_snoc (x : γ) : ∀ l : List γ,
    bitEncode (l ++ [x]) = bitEncode l ++ delimit (bitEncode x)
  | [] => by rw [List.nil_append, bitEncode_list_cons, bitEncode_list_nil]; simp
  | y :: l => by
    rw [List.cons_append, bitEncode_list_cons, bitEncode_list_cons, bitEncode_snoc x l,
      List.append_assoc]

omit [Inhabited γ] in
theorem snoc : PolyFun (fun p : List γ × γ => p.1 ++ [p.2]) := by
  refine ⟨fun x => payload x ++ delimit (suffix x),
    polyAppend isPolyTime_payload (isPolyTime_suffix.comp polyDelimit), fun p => ?_⟩
  change payload (delimit (bitEncode p.1) ++ bitEncode p.2) ++
    delimit (suffix (delimit (bitEncode p.1) ++ bitEncode p.2)) = _
  rw [payload_delimit_append, suffix_delimit_append, bitEncode_snoc]

omit [BitstringEncoding γ] [Inhabited γ] in
theorem mapIdx_eq_foldl (f : ℕ → γ → Bool) : ∀ (l : List γ) (j : ℕ) (acc : List Bool),
    (l.foldl (fun s b => (s.1 + 1, s.2 ++ [f s.1 b])) (j, acc)).2 =
      acc ++ l.mapIdx (fun e b => f (j + e) b)
  | [], j, acc => by simp
  | b :: l, j, acc => by
    rw [List.foldl_cons, mapIdx_eq_foldl f l (j + 1)]
    simp only [List.mapIdx_cons, add_zero, List.append_assoc, List.cons_append, List.nil_append]
    congr 2
    refine congrArg (fun g => List.mapIdx g l) ?_
    funext e c
    congr 1
    omega

/- **Indexed maps into Booleans, with a context.** -/
theorem mapIdxCtx {f : δ × ℕ × γ → Bool} (hf : PolyFun f) :
    PolyFun (fun p : δ × List γ => p.2.mapIdx fun e b => f (p.1, e, b)) := by
  have hj : PolyFun (fun q : (δ × (ℕ × List Bool)) × γ => q.1.2.1) := fst.comp (snd.comp fst)
  have hacc : PolyFun (fun q : (δ × (ℕ × List Bool)) × γ => q.1.2.2) := fst.comp (snd.comp snd)
  have hval : PolyFun (fun q : (δ × (ℕ × List Bool)) × γ => f (q.1.1, q.1.2.1, q.2)) :=
    (pair (fst.comp fst) (pair hj snd)).comp hf
  have hstep : PolyFun (fun q : (δ × (ℕ × List Bool)) × γ =>
      (q.1.2.1 + 1, q.1.2.2 ++ [f (q.1.1, q.1.2.1, q.2)])) :=
    pair (((pair hj (const 1)).comp polyFun_add).congr fun q => rfl)
      (((pair hacc hval).comp snoc).congr fun q => rfl)
  have h := foldlCtx hstep 5 fun t s x => by
    obtain ⟨j, acc⟩ := s
    simp only [length_bitEncode_pair]
    have h1 := length_bitEncode_succ j
    have h2 : (bitEncode (acc ++ [f (t, j, x)])).length = (bitEncode acc).length + 3 := by
      induction acc with
      | nil => rfl
      | cons y l ih =>
        rw [List.cons_append, length_bitEncode_list_cons, length_bitEncode_list_cons, ih]
        omega
    rw [h2]
    omega
  refine ((pair fst (pair (pair (const 0) (const [])) snd)).comp h |>.comp snd).congr fun p => ?_
  obtain ⟨t, l⟩ := p
  simp only
  rw [mapIdx_eq_foldl (fun e b => f (t, e, b)) l 0 []]
  simp

/-! ### Folds over a range, driven by a list -/

theorem range_eq_foldl {α : Type} (P : ℕ → Bool) : ∀ (L : List α) (j : ℕ) (s : Bool),
    (L.foldl (fun q _ => (q.1 + 1, q.2 && P q.1)) (j, s)).2 =
      (s && (List.range' j L.length).all P)
  | [], j, s => by simp
  | x :: L, j, s => by
    rw [List.foldl_cons, range_eq_foldl P L (j + 1), List.length_cons, List.range'_succ]
    simp [Bool.and_assoc]

/- **Universal quantification over the indices of a list, with a context.** -/
theorem allIdx {P : δ × ℕ → Bool} (hP : PolyFun P) :
    PolyFun (fun p : δ × List γ => (List.range p.2.length).all fun v => P (p.1, v)) := by
  have hj : PolyFun (fun q : (δ × (ℕ × Bool)) × γ => q.1.2.1) := fst.comp (snd.comp fst)
  have hb : PolyFun (fun q : (δ × (ℕ × Bool)) × γ => q.1.2.2) := fst.comp (snd.comp snd)
  have hP' : PolyFun (fun q : (δ × (ℕ × Bool)) × γ => P (q.1.1, q.1.2.1)) :=
    (pair (fst.comp fst) hj).comp hP
  have hstep : PolyFun (fun q : (δ × (ℕ × Bool)) × γ =>
      (q.1.2.1 + 1, q.1.2.2 && P (q.1.1, q.1.2.1))) :=
    pair (((pair hj (const 1)).comp polyFun_add).congr fun q => rfl)
      ((ite hb hP' (const false)).congr fun q => by cases q.1.2.2 <;> simp)
  have h := foldlCtx hstep 2 fun t s x => by
    obtain ⟨j, b⟩ := s
    simp only [length_bitEncode_pair, length_bitEncode_bool]
    have := length_bitEncode_succ j
    omega
  refine ((pair fst (pair (pair (const 0) (const true)) snd)).comp h |>.comp snd).congr
    fun p => ?_
  obtain ⟨t, L⟩ := p
  simp only
  rw [range_eq_foldl (fun v => P (t, v)) L 0 true, Bool.true_and, List.range_eq_range']

theorem length_bitEncode_bools (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      rw [length_bitEncode_list_cons, ih, List.length_cons, length_bitEncode_bool]; omega

/- **Relaxation closure, with a context.** The number of rounds and of flags is the length of a
driver list, and the predecessors enter only through the test for a flagged predecessor. -/
theorem closureCtx {preds : δ → ℕ → List ℕ}
    (hq : PolyFun (fun q : δ × ℕ × List Bool => (preds q.1 q.2.1).any fun d =>
        q.2.2.getD d false)) :
    PolyFun (fun p : δ × List γ × ℕ => ReachClosure.closure p.2.1.length (preds p.1) p.2.2) := by
  -- the start
  have hinit : PolyFun (fun p : δ × List γ × ℕ => ReachClosure.init p.2.1.length p.2.2) := by
    have h0 : PolyFun (fun q : ℕ × ℕ × γ => decide (q.2.1 = q.1)) :=
      ((pair (snd.comp fst) fst).comp polyFun_eq).congr fun q => rfl
    refine ((pair (snd.comp snd) (snd.comp fst)).comp (mapIdxCtx h0)).congr fun p => ?_
    simp only [ReachClosure.init]
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp
  -- one round
  have hround : PolyFun (fun p : δ × List Bool => ReachClosure.round (preds p.1) p.2) := by
    have h1 : PolyFun (fun q : (δ × List Bool) × ℕ × Bool =>
        q.2.2 || (preds q.1.1 q.2.1).any fun d => q.1.2.getD d false) := by
      have h2 : PolyFun (fun q : (δ × List Bool) × ℕ × Bool =>
          (preds q.1.1 q.2.1).any fun d => q.1.2.getD d false) :=
        ((pair (fst.comp fst) (pair (snd.comp fst) (fst.comp snd))).comp hq).congr fun q => rfl
      exact (ite (snd.comp snd) (const true) h2).congr fun q => by cases q.2.2 <;> simp
    exact ((pair (pair fst snd) snd).comp (mapIdxCtx h1)).congr fun p => rfl
  -- the rounds
  have hstep : PolyFun (fun q : (δ × List Bool) × Bool => ReachClosure.round (preds q.1.1) q.1.2) :=
    fst.comp hround
  have hfold := foldlCtx hstep 0 fun t s x => by
    dsimp only
    rw [length_bitEncode_bools, length_bitEncode_bools, ReachClosure.length_round]; omega
  exact ((pair fst (pair hinit hinit)).comp hfold).congr fun p => rfl

/-! ### Appending lists and keeping flags -/

omit [Inhabited γ] in
theorem bitEncode_append : ∀ l l' : List γ, bitEncode (l ++ l') = bitEncode l ++ bitEncode l'
  | [], l' => by rw [List.nil_append, bitEncode_list_nil, List.nil_append]
  | y :: l, l' => by
    rw [List.cons_append, bitEncode_list_cons, bitEncode_list_cons, bitEncode_append l l',
      List.append_assoc]

omit [Inhabited γ] in
theorem append : PolyFun (fun p : List γ × List γ => p.1 ++ p.2) := by
  refine ⟨fun x => payload x ++ suffix x, polyAppend isPolyTime_payload isPolyTime_suffix,
    fun p => ?_⟩
  change payload (delimit (bitEncode p.1) ++ bitEncode p.2) ++
    suffix (delimit (bitEncode p.1) ++ bitEncode p.2) = _
  rw [payload_delimit_append, suffix_delimit_append, bitEncode_append]

theorem filter_eq_foldl : ∀ (l acc : List Bool),
    l.foldl (fun s b => if b then s ++ [b] else s) acc = acc ++ l.filter id
  | [], acc => by simp
  | b :: l, acc => by
    rw [List.foldl_cons, List.filter_cons]
    cases b <;> simp [filter_eq_foldl l]

/- Keeping the `true` entries of a Boolean list. -/
theorem filterTrue : PolyFun (fun l : List Bool => l.filter id) := by
  have hstep : PolyFun (fun q : (ℕ × List Bool) × Bool => if q.2 then q.1.2 ++ [q.2] else q.1.2) :=
    ite snd ((pair (fst.comp snd) snd).comp snoc) (fst.comp snd)
  have h := foldlCtx hstep 3 fun t s x => by
    dsimp only
    split
    · rw [length_bitEncode_bools, length_bitEncode_bools, List.length_append]; simp; omega
    · omega
  refine ((pair (const 0) (pair (const []) id')).comp h).congr fun l => ?_
  simp only
  rw [filter_eq_foldl, List.nil_append]

/- A Boolean list of length `min n l.length`. -/
def prefixFlags {γ : Type} (n : ℕ) (l : List γ) : List Bool :=
  (l.mapIdx fun j _ => decide (j < n)).filter id

theorem length_prefixFlags {γ : Type} (n : ℕ) (l : List γ) :
    (prefixFlags n l).length = min n l.length := by
  unfold prefixFlags
  rw [← List.countP_eq_length_filter]
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.mapIdx_append, List.countP_append, ih]
    simp only [List.mapIdx_cons, List.mapIdx_nil, List.countP_cons, List.countP_nil,
      List.length_append, List.length_singleton, id]
    split_ifs with h <;> simp at h ⊢ <;> omega

theorem prefixFlagsP : PolyFun (fun p : ℕ × List γ => prefixFlags p.1 p.2) := by
  have h0 : PolyFun (fun q : ℕ × ℕ × γ => decide (q.2.1 < q.1)) :=
    ((pair (snd.comp fst) fst).comp polyFun_lt).congr fun q => rfl
  exact ((mapIdxCtx h0).comp filterTrue).congr fun p => rfl

/-! ### Sizes -/

omit [Inhabited γ] in
theorem length_bitEncode_le_of_mem {x : γ} : ∀ {l : List γ}, x ∈ l →
    (bitEncode x).length ≤ (bitEncode l).length
  | [], h => by simp at h
  | y :: l, h => by
    rw [length_bitEncode_list_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := length_bitEncode_le_of_mem h; omega

theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

theorem length_fst_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (bitEncode p.1).length ≤ (bitEncode p).length := by
  rw [length_bitEncode_pair]; omega

theorem length_snd_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (bitEncode p.2).length ≤ (bitEncode p).length := by
  rw [length_bitEncode_pair]; omega

omit [BitstringEncoding β] [BitstringEncoding γ] [Inhabited γ] in
theorem mapIdxGen_eq_foldl (f : ℕ → γ → β) : ∀ (l : List γ) (j : ℕ) (acc : List β),
    (l.foldl (fun s b => (s.1 + 1, s.2 ++ [f s.1 b])) (j, acc)).2 =
      acc ++ l.mapIdx (fun e b => f (j + e) b)
  | [], j, acc => by simp
  | b :: l, j, acc => by
    rw [List.foldl_cons, mapIdxGen_eq_foldl f l (j + 1)]
    simp only [List.mapIdx_cons, add_zero, List.append_assoc, List.cons_append, List.nil_append]
    congr 2
    refine congrArg (fun g => List.mapIdx g l) ?_
    funext e c
    congr 1
    omega

omit [Inhabited γ] in
theorem length_bitEncode_take (l : List γ) (k : ℕ) :
    (bitEncode (l.take k)).length ≤ (bitEncode l).length := by
  conv_rhs => rw [← List.take_append_drop k l]
  rw [bitEncode_append, List.length_append]; omega

/- `K` copies of the encoding of the input, as a padding value. -/
theorem padK {α : Type} [BitstringEncoding α] (K : ℕ) :
    PolyFun (fun x : α => (⟨(List.replicate K (bitEncode x)).flatten⟩ : Raw)) :=
  ⟨_, isPolyTime_copies K, fun _ => rfl⟩

theorem length_padK {α : Type} [BitstringEncoding α] (K : ℕ) (x : α) :
    (bitEncode (⟨(List.replicate K (bitEncode x)).flatten⟩ : Raw)).length =
      K * (bitEncode x).length := by
  simp [List.length_flatten, List.sum_replicate]

/- **Indexed maps with a size bound through a padding value of the context.** -/
theorem mapIdxPad {ε : Type} [BitstringEncoding ε] {f : δ × ℕ × γ → β}
    (hf : PolyFun f) {g : δ → ε} (hg : PolyFun g) (c : ℕ)
    (hc : ∀ t e x, 2 * (bitEncode (f (t, e, x))).length + 1 ≤
      (bitEncode x).length + (bitEncode (g t)).length + c) :
    PolyFun (fun p : δ × List γ => p.2.mapIdx fun e b => f (p.1, e, b)) := by
  let stepP : ((δ × ε) × (ℕ × List β)) × γ → ℕ × List β :=
    fun q => (q.1.2.1 + 1, q.1.2.2 ++ [f (q.1.1.1, q.1.2.1, q.2)])
  have hj : PolyFun (fun q : ((δ × ε) × (ℕ × List β)) × γ => q.1.2.1) := fst.comp (snd.comp fst)
  have hacc : PolyFun (fun q : ((δ × ε) × (ℕ × List β)) × γ => q.1.2.2) :=
    fst.comp (snd.comp snd)
  have hval : PolyFun (fun q : ((δ × ε) × (ℕ × List β)) × γ => f (q.1.1.1, q.1.2.1, q.2)) :=
    (pair (fst.comp (fst.comp fst)) (pair hj snd)).comp hf
  have hstep : PolyFun stepP :=
    pair (((pair hj (const 1)).comp polyFun_add).congr fun q => rfl)
      (((pair hacc hval).comp snoc).congr fun q => rfl)
  have h := foldlClamp (c + 2) hstep
  have hin : PolyFun (fun p : δ × List γ => ((p.1, g p.1), ((0 : ℕ), ([] : List β)), p.2)) :=
    pair (pair fst (fst.comp hg)) (pair (pair (const 0) (const [])) snd)
  refine ((hin.comp h).comp snd).congr fun p => ?_
  obtain ⟨t, l⟩ := p
  simp only
  rw [foldl_clampStep]
  · simp only [stepP]
    rw [mapIdxGen_eq_foldl (fun e b => f (t, e, b)) l 0 []]
    simp
  · intro k x _ s' _ _
    obtain ⟨j, acc⟩ := s'
    simp only [stepP, length_bitEncode_pair]
    have h1 := length_bitEncode_succ j
    rw [bitEncode_snoc, List.length_append, length_delimit]
    have := hc t j x
    have h2 := length_snd_le (t, g t)
    simp only at h2
    omega

/-! ### Existential quantifiers, lengths, pairwise tests and index counts -/

/- **Existential quantification over a list, with a context.** -/
theorem anyCtx {P : δ × γ → Bool} (hP : PolyFun P) :
    PolyFun (fun p : δ × List γ => p.2.any fun x => P (p.1, x)) := by
  have hn : PolyFun (fun q : δ × γ => !P q) :=
    (ite hP (const false) (const true)).congr fun q => by cases P q <;> rfl
  exact ((allCtx hn).comp (ite id' (const false) (const true))).congr fun p => by
    show (if (p.2.all fun x => !P (p.1, x)) = true then false else true) = _
    rw [List.any_eq_not_all_not]
    generalize p.2.all (fun x => !P (p.1, x)) = a
    cases a <;> rfl

theorem length : PolyFun (fun l : List γ => l.length) :=
  ((pair (const 0) id').comp (countCtx (P := fun _ : ℕ × γ => true) (const true))).congr
    fun l => by simp

/- **Pairwise tests, with a context.** -/
theorem pairwiseCtx {R : δ × γ × γ → Bool} (hR : PolyFun R) :
    PolyFun (fun p : δ × List γ => decide (p.2.Pairwise fun a b => R (p.1, a, b) = true)) := by
  -- the inner test at a position `j`: every earlier position `k` is related to `j`
  have hin : PolyFun (fun q : ((δ × List γ) × ℕ) × ℕ =>
      !decide (q.2 < q.1.2) ||
        R (q.1.1.1, q.1.1.2.getD q.2 default, q.1.1.2.getD q.1.2 default)) := by
    have hlt : PolyFun (fun q : ((δ × List γ) × ℕ) × ℕ => decide (q.2 < q.1.2)) :=
      ((pair snd (fst.comp snd)).comp polyFun_lt).congr fun q => rfl
    have hk : PolyFun (fun q : ((δ × List γ) × ℕ) × ℕ => q.1.1.2.getD q.2 default) :=
      (pair (fst.comp (fst.comp snd)) snd).comp (getD default)
    have hj : PolyFun (fun q : ((δ × List γ) × ℕ) × ℕ => q.1.1.2.getD q.1.2 default) :=
      (pair (fst.comp (fst.comp snd)) (fst.comp snd)).comp (getD default)
    have hr : PolyFun (fun q : ((δ × List γ) × ℕ) × ℕ =>
        R (q.1.1.1, q.1.1.2.getD q.2 default, q.1.1.2.getD q.1.2 default)) :=
      (pair (fst.comp (fst.comp fst)) (pair hk hj)).comp hR
    exact (ite hlt hr (const true)).congr fun q => by
      cases decide (q.2 < q.1.2) <;> rfl
  have hj : PolyFun (fun q : (δ × List γ) × ℕ =>
      (List.range q.1.2.length).all fun k =>
        !decide (k < q.2) || R (q.1.1, q.1.2.getD k default, q.1.2.getD q.2 default)) :=
    ((pair id' (fst.comp snd)).comp (allIdx hin)).congr fun q => rfl
  have h := (pair id' snd).comp (allIdx hj)
  refine h.congr fun p => ?_
  obtain ⟨t, l⟩ := p
  simp only
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.pairwise_iff_getElem]
  simp only [List.mem_range, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt]
  constructor
  · intro h k j hk hj hkj
    have := h j hj k (by omega)
    rcases this with h1 | h1
    · omega
    · rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj] at h1
  · intro h j hj k hk
    by_cases hkj : k < j
    · right
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hj]
      exact h k j hk hj hkj
    · left; omega

theorem count_range_eq_foldl (P : ℕ → Bool) {α : Type} : ∀ (L : List α) (j : ℕ) (s : ℕ),
    (L.foldl (fun q _ => (q.1 + 1, q.2 + if P q.1 then 1 else 0)) (j, s)).2 =
      s + ((List.range' j L.length).filter P).length
  | [], j, s => by simp
  | x :: L, j, s => by
    rw [List.foldl_cons, count_range_eq_foldl P L (j + 1), List.length_cons, List.range'_succ,
      List.filter_cons]
    split <;> simp
    omega

/- **Counting the indices of a list satisfying a predicate, with a context.** -/
theorem countIdx {P : δ × ℕ → Bool} (hP : PolyFun P) :
    PolyFun (fun p : δ × List γ =>
        ((List.range p.2.length).filter fun v => P (p.1, v)).length) := by
  have hj : PolyFun (fun q : (δ × (ℕ × ℕ)) × γ => q.1.2.1) := fst.comp (snd.comp fst)
  have hs : PolyFun (fun q : (δ × (ℕ × ℕ)) × γ => q.1.2.2) := fst.comp (snd.comp snd)
  have hP' : PolyFun (fun q : (δ × (ℕ × ℕ)) × γ => P (q.1.1, q.1.2.1)) :=
    (pair (fst.comp fst) hj).comp hP
  have hstep : PolyFun (fun q : (δ × (ℕ × ℕ)) × γ =>
      (q.1.2.1 + 1, q.1.2.2 + if P (q.1.1, q.1.2.1) then 1 else 0)) :=
    pair (((pair hj (const 1)).comp polyFun_add).congr fun q => rfl)
      (((pair hs (ite hP' (const 1) (const 0))).comp polyFun_add).congr fun q => rfl)
  have h := foldlCtx hstep 4 fun t s x => by
    obtain ⟨j, c⟩ := s
    simp only [length_bitEncode_pair]
    have h1 := length_bitEncode_succ j
    have h2 := length_bitEncode_succ c
    split
    · omega
    · rw [add_zero]; omega
  refine ((pair fst (pair (pair (const 0) (const 0)) snd)).comp h |>.comp snd).congr fun p => ?_
  obtain ⟨t, L⟩ := p
  simp only
  rw [count_range_eq_foldl (fun v => P (t, v)) L 0 0, zero_add, List.range_eq_range']

end PolyFun

end Cslib.Complexity.PolynomialEncoding
