/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.EngineRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# What the pair-table machine computes

On rows that all have the length of the first row, the machine builds the table of the first row
and updates it by every other row, ending with `finalTab` and no mismatch flag; a row of another
length raises the flag.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

open MetaMathlibExt BitstringEncoding

/-- The cells created by the partner loop in build mode. -/
def buildPart (a : E) : List E → List E → List Cell
  | [], _ => []
  | b :: bs, M => mkCell a b M.isEmpty :: buildPart a bs (M ++ [b])

theorem partner_build (a : E) (bs M : List E) (F : List Cell) :
    partnerRun true a bs M F = (F, buildPart a bs M, false) := by
  induction bs generalizing M with
  | nil => simp [partnerRun, buildPart]
  | cons b bs ih => simp [partnerRun, buildPart, ih]

theorem buildPart_ne_nil (a : E) (bs : List E) (b : E) (M : List E) :
    buildPart a bs (b :: M) = bs.map fun b' => mkCell a b' false := by
  induction bs generalizing M with
  | nil => rfl
  | cons c bs ih =>
    have := ih (M := M ++ [c])
    simp only [buildPart, List.isEmpty_cons, List.map_cons, List.cons_append]
    simpa using ih (M := M ++ [c])

theorem row_build (u : List E) (F : List Cell) : rowRun true u F = (F, tab0 u, false) := by
  induction u with
  | nil => simp [rowRun, tab0, pairsList]
  | cons a t ih =>
    simp only [rowRun, partner_build, ih]
    simp only [buildPart, List.nil_append, List.isEmpty_nil]
    rw [buildPart_ne_nil a t a []]
    simp [tab0, pairsList, List.map_append, List.map_map, Function.comp_def]

theorem partner_false (a : E) (bs : List E) :
    ∀ (M : List E) (F : List Cell), (partnerRun false a bs M F).2.2 = decide (F.length < bs.length)
        ∧
      (bs.length ≤ F.length → (partnerRun false a bs M F).1 = F.drop bs.length ∧
        (partnerRun false a bs M F).2.1 = List.zipWith (fun b c => updCell a b c) bs F) := by
  induction bs with
  | nil => intro M F; simp [partnerRun]
  | cons b bs ih =>
    intro M F
    cases F with
    | nil => simp [partnerRun]
    | cons c f =>
      obtain ⟨h1, h2⟩ := ih (M ++ [b]) f
      refine ⟨?_, fun h => ?_⟩
      · simp [partnerRun, h1]
      · have h' : bs.length ≤ f.length := by simp at h; omega
        obtain ⟨h3, h4⟩ := h2 h'
        simp [partnerRun, h3, h4]

theorem len_pairsList_cons (a : E) (t : List E) :
    (pairsList (a :: t)).length = (t.length + 1) + (pairsList t).length := by
  simp [pairsList]; omega

theorem len_pairsList (u : List E) :
    2 * (pairsList u).length = u.length * (u.length + 1) := by
  induction u with
  | nil => simp [pairsList]
  | cons a t ih =>
    rw [len_pairsList_cons, List.length_cons]
    nlinarith [ih]

theorem len_pairsList_inj (u v : List E) :
    (pairsList u).length = (pairsList v).length ↔ u.length = v.length := by
  constructor
  · intro h
    have h1 := len_pairsList u
    have h2 := len_pairsList v
    rw [h] at h1
    have : u.length * (u.length + 1) = v.length * (v.length + 1) := by omega
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hl | hl <;> nlinarith
  · intro h; have := len_pairsList u; have := len_pairsList v; rw [h] at *; omega

theorem zipWith_take_left {α β γ : Type} (f : α → β → γ) (l : List α) :
    ∀ F : List β, l.length ≤ F.length →
      List.zipWith f l F = List.zipWith f l (F.take l.length) := by
  induction l with
  | nil => intro F _; simp
  | cons a l ih =>
    intro F h
    cases F with
    | nil => simp at h
    | cons c F => simp [ih F (by simpa using h)]

theorem zipWith_first_block (a : E) (t : List E) (G : List Cell) :
    List.zipWith (fun p c => updCell p.1 p.2.1 c) ((a, a, true) :: t.map fun b => (a, b, false)) G =
      List.zipWith (fun b c => updCell a b c) (a :: t) G := by
  cases G with
  | nil => simp
  | cons c G => simp [List.zipWith_map_left]

theorem row_false (u : List E) : ∀ F : List Cell,
    (rowRun false u F).2.2 = decide (F.length < (pairsList u).length) ∧
      ((pairsList u).length ≤ F.length →
        (rowRun false u F).1 = F.drop (pairsList u).length ∧
        (rowRun false u F).2.1 =
          List.zipWith (fun t c => updCell t.1 t.2.1 c) (pairsList u) F) := by
  induction u with
  | nil => intro F; simp [rowRun, pairsList]
  | cons a t ih =>
    intro F
    obtain ⟨p1, p2⟩ := partner_false a (a :: t) [] F
    rw [len_pairsList_cons]
    simp only [rowRun, List.length_cons] at p1 p2 ⊢
    by_cases hF : F.length < t.length + 1
    · refine ⟨?_, fun h => absurd h (by omega)⟩
      simp [p1, hF]
      omega
    · have hF' : t.length + 1 ≤ F.length := by omega
      obtain ⟨q1, q2⟩ := p2 hF'
      obtain ⟨r1, r2⟩ := ih ((partnerRun false a (a :: t) [] F).1)
      rw [q1] at r1 r2 ⊢
      refine ⟨?_, fun h => ?_⟩
      · simp [p1, hF, r1]; omega
      · have h' : (pairsList t).length ≤ (F.drop (t.length + 1)).length := by simp; omega
        obtain ⟨r3, r4⟩ := r2 h'
        refine ⟨by rw [r3, List.drop_drop], ?_⟩
        rw [q2, r4]
        have hk : pairsList (a :: t) =
            ((a, a, true) :: t.map fun b => (a, b, false)) ++ pairsList t := by simp [pairsList]
        rw [hk]
        have hlen : (t.length + 1) ≤ F.length := hF'
        conv_rhs => rw [← List.take_append_drop (t.length + 1) F]
        rw [List.zipWith_append (by simp; omega), zipWith_first_block,
          zipWith_take_left _ (a :: t) F (by simpa using hF')]
        simp

theorem rowPass_length (u : List E) (F : List Cell) (h : F.length = (pairsList u).length) :
    (rowPass u F).length = (pairsList u).length := by
  simp [rowPass, h]

theorem row_chk (u : List E) (F : List Cell) :
    ((rowRun false u F).2.2 || !(rowRun false u F).1.isEmpty) =
      !decide (F.length = (pairsList u).length) := by
  obtain ⟨h1, h2⟩ := row_false u F
  by_cases hF : (pairsList u).length ≤ F.length
  · obtain ⟨h3, h4⟩ := h2 hF
    rw [h1, h3]
    by_cases hE : F.length = (pairsList u).length
    · have : (List.drop (pairsList u).length F).isEmpty = true := by
        simp [List.drop_eq_nil_iff]; omega
      simp [this, hE]
    · have : (List.drop (pairsList u).length F).isEmpty = false := by
        simp [List.drop_eq_nil_iff]; omega
      simp [this, hE]
  · have : F.length < (pairsList u).length := by omega
    simp [h1, this]; omega

theorem row_eq (u : List E) (F : List Cell) (h : F.length = (pairsList u).length) :
    (rowRun false u F).2.1 = rowPass u F := by
  have := ((row_false u F).2 (by omega)).2
  exact this

theorem loop_tail (R : List (List E)) : ∀ (u : List E) (F : List Cell),
    ((loopRun false R u F).2 = false ↔
      (F.length = (pairsList u).length ∧ ∀ r ∈ R, r.length = u.length)) ∧
    ((F.length = (pairsList u).length ∧ ∀ r ∈ R, r.length = u.length) →
      (loopRun false R u F).1 = R.foldl (fun T v => rowPass v T) (rowPass u F)) := by
  induction R with
  | nil =>
    intro u F
    have hc := row_chk u F
    simp only [loopRun, hc]
    refine ⟨by simp, fun h => ?_⟩
    simp [row_eq u F h.1]
  | cons r R ih =>
    intro u F
    have hc := row_chk u F
    by_cases hE : F.length = (pairsList u).length
    · obtain ⟨i1, i2⟩ := ih r (rowPass u F)
      have hrp := rowPass_length u F hE
      have hx := row_eq u F hE
      simp only [loopRun, hx, hc, hE, decide_true, Bool.not_true, Bool.false_or]
      rw [hrp, len_pairsList_inj] at i1 i2
      refine ⟨?_, fun h => ?_⟩
      · rw [i1]
        simp only [List.mem_cons, forall_eq_or_imp, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, fun x hx => by have := h2 x hx; omega⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, fun x hx => by have := h2 x hx; omega⟩
      · simp only [List.foldl_cons]
        obtain ⟨h1, h2⟩ := h
        simp only [List.mem_cons, forall_eq_or_imp] at h2
        exact i2 ⟨by omega, fun x hx => by have := h2.2 x hx; omega⟩
    · have : (!decide (F.length = (pairsList u).length)) = true := by simp [hE]
      simp only [loopRun, hc, this, Bool.true_or]
      simp [hE]

theorem tab0_length (Lh : List E) : (tab0 Lh).length = (pairsList Lh).length := by
  simp [tab0]

theorem loop_true (rows : List (List E)) (Lh : List E) :
    ((loopRun true rows Lh []).2 = false ↔ ∀ u ∈ rows, u.length = Lh.length) ∧
    ((∀ u ∈ rows, u.length = Lh.length) → (loopRun true rows Lh []).1 = finalTab Lh rows) := by
  cases rows with
  | nil => simp [loopRun, row_build, finalTab]
  | cons r R =>
    obtain ⟨i1, i2⟩ := loop_tail R r (tab0 Lh)
    simp only [loopRun, row_build, List.isEmpty_nil, Bool.not_true, Bool.or_false,
      Bool.false_or]
    rw [tab0_length, len_pairsList_inj] at i1 i2
    refine ⟨?_, fun h => ?_⟩
    · rw [i1]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, fun x hx => by have := h2 x hx; omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, fun x hx => by have := h2 x hx; omega⟩
    · simp only [List.mem_cons, forall_eq_or_imp] at h
      rw [i2 ⟨by omega, fun x hx => by have := h.2 x hx; omega⟩]
      rfl

/-- The initial state of the machine: the first row builds the table. -/
def init1 (rows : List (List E)) (Lh : List E) (bad0 : Bool) (fuel : RawBits) : St :=
  ⟨rows, Lh, [], [], [], [], true, bad0, false, fuel⟩

/-- The state after the last step. -/
def final1 (rows : List (List E)) (Lh : List E) (bad0 : Bool) (fuel : RawBits) : St :=
  ⟨[], [], [], [], (loopRun true rows Lh []).1, [], rows.isEmpty,
    bad0 || (loopRun true rows Lh []).2, true, fuel⟩

theorem run1 (rows : List (List E)) (Lh : List E) (bad0 : Bool) (fuel : RawBits) :
    tick1^[loopTicks rows Lh] (init1 rows Lh bad0 fuel) = final1 rows Lh bad0 fuel := by
  rw [init1, run_loop]
  simp [final1]

theorem tick1_iter_fin (s : St) (h : s.fin = true) (k : ℕ) : tick1^[k] s = s := by
  obtain ⟨R, I, M, V, F, B, bd, bad, fin, fuel⟩ := s
  simp only at h
  subst h
  exact Function.iterate_fixed (tick1_fin R I M V F B bd bad fuel) k

theorem run1_fin (rows : List (List E)) (Lh : List E) (bad0 : Bool) (fuel : RawBits) (n : ℕ)
    (h : (tick1^[n] (init1 rows Lh bad0 fuel)).fin = true) :
    tick1^[n] (init1 rows Lh bad0 fuel) = final1 rows Lh bad0 fuel := by
  have hf := run1 rows Lh bad0 fuel
  have hfin : (final1 rows Lh bad0 fuel).fin = true := rfl
  by_cases hn : loopTicks rows Lh ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm, Function.iterate_add_apply, hf, tick1_iter_fin _ hfin]
  · have hn' : n ≤ loopTicks rows Lh := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn'
    rw [← hf, hk, Nat.add_comm, Function.iterate_add_apply, tick1_iter_fin _ h]

theorem run1_ge (rows : List (List E)) (Lh : List E) (bad0 : Bool) (fuel : RawBits) (n : ℕ)
    (hn : loopTicks rows Lh ≤ n) :
    tick1^[n] (init1 rows Lh bad0 fuel) = final1 rows Lh bad0 fuel := by
  have hf := run1 rows Lh bad0 fuel
  have hfin : (final1 rows Lh bad0 fuel).fin = true := rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, Function.iterate_add_apply, hf, tick1_iter_fin _ hfin]

theorem len_init1_fuel (rows : List (List E)) (Lh : List E) (bad0 : Bool) (fuel : RawBits) :
    fuel.bits.length ≤ (bitEncode (init1 rows Lh bad0 fuel)).length := by
  rw [len_St]
  simp only [init1, bitEncode_raw]
  omega

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP
