/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/kempe.v` in https://github.com/math-comp/fourcolor:
(c) Copyright 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.GeometryLemmas
public import MathlibExt.Combinatorics.FourColor.Jordan

/-!
# Kempe closure of ring traces

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`kempe.v`).

This file defines three operations on chromograms that flip brackets, used to follow the
perimeter of a map as edges are removed:

* `gramNeg w` negates the parity bit of the first `gpop` of `w` not matching an earlier `gpush`;
* `gramFlip w` turns the first unmatched `gpop` of `w` into a `gpush`, and sets the parity bit of
  the next unmatched `gpop` so that the total parity is inverted;
* `gramRot w`, for balanced `w`, matches the left rotations of the traces matched by `w`.

It then proves the Kempe closure of the ring traces of a planar plain quasicubic map, by
induction on the number of darts: an edge incident to the border is chosen with `euler_tree`,
rotated to the front of the border with `gramRot`, and contracted by a double Walkup transform
(`Hypermap.contrMap`); a chromogram of the contracted map is then adjusted with `gramNeg` and
`gramFlip`.

## Main statements

* `match_gramNeg`: `matchg [b] et (gramNeg w) = matchg [!b] et w`.
* `match_gramFlip`: `matchg [] et (gramFlip w) = matchg [true, false] et w ||
  matchg [false, true] et w`.
* `match_gramRot`: `matchg [] (et.rotate 1) (gramRot w) = matchg [] et w`.
* `Hypermap.kempe_map`: the ring traces of a planar plain quasicubic map along a node cycle of
  its border form a Kempe-closed set (Gonthier's `Kempe_map`).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color

/-- Gonthier's `gram_neg_rec n w`: negate the parity bit of the first `gpop` of `w` that closes
none of the `gpush` of `w` nor any of `n` chords opened before `w`. -/
def gramNegRec : ℕ → Chromogram → Chromogram
  | n, .gpush :: w => .gpush :: gramNegRec (n + 1) w
  | n, .gskip :: w => .gskip :: gramNegRec n w
  | n + 1, s :: w => s :: gramNegRec n w
  | 0, .gpop0 :: w => .gpop1 :: w
  | 0, .gpop1 :: w => .gpop0 :: w
  | _, [] => []

/-- Negate the parity bit of the first unmatched `gpop` (Gonthier's `gram_neg`). -/
def gramNeg (w : Chromogram) : Chromogram := gramNegRec 0 w

/-- Gonthier's `gram_flip_rec n w`: change the first `gpop` of `w` that closes none of the
`gpush` of `w` nor any of `n` earlier chords into a `gpush`, negating the parity bit of the next
unmatched `gpop` when the changed symbol was `gpop0`. -/
def gramFlipRec : ℕ → Chromogram → Chromogram
  | n, .gpush :: w => .gpush :: gramFlipRec (n + 1) w
  | n, .gskip :: w => .gskip :: gramFlipRec n w
  | n + 1, s :: w => s :: gramFlipRec n w
  | 0, .gpop0 :: w => .gpush :: gramNeg w
  | 0, .gpop1 :: w => .gpush :: w
  | _, [] => [.gpush]

/-- Change the first unmatched `gpop` into a `gpush` and invert the total parity (Gonthier's
`gram_flip`). -/
def gramFlip (w : Chromogram) : Chromogram := gramFlipRec 0 w

/-- Rotate a balanced chromogram left (Gonthier's `gram_rot`): move the first symbol to the end,
turning a `gpush` into a `gpop1` and flipping its matching `gpop`; an unbalanced chromogram is
left unchanged. -/
def gramRot (w : Chromogram) : Chromogram :=
  if gramBalanced 0 false w || gramBalanced 0 true w then
    match w with
    | .gpush :: w' => gramFlip (w' ++ [.gpop1])
    | .gskip :: w' => w' ++ [.gskip]
    | _ => w
  else w

private theorem matchg_gramNegRec (b₀ : Bool) (w : Chromogram) :
    ∀ (et : Colseq) (lb : List Bool),
      matchg (lb ++ [b₀]) et (gramNegRec lb.length w) = matchg (lb ++ [!b₀]) et w := by
  induction w with
  | nil =>
    intro et lb
    rcases et with _ | ⟨e, et⟩ <;> rcases lb with _ | ⟨b, lb⟩ <;> rfl
  | cons s w ih =>
    intro et lb
    rcases et with _ | ⟨e, et⟩
    · cases s <;> rcases lb with _ | ⟨b, lb⟩ <;> rfl
    rcases lb with _ | ⟨b, lb⟩
    · have h1 := ih et [false]
      have h2 := ih et [true]
      have h0 := ih et []
      clear ih
      cases s <;> cases e <;> cases b₀ <;>
        simp only [gramNegRec, matchg, List.length_cons, List.length_nil, Nat.zero_add,
          List.cons_append, List.nil_append, Bool.not_false, Bool.not_true] at h0 h1 h2 ⊢ <;>
        first | exact h0 | exact h1 | exact h2
    · have h1 := ih et (false :: b :: lb)
      have h2 := ih et (true :: b :: lb)
      have h0 := ih et (b :: lb)
      have h3 := ih et lb
      clear ih
      simp only [List.length_cons, List.cons_append] at h0 h1 h2
      cases s <;> cases e <;> cases b <;>
        simp only [gramNegRec, matchg, List.length_cons, List.cons_append] <;>
        first | exact h0 | exact h1 | exact h2 | exact h3

theorem match_gramNeg (b₀ : Bool) (et : Colseq) (w : Chromogram) :
    matchg [b₀] et (gramNeg w) = matchg [!b₀] et w :=
  matchg_gramNegRec b₀ w et []

private theorem matchg_gramFlipRec (w : Chromogram) :
    ∀ (et : Colseq) (lb : List Bool),
      matchg lb et (gramFlipRec lb.length w) =
        (matchg (lb ++ [true, false]) et w || matchg (lb ++ [false, true]) et w) := by
  induction w with
  | nil =>
    intro et lb
    rcases et with _ | ⟨e, _ | ⟨e', et⟩⟩ <;> rcases lb with _ | ⟨b, lb⟩ <;>
      (try cases e) <;> rfl
  | cons s w ih =>
    intro et lb
    rcases et with _ | ⟨e, et⟩
    · cases s <;> rcases lb with _ | ⟨b, lb⟩ <;> rfl
    rcases lb with _ | ⟨b, lb⟩
    · have h1 := ih et [false]
      have h2 := ih et [true]
      have h0 := ih et []
      clear ih
      cases s <;> cases e <;>
        simp only [gramFlipRec, matchg, match_gramNeg, List.length_cons, List.length_nil,
          Nat.zero_add, List.cons_append, List.nil_append, Bool.not_false, Bool.not_true,
          Bool.false_or, Bool.or_false] at h0 h1 h2 ⊢ <;>
        first | exact h0 | exact h1 | exact h2
    · have h1 := ih et (false :: b :: lb)
      have h2 := ih et (true :: b :: lb)
      have h0 := ih et (b :: lb)
      have h3 := ih et lb
      clear ih
      simp only [List.length_cons, List.cons_append] at h0 h1 h2
      cases s <;> cases e <;> cases b <;>
        simp only [gramFlipRec, matchg, List.length_cons, List.cons_append, Bool.or_false] <;>
        first | exact h0 | exact h1 | exact h2 | exact h3

theorem match_gramFlip (et : Colseq) (w : Chromogram) :
    matchg [] et (gramFlip w) = (matchg [true, false] et w || matchg [false, true] et w) :=
  matchg_gramFlipRec w et []

private theorem matchg_nil_cons (lb : List Bool) (s : GramSymbol) (w : Chromogram) :
    matchg lb [] (s :: w) = false := by
  cases lb <;> rfl

private theorem matchg_cons_nil (lb : List Bool) (e : Color) (et : Colseq) :
    matchg lb (e :: et) [] = false := by
  cases lb <;> rfl

private theorem gramFlipRec_cons (n : ℕ) (v : Chromogram) : ∃ a l, gramFlipRec n v = a :: l := by
  rcases v with _ | ⟨s, v⟩
  · exact ⟨_, _, rfl⟩
  · cases s <;> rcases n with _ | n <;> exact ⟨_, _, rfl⟩

private theorem matchg_append_gskip (e : Color) :
    ∀ (w : Chromogram) (lb : List Bool) (et : Colseq),
      matchg lb (et ++ [e]) (w ++ [.gskip]) = (decide (e = c1) && matchg lb et w)
  | [], lb, [] => by cases e <;> rcases lb with _ | ⟨_, _⟩ <;> simp [matchg]
  | [], lb, x :: et => by
    rcases et with _ | ⟨y, et⟩ <;> cases x <;> rcases lb with _ | ⟨b, lb⟩ <;>
      (try cases b) <;> cases e <;> simp [matchg]
  | s :: w, lb, [] => by
    cases s <;> cases e <;> rcases lb with _ | ⟨b, lb⟩ <;> (try cases b) <;> simp [matchg]
  | s :: w, lb, x :: et => by
    have ih := fun lb' => matchg_append_gskip e w lb' et
    cases s <;> cases x <;> rcases lb with _ | ⟨b, lb⟩ <;> (try cases b) <;>
      simp only [List.cons_append, matchg, ih, Bool.and_false]

private theorem matchg_append_gpop1 (e : Color) :
    ∀ (w : Chromogram) (lb : List Bool) (b b₀ : Bool) (et : Colseq),
      gramBalanced lb.length b₀ w = true →
      matchg (b :: lb) (et ++ [e]) (w ++ [.gpop1]) =
        (decide (e = ccons true (!(lb.getLastD b))) && matchg (belast b lb) et w)
  | [], lb, b, b₀, et, hw => by
    rcases lb with _ | ⟨c, lb⟩
    · rcases et with _ | ⟨x, et⟩
      · cases e <;> cases b <;> simp [matchg, belast, ccons]
      · rcases et with _ | ⟨y, et⟩ <;> cases x <;> cases b <;> cases e <;>
        simp [matchg, matchg_cons_nil, belast, ccons]
    · simp [gramBalanced] at hw
  | s :: w, lb, b, b₀, [], hw => by
    cases s <;> cases e <;> cases b <;> rcases lb with _ | ⟨c, lb⟩ <;> (try cases c) <;>
      simp [matchg, matchg_nil_cons, belast, ccons]
  | s :: w, lb, b, b₀, x :: et, hw => by
    cases s with
    | gpush =>
      have hw' : gramBalanced (b :: lb).length b₀ w = true := by simpa [gramBalanced] using hw
      have h1 := matchg_append_gpop1 e w (b :: lb) false b₀ et hw'
      have h2 := matchg_append_gpop1 e w (b :: lb) true b₀ et hw'
      simp only [List.getLastD_cons, belast] at h1 h2
      cases x <;> simp only [List.cons_append, matchg, h1, h2, Bool.and_false]
    | gskip =>
      have h := matchg_append_gpop1 e w lb b (!b₀) et (by simpa [gramBalanced] using hw)
      cases x <;> simp only [List.cons_append, matchg, h, Bool.and_false]
    | gpop0 =>
      rcases lb with _ | ⟨c, lb⟩
      · simp [gramBalanced] at hw
      have h := matchg_append_gpop1 e w lb c b₀ et (by simpa [gramBalanced] using hw)
      simp only [List.getLastD_cons, belast]
      cases x <;> cases b <;>
        simp only [List.cons_append, matchg, h, Bool.and_false]
    | gpop1 =>
      rcases lb with _ | ⟨c, lb⟩
      · simp [gramBalanced] at hw
      have h := matchg_append_gpop1 e w lb c (!b₀) et (by simpa [gramBalanced] using hw)
      simp only [List.getLastD_cons, belast]
      cases x <;> cases b <;>
        simp only [List.cons_append, matchg, h, Bool.and_false]

/-- Rotating a chromogram follows the rotation of the matched traces (Gonthier's
`match_gram_rot`). -/
theorem match_gramRot (et : Colseq) (w : Chromogram) :
    matchg [] (et.rotate 1) (gramRot w) = matchg [] et w := by
  unfold gramRot
  split_ifs with hb
  · rcases et with _ | ⟨e, et⟩
    · rcases w with _ | ⟨s, w⟩
      · rfl
      · rw [List.rotate_nil, matchg_nil_cons]
        cases s with
        | gpush =>
          obtain ⟨a, l, h⟩ := gramFlipRec_cons 0 (w ++ [.gpop1])
          change matchg [] [] (gramFlipRec 0 (w ++ [.gpop1])) = false
          rw [h, matchg_nil_cons]
        | gskip =>
          rcases w with _ | ⟨t, w⟩ <;> exact matchg_nil_cons _ _ _
        | gpop0 => exact matchg_nil_cons _ _ _
        | gpop1 => exact matchg_nil_cons _ _ _
    rw [List.rotate_cons_succ, List.rotate_zero]
    rcases w with _ | ⟨s, w⟩
    · simp [matchg]
    cases s with
    | gpush =>
      have hb' : ∃ b₀, gramBalanced 1 b₀ w = true := by
        rcases Bool.or_eq_true _ _ ▸ hb with h | h
        exacts [⟨false, h⟩, ⟨true, h⟩]
      obtain ⟨b₀, hb'⟩ := hb'
      dsimp only
      rw [match_gramFlip, matchg_append_gpop1 e w [false] true b₀ et hb',
        matchg_append_gpop1 e w [true] false b₀ et hb']
      cases e <;> simp [matchg, belast, ccons]
    | gskip =>
      dsimp only
      rw [matchg_append_gskip]
      cases e <;> simp [matchg]
    | gpop0 => simp [gramBalanced] at hb
    | gpop1 => simp [gramBalanced] at hb
  · have h1 : matchg [] et w = false := by
      by_contra h
      have := (matchg_balanced (Bool.not_eq_false _ ▸ h)).2
      cases hc : cbit0 (sumt et) <;> simp_all
    have h2 : matchg [] (et.rotate 1) w = false := by
      by_contra h
      have := (matchg_balanced (Bool.not_eq_false _ ▸ h)).2
      cases hc : cbit0 (sumt (et.rotate 1)) <;> simp_all
    rw [h1, h2]

/-! ### Chromogram steps of the main induction -/

/-- The chromogram extending `w` across a contracted edge that encloses a single face: two
`gskip` when the edge colour is `c1`, a closed chord otherwise. -/
def kempeGramA (e : Color) (w : Chromogram) : Chromogram :=
  if e = c1 then .gskip :: .gskip :: w else .gpush :: .gpop0 :: w

theorem match_kempeGramA {e : Color} (he : e ≠ c0) (et : Colseq) (w : Chromogram) :
    matchg [] (e :: e :: et) (kempeGramA e w) = matchg [] et w := by
  cases e <;> simp_all [kempeGramA, matchg]

theorem matchg_kempeGramA {e : Color} {et : Colseq} {w : Chromogram}
    (h : matchg [] et (kempeGramA e w) = true) :
    ∃ e₂ et₂, e₂ ≠ c0 ∧ et = e₂ :: e₂ :: et₂ ∧ matchg [] et₂ w = true := by
  unfold kempeGramA at h
  rcases et with _ | ⟨e₁, _ | ⟨e₂, et⟩⟩
  · split_ifs at h <;> simp [matchg] at h
  · split_ifs at h <;> cases e₁ <;> simp [matchg] at h
  · refine ⟨e₁, et, ?_⟩
    split_ifs at h <;> cases e₁ <;> cases e₂ <;> simp_all [matchg]

/-- The chromogram replacing the first two symbols `s₁ s₂` of a chromogram `s₁ :: s₂ :: w` of
the contracted map, when the contracted edge is incident to an inner node. -/
def kempeGramB (s₁ s₂ : GramSymbol) (w : Chromogram) : Chromogram :=
  if s₁ = .gskip ∨ s₂ = .gskip then .gpush :: gramNeg w
  else .gskip :: if s₂ = .gpush then gramFlip w else w

theorem match_kempeGramB {e₁ e₂ : Color} {et : Colseq} {s₁ s₂ : GramSymbol} {w : Chromogram}
    (he₁ : e₁ ≠ c0) (h : matchg [] (e₂ :: (e₂ + e₁) :: et) (s₁ :: s₂ :: w) = true) :
    matchg [] (e₁ :: et) (kempeGramB s₁ s₂ w) = true := by
  cases e₁ <;> cases e₂ <;> cases s₁ <;> cases s₂ <;>
    simp_all [kempeGramB, matchg, match_gramNeg, match_gramFlip, add_def, addc]

theorem matchg_kempeGramB {e₁ e₂ : Color} {et : Colseq} {s₁ s₂ : GramSymbol} {w : Chromogram}
    (he₁ : e₁ ≠ c0) (h : matchg [] (e₂ :: (e₂ + e₁) :: et) (s₁ :: s₂ :: w) = true)
    {e : Color} {et' : Colseq} (h' : matchg [] (e :: et') (kempeGramB s₁ s₂ w) = true) :
    ∃ e₀, matchg [] (e₀ :: (e₀ + e) :: et') (s₁ :: s₂ :: w) = true := by
  cases e₁ <;> cases e₂ <;> cases s₁ <;> cases s₂ <;>
    simp [matchg, add_def, addc] at h he₁ <;> cases e <;>
    first
    | (exfalso; simp [kempeGramB, matchg] at h'; done)
    | exact ⟨c1, by simpa [kempeGramB, matchg, match_gramNeg, add_def, addc] using h'⟩
    | exact ⟨c2, by simpa [kempeGramB, matchg, match_gramNeg, add_def, addc] using h'⟩
    | exact ⟨c3, by simpa [kempeGramB, matchg, match_gramNeg, add_def, addc] using h'⟩
    | (by_cases hm : matchg [false, true] et' w = true
       · exact ⟨c3, by simpa [matchg, add_def, addc] using hm⟩
       · exact ⟨c2, by simpa [kempeGramB, matchg, match_gramFlip, add_def, addc, hm] using h'⟩)

/-! ### Rotations -/

theorem cyclePath_rotate_one {α : Type*} {e : α → α → Prop} {l : List α}
    (h : CyclePath e l) : CyclePath e (l.rotate 1) := by
  rcases l with _ | ⟨x, _ | ⟨y, q⟩⟩
  · exact h
  · simpa using h
  · simp only [CyclePath, List.cons_append, List.isChain_cons_cons] at h
    obtain ⟨hxy, h⟩ := h
    rw [List.rotate_cons_succ, List.rotate_zero]
    change List.IsChain e ((y :: (q ++ [x])) ++ [y])
    rw [List.isChain_append]
    refine ⟨h, List.isChain_singleton _, ?_⟩
    intro a ha b hb
    have hb' : y = b := by simpa using hb
    rw [← List.cons_append, List.getLast?_concat] at ha
    rw [← Option.some.inj ha, ← hb']
    exact hxy

theorem cyclePath_rotate {α : Type*} {e : α → α → Prop} {l : List α}
    (h : CyclePath e l) (n : ℕ) : CyclePath e (l.rotate n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [← List.rotate_rotate]
    exact cyclePath_rotate_one ih

theorem exists_rotate_eq_cons {α : Type*} {l : List α} {z : α} (hz : z ∈ l) :
    ∃ i p, l.rotate i = z :: p := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  refine ⟨i, l.drop (i + 1) ++ l.take i, ?_⟩
  rw [List.rotate_eq_drop_append_take hi.le, List.drop_eq_getElem_cons hi, List.cons_append]

namespace Hypermap

variable {G : Hypermap}

theorem UcyclePlanarPlainQuasicubic.rotate {r : List G.Dart}
    (h : G.UcyclePlanarPlainQuasicubic r) (n : ℕ) : G.UcyclePlanarPlainQuasicubic (r.rotate n) :=
  { plain := h.plain
    quasicubic := fun x hx => h.quasicubic x (by rwa [List.mem_rotate] at hx)
    ucycle := ⟨cyclePath_rotate h.ucycle.1 n, List.nodup_rotate.2 h.ucycle.2⟩
    planar := h.planar }

/-- The Kempe witness property of a node cycle `r`: every colouring trace of `r` is matched by a
chromogram all of whose matching traces are colouring traces of `r`. -/
def KempeWit (r : List G.Dart) : Prop :=
  ∀ k, Coloring k → ∃ w, matchg [] (trace (r.map k)) w = true ∧
    ∀ et, matchg [] et w = true → RingTrace r et

/-- `KempeWit` stated with right-rotated traces (Gonthier's `urtrace`). -/
def KempeWitU (r : List G.Dart) : Prop :=
  ∀ k, Coloring k → ∃ w, matchg [] (urtrace (r.map k)) w = true ∧
    ∀ et, matchg [] et w = true → ∃ k', Coloring k' ∧ et = urtrace (r.map k')

theorem kempeWit_rotate_one {r : List G.Dart} (h : KempeWit r) : KempeWit (r.rotate 1) := by
  intro k hk
  obtain ⟨w, hw, hall⟩ := h k hk
  refine ⟨gramRot w, ?_, ?_⟩
  · rw [List.map_rotate, trace_rot, match_gramRot]
    exact hw
  · intro et het
    have het' : et = (et.rotate (et.length - 1)).rotate 1 := by
      rw [List.rotate_rotate]
      rcases et with _ | ⟨c, et⟩
      · rfl
      · rw [show (c :: et).length - 1 + 1 = (c :: et).length by simp, List.rotate_length]
    rw [het', match_gramRot] at het
    obtain ⟨k', hk', he⟩ := hall _ het
    refine ⟨k', hk', ?_⟩
    rw [het', he, List.map_rotate, trace_rot]

theorem kempeWit_rotate {r : List G.Dart} (h : KempeWit r) (n : ℕ) : KempeWit (r.rotate n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [← List.rotate_rotate]
    exact kempeWit_rotate_one ih

theorem kempeWit_of_rotate {r : List G.Dart} {n : ℕ} (h : KempeWit (r.rotate n)) :
    KempeWit r := by
  rcases r with _ | ⟨x, q⟩
  · simpa using h
  · have := kempeWit_rotate h ((x :: q).length * n - n)
    rwa [List.rotate_rotate, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left n (by simp)),
      List.rotate_length_mul] at this

theorem kempeWitU_rotate_one_iff (r : List G.Dart) : KempeWitU (r.rotate 1) ↔ KempeWit r := by
  simp only [KempeWitU, KempeWit, RingTrace, List.map_rotate, urtrace_trace]

theorem kempeWitU_iff (r : List G.Dart) : KempeWitU r ↔ KempeWit r := by
  have hr : (r.rotate (r.length - 1)).rotate 1 = r := by
    rw [List.rotate_rotate]
    rcases r with _ | ⟨c, r⟩
    · rfl
    · rw [show (c :: r).length - 1 + 1 = (c :: r).length by simp, List.rotate_length]
  constructor
  · intro h
    rw [← hr, kempeWitU_rotate_one_iff] at h
    exact kempeWit_of_rotate h
  · intro h
    rw [← hr, kempeWitU_rotate_one_iff]
    exact kempeWit_rotate h _

theorem kempeWit_nil : KempeWit ([] : List G.Dart) := by
  intro k hk
  refine ⟨[], rfl, fun et het => ⟨k, hk, ?_⟩⟩
  have := length_eq_of_matchg het
  simp only [List.length_nil] at this
  rw [List.eq_nil_of_length_eq_zero this.symm]
  rfl

theorem cyclePath_map {α β : Type*} (R : α → α → Prop) (f : β → α) (l : List β) :
    CyclePath R (l.map f) ↔ CyclePath (fun a b => R (f a) (f b)) l := by
  rcases l with _ | ⟨x, l⟩
  · simp [CyclePath]
  · simp only [CyclePath, List.map_cons]
    rw [show f x :: l.map f ++ [f x] = (x :: l ++ [x]).map f by simp, List.isChain_map]

theorem cyclePath_congr {α : Type*} {R S : α → α → Prop} (H : ∀ a b, R a b ↔ S a b)
    (l : List α) : CyclePath R l ↔ CyclePath S l := by
  rcases l with _ | ⟨x, l⟩
  · simp [CyclePath]
  · exact List.IsChain.iff H

theorem Coloring.edge_node {k : G.Dart → Color} (hk : Coloring k) (x : G.Dart) :
    k (G.edge (G.node x)) = k x := by
  have := hk.2 (G.edge (G.node x))
  rw [G.face_edge_node] at this
  exact this.symm

/-! ### Contracting an edge incident to the border -/

section Contract

variable (z : G.Dart) (hez : G.edge z ≠ z)

/-- The map obtained from `G` by contracting the edge `{z, edge z}`: the double Walkup transform
removing `z` (in `edge` and `face`) and then `edge z` (in `node` and `face`). -/
noncomputable abbrev contrMap : Hypermap := (G.WalkupN z).WalkupE ⟨G.edge z, hez⟩

/-- The dart of `contrMap z hez` with value `x`. -/
def contrMk (x : G.Dart) (h₁ : x ≠ z) (h₂ : x ≠ G.edge z) : (contrMap z hez).Dart :=
  ⟨⟨x, h₁⟩, fun e => h₂ (congrArg Subtype.val e)⟩

/-- The node map of `contrMap z hez`, read in `G`: the node cycle through `z` and the one
through `edge z` are merged. -/
def contrNode (x : G.Dart) : G.Dart :=
  if G.node x = z then G.node (G.edge z) else if G.node x = G.edge z then G.node z else G.node x

/-- The extension to `G` of a colouring of `contrMap z hez`, with `c0` on `z` and `edge z`. -/
noncomputable def contrExt (k₁ : (contrMap z hez).Dart → Color) (x : G.Dart) : Color :=
  if hx : x ≠ z ∧ x ≠ G.edge z then k₁ (contrMk z hez x hx.1 hx.2) else c0

variable {z hez}

theorem contr_ne_z (u : (contrMap z hez).Dart) : u.1.1 ≠ z := u.1.2

theorem contr_ne_ez (u : (contrMap z hez).Dart) : u.1.1 ≠ G.edge z :=
  fun e => u.2 (Subtype.ext e)

theorem contr_val_injective : Function.Injective fun u : (contrMap z hez).Dart => u.1.1 :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

theorem contrExt_val (k₁ : (contrMap z hez).Dart → Color) (u : (contrMap z hez).Dart) :
    contrExt z hez k₁ u.1.1 = k₁ u := by
  rw [contrExt, dite_eq_left ⟨contr_ne_z u, contr_ne_ez u⟩]
  rfl

theorem WalkupN_edge_val' (u : (G.WalkupN z).Dart) :
    ((G.WalkupN z).edge u : G.Dart) = if G.edge u = z then G.edge z else G.edge u :=
  skipPerm_apply G.permN.facePerm z u

theorem contr_edge_val (hp : G.Plain) (u : (contrMap z hez).Dart) :
    ((contrMap z hez).edge u).1.1 = G.edge u.1.1 := by
  have hfix : (G.WalkupN z).glink ⟨G.edge z, hez⟩ ⟨G.edge z, hez⟩ :=
    Or.inl (Subtype.ext (by rw [WalkupN_edge_val']; simp [hp.edge_edge]))
  rw [glink_fp_skip_edge _ _ hfix u, skipPerm_apply]
  have h1 : ((G.WalkupN z).edgePerm u.1 : G.Dart) = G.edge u.1.1 := by
    rw [edgePerm_apply, WalkupN_edge_val']
    have : G.edge u.1.1 ≠ z := fun e => contr_ne_ez u (by
      have := congrArg G.edge e
      rwa [hp.edge_edge] at this)
    simp [this]
  have h2 : (G.WalkupN z).edgePerm u.1 ≠ ⟨G.edge z, hez⟩ := fun e =>
    contr_ne_z u (G.edge_injective (by rw [← h1, e]))
  rw [ite_eq_right h2, h1]

theorem contr_node_val (hp : G.Plain) (hn : ∀ x, G.node x ≠ x) (u : (contrMap z hez).Dart) :
    ((contrMap z hez).node u).1.1 = contrNode z u.1.1 := by
  have hN1 : ∀ v : (G.WalkupN z).Dart, ((G.WalkupN z).node v : G.Dart) =
      Equiv.swap z (G.edge z) (G.node (Equiv.swap z (G.face z) v)) := by
    intro v
    rw [WalkupN_node_val, edgePerm_symm_apply, hp.node_face]
  have hfz : G.node (G.face z) = G.edge z := hp.node_face z
  have hx1 := contr_ne_z u
  have hx2 := contr_ne_ez u
  have hfe : G.face z ≠ G.edge z := fun e => hn (G.edge z) (by
    have := hfz
    rwa [e] at this)
  rw [WalkupE_node_val]
  by_cases hxf : u.1.1 = G.face z
  · have hnz : G.node z ≠ G.edge z := fun e => hx1 (G.node_injective (by rw [hxf, hfz, e]))
    have hv : ((G.WalkupN z).node u.1 : G.Dart) = G.node z := by
      rw [hN1, hxf, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hn z) hnz]
    have hc : (G.WalkupN z).node u.1 ≠ ⟨G.edge z, hez⟩ := fun e => hnz (by rw [← hv, e])
    rw [ite_eq_right hc, hv, contrNode, hxf, hfz, ite_eq_right hez, ite_eq_left rfl]
  · have hs : Equiv.swap z (G.face z) u.1.1 = u.1.1 := Equiv.swap_apply_of_ne_of_ne hx1 hxf
    by_cases h1 : G.node u.1.1 = z
    · have hv : ((G.WalkupN z).node u.1 : G.Dart) = G.edge z := by
        rw [hN1, hs, h1, Equiv.swap_apply_left]
      have hc : (G.WalkupN z).node u.1 = ⟨G.edge z, hez⟩ := Subtype.ext hv
      have hnez : G.node (G.edge z) ≠ z := fun e => hx2 (G.node_injective (by rw [h1, e]))
      rw [ite_eq_left hc, hN1]
      change Equiv.swap z (G.edge z) (G.node (Equiv.swap z (G.face z) (G.edge z))) = _
      rw [Equiv.swap_apply_of_ne_of_ne hez (Ne.symm hfe),
        Equiv.swap_apply_of_ne_of_ne hnez (hn _), contrNode, ite_eq_left h1]
    · have h2 : G.node u.1.1 ≠ G.edge z := fun e =>
        hxf (G.node_injective (by rw [e, hfz]))
      have hv : ((G.WalkupN z).node u.1 : G.Dart) = G.node u.1.1 := by
        rw [hN1, hs, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hc : (G.WalkupN z).node u.1 ≠ ⟨G.edge z, hez⟩ := fun e => h2 (by rw [← hv, e])
      rw [ite_eq_right hc, hv, contrNode, ite_eq_right h1, ite_eq_right h2]

theorem contr_planar (hpl : G.Planar) : (contrMap z hez).Planar :=
  planar_WalkupE _ _ (planar_WalkupN _ _ hpl)

theorem card_contr : Fintype.card (contrMap z hez).Dart + 2 = Fintype.card G.Dart := by
  have h1 : Fintype.card G.Dart = Fintype.card (G.permN.WalkupE z).Dart + 1 :=
    card_S_Walkup G.permN z
  have h2 : Fintype.card (G.permN.WalkupE z).Dart = Fintype.card (contrMap z hez).Dart + 1 :=
    (G.WalkupN z).card_S_Walkup ⟨G.edge z, hez⟩
  omega

theorem contr_plain (hp : G.Plain) : (contrMap z hez).Plain := fun u =>
  ⟨contr_val_injective (by simp only; rw [contr_edge_val hp, contr_edge_val hp, hp.edge_edge]),
    fun e => (hp u.1.1).2 (by rw [← contr_edge_val hp, e])⟩

theorem contr_coloring (hp : G.Plain) (hn : ∀ x, G.node x ≠ x) {k : G.Dart → Color}
    (hk : Coloring k) : Coloring (k ∘ fun u : (contrMap z hez).Dart => u.1.1) := by
  refine ⟨fun u => ?_, fun u => ?_⟩
  · simp only [Function.comp_apply]
    rw [contr_edge_val hp]
    exact hk.1 _
  · simp only [Function.comp_apply]
    have hu := congrArg (fun v : (contrMap z hez).Dart => v.1.1)
      ((contrMap z hez).edge_node_face u)
    simp only at hu
    rw [contr_edge_val hp, contr_node_val hp hn] at hu
    set a := ((contrMap z hez).face u).1.1
    rw [← hu, ← hk.edge_node a]
    unfold contrNode
    split_ifs with c1 c2
    · rw [c1, hk.edge_node]
    · rw [c2, hp.edge_edge, hk.edge_node]
    · rfl

theorem contrMk_val (x : G.Dart) (h₁ : x ≠ z) (h₂ : x ≠ G.edge z) :
    (contrMk z hez x h₁ h₂).1.1 = x := rfl

/-- A colouring of `contrMap z hez` lifts to `G`, given colours `e₃` for `z` and `e₂` for
`edge z` compatible with the faces of `z` and `edge z` (Gonthier's `invh_col_s`). -/
theorem contr_lift (hp : G.Plain) (hn : ∀ x, G.node x ≠ x) {k₁ : (contrMap z hez).Dart → Color}
    (hk₁ : Coloring k₁) (e₂ e₃ : Color) (h23 : e₃ ≠ e₂)
    (hℓ : G.face (G.edge z) ≠ G.edge z → contrExt z hez k₁ (G.face (G.edge z)) = e₂)
    (hf : G.face z ≠ z → contrExt z hez k₁ (G.face z) = e₃) :
    ∃ k₀ : G.Dart → Color, Coloring k₀ ∧ (∀ u : (contrMap z hez).Dart, k₀ u.1.1 = k₁ u) ∧
      k₀ z = e₃ ∧ k₀ (G.edge z) = e₂ := by
  classical
  let k₀ : G.Dart → Color := fun x =>
    if x = z then e₃ else if x = G.edge z then e₂ else contrExt z hez k₁ x
  have kv : ∀ u : (contrMap z hez).Dart, k₀ u.1.1 = k₁ u := fun u => by
    simp only [k₀, contr_ne_z u, contr_ne_ez u, ↓reduceIte, contrExt_val]
  have kx : ∀ x (h₁ : x ≠ z) (h₂ : x ≠ G.edge z), k₀ x = k₁ (contrMk z hez x h₁ h₂) :=
    fun x h₁ h₂ => kv (contrMk z hez x h₁ h₂)
  have kz : k₀ z = e₃ := by simp [k₀]
  have kez : k₀ (G.edge z) = e₂ := by simp [k₀, hez]
  have hfz : G.node (G.face z) = G.edge z := hp.node_face z
  have hfe : G.face z ≠ G.edge z := fun e => hn (G.edge z) (by
    have := hfz
    rwa [e] at this)
  have hℓz : G.face (G.edge z) ≠ z := fun e => hn z (by
    have := G.node_face_edge z
    rwa [e] at this)
  refine ⟨k₀, ⟨fun x => ?_, fun x => ?_⟩, kv, kz, kez⟩
  · by_cases hx1 : x = z
    · subst hx1
      rw [kez, kz]
      exact h23.symm
    by_cases hx2 : x = G.edge z
    · subst hx2
      rw [hp.edge_edge, kez, kz]
      exact h23
    have h1 : G.edge x ≠ z := fun e => hx2 (by rw [← e, hp.edge_edge])
    have h2 : G.edge x ≠ G.edge z := fun e => hx1 (G.edge_injective e)
    rw [kx x hx1 hx2, kx _ h1 h2]
    have : contrMk z hez (G.edge x) h1 h2 = (contrMap z hez).edge (contrMk z hez x hx1 hx2) :=
      contr_val_injective (by simp only [contrMk_val]; rw [contr_edge_val hp, contrMk_val])
    rw [this]
    exact hk₁.1 _
  · by_cases hx1 : x = z
    · subst hx1
      by_cases hf' : G.face x = x
      · rw [hf']
      rw [kx _ hf' hfe, kz, ← hf hf', contrExt, dite_eq_left ⟨hf', hfe⟩]
    by_cases hx2 : x = G.edge z
    · subst hx2
      by_cases hf' : G.face (G.edge z) = G.edge z
      · rw [hf']
      rw [kx _ hℓz hf', kez, ← hℓ hf', contrExt, dite_eq_left ⟨hℓz, hf'⟩]
    set u := contrMk z hez x hx1 hx2
    have hu := congrArg (fun v : (contrMap z hez).Dart => v.1.1)
      ((contrMap z hez).edge_node_face u)
    simp only at hu
    rw [contr_edge_val hp, contr_node_val hp hn, contrMk_val] at hu
    have hy : k₁ ((contrMap z hez).face u) = k₁ u := hk₁.2 u
    rw [← kv ((contrMap z hez).face u)] at hy
    rw [kx x hx1 hx2, ← hy]
    set a := ((contrMap z hez).face u).1.1
    have ha1 : a ≠ z := contr_ne_z _
    have ha2 : a ≠ G.edge z := contr_ne_ez _
    unfold contrNode at hu
    split_ifs at hu with c1 c2
    · have haℓ : a = G.face (G.edge z) := G.node_injective (by rw [c1, G.node_face_edge])
      rw [← hu, G.face_edge_node, kez, kx _ ha1 ha2, ← hℓ (haℓ ▸ ha2), contrExt,
        dite_eq_left ⟨haℓ ▸ ha1, haℓ ▸ ha2⟩]
      congr 1
      exact contr_val_injective haℓ.symm
    · have haf : a = G.face z := G.node_injective (by rw [c2, hfz])
      rw [← hu, G.face_edge_node, kz, kx _ ha1 ha2, ← hf (haf ▸ ha1), contrExt,
        dite_eq_left ⟨haf ▸ ha1, haf ▸ ha2⟩]
      congr 1
      exact contr_val_injective haf.symm
    · rw [← hu, G.face_edge_node]

theorem isChain_contrNode {a : G.Dart} {L : List G.Dart}
    (h : List.IsChain (fun x y => G.node x = y) (a :: L ++ [z]))
    (hL : ∀ b ∈ L, b ≠ z ∧ b ≠ G.edge z) :
    List.IsChain (fun x y => contrNode z x = y) (a :: L ++ [G.node (G.edge z)]) := by
  induction L generalizing a with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.isChain_cons_cons] at h ⊢
    exact ⟨by rw [contrNode, ite_eq_left h.1], List.isChain_singleton _⟩
  | cons b L ih =>
    simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
    obtain ⟨hb1, hb2⟩ := hL b List.mem_cons_self
    refine ⟨?_, ih h.2 fun c hc => hL c (List.mem_cons_of_mem _ hc)⟩
    rw [contrNode, h.1, ite_eq_right hb1, ite_eq_right hb2]

theorem exists_map_contr (l : List G.Dart) (hl : ∀ x ∈ l, x ≠ z ∧ x ≠ G.edge z) :
    ∃ s : List (contrMap z hez).Dart, s.map (fun u => u.1.1) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨s, hs⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨h1, h2⟩ := hl x List.mem_cons_self
    exact ⟨contrMk z hez x h1 h2 :: s, by rw [List.map_cons, hs]; rfl⟩

/-- The perimeter of the contracted map (Gonthier's `s`, with `cubHs` and `geoH`). -/
theorem contr_geo (hpl : G.Planar) (hp : G.Plain) (hn : ∀ x, G.node x ≠ x) (img : List G.Dart)
    (h₁ : ∀ x ∈ img, x ≠ z ∧ x ≠ G.edge z) (h₂ : img.Nodup)
    (h₃ : CyclePath (fun a b => contrNode z a = b) img)
    (h₄ : ∀ x, x ≠ z → x ≠ G.edge z → x ∉ img →
      G.node (G.node (G.node x)) = x ∧ G.node x ≠ x ∧ G.node x ≠ z ∧ G.node x ≠ G.edge z ∧
        G.node (G.node x) ≠ z ∧ G.node (G.node x) ≠ G.edge z) :
    ∃ s : List (contrMap z hez).Dart, s.map (fun u => u.1.1) = img ∧
      (contrMap z hez).UcyclePlanarPlainQuasicubic s := by
  obtain ⟨s, hs⟩ := exists_map_contr (hez := hez) img h₁
  have hNv := contr_node_val (hez := hez) hp hn
  refine ⟨s, hs, ⟨⟨⟨contr_plain hp, ?_⟩, ?_, ?_⟩, contr_planar hpl⟩⟩
  · intro u hu
    have hx : u.1.1 ∉ img := by
      rw [← hs]
      exact fun hm => hu ((List.mem_map_of_injective contr_val_injective).1 hm)
    obtain ⟨n3, n1, a1, a2, b1, b2⟩ := h₄ u.1.1 (contr_ne_z u) (contr_ne_ez u) hx
    have e1 : ((contrMap z hez).node u).1.1 = G.node u.1.1 := by
      rw [hNv, contrNode, ite_eq_right a1, ite_eq_right a2]
    have e2 : ((contrMap z hez).node ((contrMap z hez).node u)).1.1 = G.node (G.node u.1.1) := by
      rw [hNv, e1, contrNode, ite_eq_right b1, ite_eq_right b2]
    have e3 : ((contrMap z hez).node ((contrMap z hez).node ((contrMap z hez).node u))).1.1 =
        u.1.1 := by
      rw [hNv, e2, contrNode, n3, ite_eq_right (contr_ne_z u), ite_eq_right (contr_ne_ez u)]
    exact ⟨contr_val_injective e3, fun e => n1 (by rw [← e1, e])⟩
  · rw [← hs, cyclePath_map] at h₃
    refine (cyclePath_congr (fun a b => ?_) s).2 h₃
    constructor
    · rintro rfl
      exact (hNv a).symm
    · intro e
      exact contr_val_injective ((hNv a).trans e)
  · rw [← hs] at h₂
    exact h₂.of_map _

theorem isChain_getLastD {α : Type*} {R : α → α → Prop} {a z : α} {L : List α}
    (h : List.IsChain R (a :: L ++ [z])) : R (L.getLastD a) z := by
  induction L generalizing a with
  | nil => simpa using h
  | cons b L ih =>
    simp only [List.cons_append, List.isChain_cons_cons] at h
    rw [List.getLastD_cons]
    exact ih h.2

theorem urtrace_eq_pairmap (l : Colseq) (a : Color) :
    urtrace l = pairmap (· + ·) (l.getLastD a) l := by
  rcases l with _ | ⟨b, l⟩
  · rfl
  · simp only [urtrace, List.getLastD_cons]

theorem urtrace_cons_cons (a b : Color) (l : Colseq) :
    urtrace (a :: b :: l) = (l.getLastD b + a) :: (a + b) :: pairmap (· + ·) b l := by
  simp only [urtrace, List.getLastD_cons, pairmap]

private theorem color_add_add (a b c : Color) : a + b + (b + c) = a + c := by
  revert a b c; decide

/-- The induction step of `kempe_map`: a node cycle `z :: p` whose first dart `z` either is a
fixed point of `face` or has its face successor off the cycle has the Kempe witness property,
provided all smaller maps do. -/
theorem kempeWitU_step
    (IH : ∀ H : Hypermap, Fintype.card H.Dart < Fintype.card G.Dart →
      ∀ s : List H.Dart, H.UcyclePlanarPlainQuasicubic s → KempeWit s)
    {z : G.Dart} {p : List G.Dart} (geo : G.UcyclePlanarPlainQuasicubic (z :: p))
    (hz : G.face z = z ∨ G.face z ∉ z :: p) : KempeWitU (z :: p) := by
  intro k hk
  have hp : G.Plain := geo.plain
  have hn : ∀ x, G.node x ≠ x := fun x hx => hk.1 (G.node x) (by rw [hk.edge_node, hx])
  have hez : G.edge z ≠ z := (hp z).2
  have hcyc := geo.ucycle.1
  have hnd := geo.ucycle.2
  have defN : ∀ y, G.cnode z y ↔ y ∈ z :: p := fun y =>
    sameCycle_iff_mem_of_cyclePath (σ := G.nodePerm) hcyc List.mem_cons_self y
  have memN : ∀ x, G.node x = z → x ∈ z :: p := fun x hx =>
    (defN x).1 (cnode_symm (hx ▸ G.cnode_node x))
  have memNN : ∀ x, G.node (G.node x) = z → x ∈ z :: p := fun x hx =>
    (defN x).1 (cnode_symm (hx ▸ cnode_trans (G.cnode_node x) (G.cnode_node (G.node x))))
  have memC : ∀ x y, G.cnode x y → (x ∈ z :: p ↔ y ∈ z :: p) := fun x y hxy => by
    rw [← defN, ← defN]
    exact ⟨fun h => cnode_trans h hxy, fun h => cnode_trans h (cnode_symm hxy)⟩
  rcases p with _ | ⟨nz, p1⟩
  · exact absurd (by simpa [CyclePath] using hcyc) (hn z)
  have hc' : List.IsChain (fun x y => G.node x = y) (z :: nz :: (p1 ++ [z])) := hcyc
  rw [List.isChain_cons_cons] at hc'
  obtain ⟨hDnz, hc1⟩ := hc'
  replace hc1 : List.IsChain (fun x y => G.node x = y) (nz :: p1 ++ [z]) := hc1
  have hℓ : G.node (p1.getLastD nz) = z := isChain_getLastD hc1
  have hℓf : p1.getLastD nz = G.face (G.edge z) :=
    G.node_injective (by rw [hℓ, G.node_face_edge])
  have hℓmem : p1.getLastD nz ∈ nz :: p1 := List.getLastD_mem_cons
  have hfz : G.node (G.face z) = G.edge z := hp.node_face z
  have hnd1 : z ∉ nz :: p1 ∧ (nz :: p1).Nodup := List.nodup_cons.1 hnd
  have hnd2 : nz ∉ p1 ∧ p1.Nodup := List.nodup_cons.1 hnd1.2
  have hcard : Fintype.card (contrMap z hez).Dart < Fintype.card G.Dart := by
    have := card_contr (z := z) (hez := hez)
    omega
  have kh := contr_coloring (hez := hez) hp hn hk
  have hmapk : ∀ (s : List (contrMap z hez).Dart) (img : List G.Dart)
      (k₀ : G.Dart → Color), s.map (fun u => u.1.1) = img →
      s.map (k₀ ∘ fun u => u.1.1) = img.map k₀ := fun s img k₀ hs => by
    rw [← hs, List.map_map]
  have hk₁ : ∀ (s : List (contrMap z hez).Dart) (img : List G.Dart)
      (k₁ : (contrMap z hez).Dart → Color), s.map (fun u => u.1.1) = img →
      s.map k₁ = img.map (contrExt z hez k₁) := fun s img k₁ hs => by
    rw [← hs, List.map_map]
    exact List.map_congr_left fun u _ => (contrExt_val k₁ u).symm
  rcases hz with hfzz | hfq
  · -- the edge `{z, edge z}` loops back to the border around the single face of `z`
    have hen : G.edge z = nz := by rw [← hfz, hfzz, hDnz]
    have h₁ : ∀ x ∈ p1, x ≠ z ∧ x ≠ G.edge z := fun x hx =>
      ⟨fun e => hnd1.1 (e ▸ List.mem_cons_of_mem _ hx), fun e => hnd2.1 (hen ▸ e ▸ hx)⟩
    have h₃ : CyclePath (fun a b => contrNode z a = b) p1 := by
      rcases p1 with _ | ⟨a, L⟩
      · trivial
      · have hc2 : List.IsChain (fun x y => G.node x = y) (nz :: a :: (L ++ [z])) := hc1
        rw [List.isChain_cons_cons] at hc2
        have := isChain_contrNode (a := a) (L := L) hc2.2
          fun b hb => h₁ b (List.mem_cons_of_mem _ hb)
        rwa [hen, hc2.1] at this
    have h₄ : ∀ x, x ≠ z → x ≠ G.edge z → x ∉ p1 →
        G.node (G.node (G.node x)) = x ∧ G.node x ≠ x ∧ G.node x ≠ z ∧ G.node x ≠ G.edge z ∧
          G.node (G.node x) ≠ z ∧ G.node (G.node x) ≠ G.edge z := by
      intro x hx1 hx2 hx3
      have hxq : x ∉ z :: nz :: p1 := by
        simp only [List.mem_cons, not_or]
        exact ⟨hx1, hen ▸ hx2, hx3⟩
      obtain ⟨n3, n1⟩ := geo.quasicubic x hxq
      have a1 : G.node x ≠ z := fun e => hxq (memN x e)
      refine ⟨n3, n1, a1, fun e => hx1 (G.node_injective (by rw [e, hen, hDnz])),
        fun e => hxq (memNN x e), fun e => a1 (G.node_injective (by rw [e, hen, hDnz]))⟩
    obtain ⟨s, hs, geoH⟩ := contr_geo (hez := hez) geo.planar hp hn p1 h₁ hnd2.2 h₃ h₄
    obtain ⟨w, hw, hall⟩ := (kempeWitU_iff s).2 (IH _ hcard s geoH) _ kh
    rw [hmapk s p1 k hs] at hw
    have trace_r : ∀ k₀ : G.Dart → Color, Coloring k₀ →
        k₀ z + k₀ nz ≠ c0 ∧ urtrace ((z :: nz :: p1).map k₀) =
          (k₀ z + k₀ nz) :: (k₀ z + k₀ nz) :: urtrace (p1.map k₀) := by
      intro k₀ hk₀
      have hℓk : k₀ (p1.getLastD nz) = k₀ nz := by rw [hℓf, hk₀.2, hen]
      refine ⟨fun e => hk₀.1 z ?_, ?_⟩
      · rw [hen]
        exact ((add_eq_zero_iff_eq _ _).1 e).symm
      · rw [List.map_cons, List.map_cons, urtrace_cons_cons, urtrace_eq_pairmap _ (k₀ nz),
          List.getLastD_map, hℓk, add_comm (k₀ nz)]
    obtain ⟨he₁, htr⟩ := trace_r k hk
    refine ⟨kempeGramA (k z + k nz) w, by rw [htr, match_kempeGramA he₁]; exact hw, ?_⟩
    intro et het
    obtain ⟨e₂, et₂, he₂, rfl, het₂⟩ := matchg_kempeGramA het
    obtain ⟨k₁, hk₁c, rfl⟩ := hall et₂ het₂
    set e₂' := contrExt z hez k₁ (G.face (G.edge z))
    obtain ⟨k₀, hk₀, kv, kz, kez⟩ := contr_lift hp hn hk₁c e₂' (e₂ + e₂')
      (fun e => he₂ (by simpa using e)) (fun _ => rfl) (fun h => absurd hfzz h)
    refine ⟨k₀, hk₀, ?_⟩
    obtain ⟨-, htr₀⟩ := trace_r k₀ hk₀
    have hsum : k₀ z + k₀ nz = e₂ := by rw [kz, ← hen, kez, add_add_cancel_right]
    rw [htr₀, hsum, hk₁ s p1 k₁ hs]
    congr 3
    exact List.map_congr_left fun x hx => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 (hs ▸ hx)
      rw [kv, contrExt_val]
  · -- the edge `{z, edge z}` leads to an inner node
    have hfz1 : G.face z ≠ z := fun e => hfq (by rw [e]; exact List.mem_cons_self)
    obtain ⟨hq3, -⟩ := geo.quasicubic _ hfq
    rw [hfz] at hq3
    have hfe : G.face z ≠ G.edge z := fun e => hn (G.edge z) (by
      have := hfz
      rwa [e] at this)
    have hezq : G.edge z ∉ z :: nz :: p1 := fun h =>
      hfq ((memC _ _ (hfz ▸ G.cnode_node (G.face z))).2 h)
    have hnezq : G.node (G.edge z) ∉ z :: nz :: p1 := fun h =>
      hezq ((memC _ _ (G.cnode_node (G.edge z))).2 h)
    have hnez1 : G.node (G.edge z) ≠ z := fun e => hnezq (by rw [e]; exact List.mem_cons_self)
    have hnezf : G.node (G.edge z) ≠ G.face z := fun e => hn (G.face z) (by
      have := hq3
      rwa [e] at this)
    have hnz2 : nz ≠ G.edge z := fun e =>
      hezq (by rw [← e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have hp1 : ∀ x ∈ p1, x ≠ z ∧ x ≠ G.edge z := fun x hx =>
      ⟨fun e => hnd1.1 (by rw [← e]; exact List.mem_cons_of_mem _ hx),
        fun e => hezq (by rw [← e]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))⟩
    set img := G.node (G.edge z) :: G.face z :: nz :: p1 with himg
    have h₁ : ∀ x ∈ img, x ≠ z ∧ x ≠ G.edge z := by
      intro x hx
      simp only [img, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact ⟨hnez1, hn _⟩
      · exact ⟨hfz1, hfe⟩
      · exact ⟨fun e => hn z (by rw [hDnz, e]), hnz2⟩
      · exact hp1 x hx
    have h₂ : img.Nodup := by
      refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨fun h => hfq ?_, hnd1.2⟩⟩
      · simp only [List.mem_cons, not_or]
        refine ⟨hnezf, fun e => hnezq ?_, fun h => hnezq ?_⟩
        · rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      · exact List.mem_cons_of_mem _ h
    have h₃ : CyclePath (fun a b => contrNode z a = b) img := by
      change List.IsChain _ (G.node (G.edge z) :: G.face z :: nz :: (p1 ++
        [G.node (G.edge z)]))
      rw [List.isChain_cons_cons, List.isChain_cons_cons]
      refine ⟨?_, ?_, isChain_contrNode hc1 hp1⟩
      · rw [contrNode, hq3, ite_eq_right hfz1, ite_eq_right hfe]
      · rw [contrNode, hfz, ite_eq_right hez, ite_eq_left rfl, hDnz]
    have h₄ : ∀ x, x ≠ z → x ≠ G.edge z → x ∉ img →
        G.node (G.node (G.node x)) = x ∧ G.node x ≠ x ∧ G.node x ≠ z ∧ G.node x ≠ G.edge z ∧
          G.node (G.node x) ≠ z ∧ G.node (G.node x) ≠ G.edge z := by
      intro x hx1 hx2 hx3
      simp only [img, List.mem_cons, not_or] at hx3
      have hxq : x ∉ z :: nz :: p1 := by
        simp only [List.mem_cons, not_or]
        exact ⟨hx1, hx3.2.2.1, hx3.2.2.2⟩
      obtain ⟨n3, n1⟩ := geo.quasicubic x hxq
      refine ⟨n3, n1, fun e => hxq (memN x e), fun e => hx3.2.1 (G.node_injective (by
        rw [e, hfz])), fun e => hxq (memNN x e), fun e => hx3.1 (G.node_injective
          ((G.node_injective (e.trans hfz.symm)).trans hq3.symm))⟩
    obtain ⟨s, hs, geoH⟩ := contr_geo (hez := hez) geo.planar hp hn img h₁ h₂ h₃ h₄
    obtain ⟨w, hw, hall⟩ := (kempeWitU_iff s).2 (IH _ hcard s geoH) _ kh
    rw [hmapk s img k hs] at hw
    have trB : ∀ k₀ : G.Dart → Color, Coloring k₀ →
        urtrace (img.map k₀) = (k₀ (G.edge z) + k₀ (G.node (G.edge z))) ::
          (k₀ (G.node (G.edge z)) + k₀ z) :: (k₀ z + k₀ nz) :: pairmap (· + ·) (k₀ nz)
            (p1.map k₀) ∧
        urtrace ((z :: nz :: p1).map k₀) = (k₀ (G.edge z) + k₀ z) :: (k₀ z + k₀ nz) ::
          pairmap (· + ·) (k₀ nz) (p1.map k₀) := by
      intro k₀ hk₀
      have hℓk : k₀ (p1.getLastD nz) = k₀ (G.edge z) := by rw [hℓf, hk₀.2]
      constructor
      · simp only [img, List.map_cons]
        rw [urtrace_cons_cons, List.getLastD_cons, List.getLastD_map, hℓk, hk₀.2]
        rfl
      · simp only [List.map_cons]
        rw [urtrace_cons_cons, List.getLastD_map, hℓk]
    obtain ⟨htrI, htrQ⟩ := trB k hk
    rw [htrI] at hw
    have he₁ : k (G.edge z) + k z ≠ c0 := fun e => hk.1 z ((add_eq_zero_iff_eq _ _).1 e)
    have hw' := hw
    rw [show k (G.node (G.edge z)) + k z =
      (k (G.edge z) + k (G.node (G.edge z))) + (k (G.edge z) + k z) by
        rw [add_add_add_cancel_left]] at hw'
    have hl := length_eq_of_matchg hw'
    rcases w with _ | ⟨s₁, _ | ⟨s₂, w₁⟩⟩
    · simp at hl
    · simp at hl
    refine ⟨kempeGramB s₁ s₂ w₁, by rw [htrQ]; exact match_kempeGramB he₁ hw', ?_⟩
    intro et het
    have hl' := length_eq_of_matchg het
    rcases et with _ | ⟨e, et'⟩
    · unfold kempeGramB at hl'
      split_ifs at hl'
    have he : e ≠ c0 := fun h => matchg_memc0 het (h ▸ List.mem_cons_self)
    obtain ⟨e₀, he₀⟩ := matchg_kempeGramB he₁ hw' het
    obtain ⟨k₁, hk₁c, hk₁e⟩ := hall _ he₀
    set K := contrExt z hez k₁
    have hKI : urtrace (img.map K) = (K (G.face (G.edge z)) + K (G.node (G.edge z))) ::
        (K (G.node (G.edge z)) + K (G.face z)) :: pairmap (· + ·) (K (G.face z))
          ((nz :: p1).map K) := by
      simp only [img, List.map_cons]
      rw [urtrace_cons_cons, List.getLastD_cons, List.getLastD_map, hℓf]
    have hk₁e0 := hk₁e
    rw [hk₁ s img k₁ hs, hKI] at hk₁e
    simp only [List.cons.injEq] at hk₁e
    obtain ⟨hK1, hK2, -⟩ := hk₁e
    have h23 : K (G.face z) ≠ K (G.face (G.edge z)) := by
      intro h
      apply he
      rw [← add_add_cancel_left e₀ e, hK2, hK1, color_add_add, h, add_self]
      rfl
    obtain ⟨k₀, hk₀, kv, kz, kez⟩ := contr_lift hp hn hk₁c (K (G.face (G.edge z)))
      (K (G.face z)) h23 (fun _ => rfl) (fun _ => rfl)
    refine ⟨k₀, hk₀, ?_⟩
    obtain ⟨htrI₀, htrQ₀⟩ := trB k₀ hk₀
    have hmap₀ : s.map k₁ = img.map k₀ := by
      rw [← hs, List.map_map]
      exact List.map_congr_left fun u _ => (kv u).symm
    rw [hmap₀, htrI₀] at hk₁e0
    simp only [List.cons.injEq] at hk₁e0
    obtain ⟨h1, h2, h3⟩ := hk₁e0
    rw [htrQ₀, h3, ← add_add_cancel_left e₀ e, h2, h1, color_add_add]

end Contract

theorem kempeWit_of_card (n : ℕ) : ∀ (G : Hypermap), Fintype.card G.Dart = n →
    ∀ r : List G.Dart, G.UcyclePlanarPlainQuasicubic r → KempeWit r := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hG r geo
  rcases r with _ | ⟨x, p⟩
  · exact kempeWit_nil
  have hplN : G.permN.Planar := (planar_permN G).2 geo.planar
  obtain ⟨y, hxy, hy⟩ := euler_tree G.permN hplN x
  have hxy' : G.cnode x y := by
    change G.permN.edgePerm.SameCycle x y at hxy
    rwa [permN_edgePerm] at hxy
  have defN : ∀ t, G.cnode x t ↔ t ∈ x :: p := fun t =>
    sameCycle_iff_mem_of_cyclePath (σ := G.nodePerm) geo.ucycle.1 List.mem_cons_self t
  have hyr : y ∈ x :: p := (defN y).1 hxy'
  have hzprop : G.face y = y ∨ G.face y ∉ x :: p := by
    rcases hy with hy | hy
    · rcases hy with hy | hy
      · exact Or.inl hy.symm
      · exact absurd hy (geo.plain y).2
    · right
      intro hf
      apply hy
      change G.permN.edgePerm.SameCycle y (G.face y)
      rw [permN_edgePerm]
      exact (cnode_symm hxy').trans ((defN _).2 hf)
  obtain ⟨i, q, hi⟩ := exists_rotate_eq_cons hyr
  have geo' := geo.rotate i
  rw [hi] at geo'
  have hz' : G.face y = y ∨ G.face y ∉ y :: q := by
    rw [← hi, List.mem_rotate]
    exact hzprop
  have := (kempeWitU_iff _).1 (kempeWitU_step
    (fun H hH s hs => ih _ (hG ▸ hH) H rfl s hs) geo' hz')
  rw [← hi] at this
  exact kempeWit_of_rotate this

/-- **The Kempe closure of ring traces** (Gonthier's `Kempe_map`): the set of traces of the
colourings of a planar plain quasicubic map along a node cycle `r` of its border is
Kempe-closed. -/
theorem kempe_map {G : Hypermap} {r : List G.Dart} (h : G.UcyclePlanarPlainQuasicubic r) :
    KempeClosed (RingTrace r) := by
  rintro et ⟨k, hk, rfl⟩
  refine ⟨fun g => ⟨fun x => g (k x), hk.comp g.permc_injective, ?_⟩, ?_⟩
  · rw [← trace_permt]
    simp [permt, List.map_map]
    rfl
  · exact kempeWit_of_card _ G rfl r h k hk

end Hypermap

end MetaMathlibExt.FourColor
