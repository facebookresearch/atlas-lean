/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import MathlibExt.Combinatorics.Enumerative.NColorCompositionBinomialSum

/-!
# Compositions with colors 2 and 3 and parts not divisible by 3

In Hopkins and Wang's Theorem 4, a colored part `(k, c)` becomes a token `c` followed
by `k - c` copies of `1`. Decrease the first token by one, then group each `1` or `2`
with the subsequent run of `3`s. In reverse, the residue and quotient modulo `3`
recover those runs, and increasing the first token restores the colored-part encoding.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

private abbrev Token (x : ℕ) : Prop := 1 ≤ x ∧ x ≤ 3

private abbrev RunHead (d : ℕ) (p : ℕ × ℕ) : Prop := Token p.1 ∧ p.1 ≠ d

private def runWeight (d : ℕ) (p : ℕ × ℕ) : ℕ := p.1 + d * p.2

private def encodeRuns (d : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: ps => p.1 :: (List.replicate p.2 d ++ encodeRuns d ps)

-- The first component is the number of leading delimiters. Keeping it separate
-- lets the parser recurse on the tail even when the current token is a delimiter.
private def splitRuns (d : ℕ) : List ℕ → ℕ × List (ℕ × ℕ)
  | [] => (0, [])
  | x :: xs =>
    let r := splitRuns d xs
    if x = d then (r.1 + 1, r.2) else (0, (x, r.1) :: r.2)

private theorem splitRuns_replicate_append (d k : ℕ) (w : List ℕ) :
    splitRuns d (List.replicate k d ++ w) = ((splitRuns d w).1 + k, (splitRuns d w).2) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, splitRuns, ih, Nat.add_assoc]

private theorem splitRuns_encodeRuns (d : ℕ) (rs : List (ℕ × ℕ))
    (h : ∀ p ∈ rs, RunHead d p) : splitRuns d (encodeRuns d rs) = (0, rs) := by
  induction rs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp h
    simp [encodeRuns, splitRuns, hp.2, splitRuns_replicate_append, ih hps]

private theorem replicate_append_encodeRuns_splitRuns (d : ℕ) (w : List ℕ) :
    List.replicate (splitRuns d w).1 d ++ encodeRuns d (splitRuns d w).2 = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = d
    · subst x
      simp [splitRuns, List.replicate_succ, ih]
    · simp [splitRuns, hx, encodeRuns, ih]

private theorem encodeRuns_splitRuns (d : ℕ) (w : List ℕ) (h : w.head?.getD 0 ≠ d) :
    encodeRuns d (splitRuns d w).2 = w := by
  have hk : (splitRuns d w).1 = 0 := by
    cases w with
    | nil => rfl
    | cons x xs =>
      change x ≠ d at h
      simp [splitRuns, h]
  simpa [hk] using replicate_append_encodeRuns_splitRuns d w

private theorem splitRuns_valid (d : ℕ) (w : List ℕ) (h : ∀ x ∈ w, Token x) :
    ∀ p ∈ (splitRuns d w).2, RunHead d p := by
  induction w with
  | nil => simp [splitRuns]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.forall_mem_cons.mp h
    by_cases he : x = d
    · simpa [splitRuns, he] using ih hxs
    · simp only [splitRuns, he, ite_false, List.forall_mem_cons]
      exact ⟨⟨hx, he⟩, ih hxs⟩

private theorem encodeRuns_valid {d : ℕ} (hd : Token d) (rs : List (ℕ × ℕ))
    (h : ∀ p ∈ rs, RunHead d p) : ∀ x ∈ encodeRuns d rs, Token x := by
  induction rs with
  | nil => simp [encodeRuns]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp h
    simp only [encodeRuns, List.forall_mem_cons]
    refine ⟨hp.1, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]
      exact hd
    · exact ih hps x hx

private theorem sum_encodeRuns (d : ℕ) (rs : List (ℕ × ℕ)) :
    (encodeRuns d rs).sum = (rs.map (runWeight d)).sum := by
  induction rs with
  | nil => rfl
  | cons p ps ih => simp [encodeRuns, runWeight, ih, Nat.mul_comm, Nat.add_assoc]

private abbrev Parts {α : Type} (valid : α → Prop) (weight : α → ℕ) (n : ℕ) : Type :=
  {l : List α // (∀ p ∈ l, valid p) ∧ (l.map weight).sum = n}

private abbrev Word (d n : ℕ) : Type :=
  {w : List ℕ // (∀ x ∈ w, Token x) ∧ w.head?.getD 0 ≠ d ∧ w.sum = n}

private def runsWordEquiv {d : ℕ} (hd : Token d) (n : ℕ) :
    Parts (RunHead d) (runWeight d) n ≃ Word d n where
  toFun r := ⟨encodeRuns d r.val, encodeRuns_valid hd _ r.property.1, by
    obtain ⟨rs, h, _⟩ := r
    cases rs with
    | nil => change 0 ≠ d; omega
    | cons p ps => exact (List.forall_mem_cons.mp h).1.2,
    (sum_encodeRuns d r.val).trans r.property.2⟩
  invFun w := ⟨(splitRuns d w.val).2, splitRuns_valid d _ w.property.1, by
    rw [← sum_encodeRuns, encodeRuns_splitRuns d w.val w.property.2.1]
    exact w.property.2.2⟩
  left_inv r := Subtype.ext (congrArg Prod.snd (splitRuns_encodeRuns d _ r.property.1))
  right_inv w := Subtype.ext (encodeRuns_splitRuns d _ w.property.2.1)

/-- Mapping `e` and then `d` over `l` equals mapping `h`, provided `d (e a) = h a` for every
`a ∈ l`. -/
private theorem map_map_of_forall {α β γ : Type} {l : List α} {e : α → β} {d : β → γ}
    {h : α → γ} (H : ∀ a ∈ l, d (e a) = h a) : (l.map e).map d = l.map h := by
  rw [List.map_map]
  exact List.map_congr_left H

private def mapParts {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → ℕ} {g : β → ℕ}
    {n : ℕ} (encode : α → β) (hvalid : ∀ p, P p → Q (encode p))
    (hweight : ∀ p, P p → g (encode p) = f p) (l : Parts P f n) : Parts Q g n :=
  ⟨l.val.map encode, by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact hvalid a (l.property.1 a ha), by
    rw [map_map_of_forall (h := f) fun a ha => hweight a (l.property.1 a ha)]
    exact l.property.2⟩

-- A weight-preserving bijection of parts lifts to lists of any fixed total weight.
private def partsCongr {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → ℕ} {g : β → ℕ}
    (encode : α → β) (decode : β → α)
    (hencode : ∀ a, P a → Q (encode a)) (hdecode : ∀ b, Q b → P (decode b))
    (hleft : ∀ a, P a → decode (encode a) = a)
    (hright : ∀ b, Q b → encode (decode b) = b)
    (hweight : ∀ a, P a → g (encode a) = f a) (n : ℕ) : Parts P f n ≃ Parts Q g n where
  toFun := mapParts encode hencode hweight
  invFun := mapParts decode hdecode (fun b hb => by
    rw [← hweight (decode b) (hdecode b hb), hright b hb])
  left_inv l := Subtype.ext <|
    (map_map_of_forall (h := id) fun a ha => hleft a (l.property.1 a ha)).trans (List.map_id _)
  right_inv l := Subtype.ext <|
    (map_map_of_forall (h := id) fun b hb => hright b (l.property.1 b hb)).trans (List.map_id _)

private abbrev ValidColor (p : ℕ × ℕ) : Prop := 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ (p.2 = 2 ∨ p.2 = 3)

private def coloredRunsEquiv (n : ℕ) : ColorCompAllowed 2 n ≃ Parts (RunHead 1) (runWeight 1) n :=
  partsCongr (P := ValidColor) (f := Prod.fst) (fun p => (p.2, p.1 - p.2))
    (fun p => (runWeight 1 p, p.1))
    (fun p hp => by simp only [RunHead, Token]; omega)
    (fun p hp => by simp only [ValidColor, runWeight]; omega)
    (fun p hp => Prod.ext (by simp only [runWeight]; omega) rfl)
    (fun p _ => Prod.ext rfl (by simp [runWeight]))
    (fun p hp => by simp only [runWeight]; omega) n

private abbrev ValidResidue (k : ℕ) : Prop := k % 3 = 1 ∨ k % 3 = 2

private def modThreeRunsEquiv (n : ℕ) :
    Parts ValidResidue id n ≃ Parts (RunHead 3) (runWeight 3) n :=
  partsCongr (fun k => (k % 3, k / 3)) (runWeight 3)
    (fun k hk => by simp only [RunHead, Token]; omega)
    (fun p hp => by simp only [ValidResidue, runWeight]; omega)
    (fun k _ => Nat.mod_add_div k 3)
    (fun p hp => Prod.ext (by simp only [runWeight]; omega) (by simp only [runWeight]; omega))
    (fun k _ => Nat.mod_add_div k 3) n

private def modThreeCompositionEquiv (n : ℕ) :
    Parts ValidResidue id n ≃ {c : Composition n // ∀ k ∈ c.blocks, ValidResidue k} where
  toFun l := ⟨⟨l.val, fun {k} hk => by have := l.property.1 k hk; omega,
    by simpa using l.property.2⟩, l.property.1⟩
  invFun c := ⟨c.val.blocks, c.property, by simp⟩
  left_inv l := Subtype.ext rfl
  right_inv c := Subtype.ext (Composition.ext rfl)

private def shiftWordEquiv (n : ℕ) (hn : 1 ≤ n) : Word 1 (n + 1) ≃ Word 3 n where
  toFun w := ⟨w.val.modifyHead Nat.pred, by
    obtain ⟨w, hw, hhead, hsum⟩ := w
    cases w with
    | nil => simp at hsum
    | cons x xs =>
      obtain ⟨⟨hxlo, hxhi⟩, hxs⟩ := List.forall_mem_cons.mp hw
      change x ≠ 1 at hhead
      change x + xs.sum = n + 1 at hsum
      simp only [List.modifyHead_cons, List.forall_mem_cons, List.head?_cons, Option.getD_some,
        List.sum_cons]
      have hp : x.pred = x - 1 := rfl
      rw [hp]
      exact ⟨⟨⟨by omega, by omega⟩, hxs⟩, by omega, by omega⟩⟩
  invFun w := ⟨w.val.modifyHead Nat.succ, by
    obtain ⟨w, hw, hhead, hsum⟩ := w
    cases w with
    | nil => change 0 = n at hsum; omega
    | cons x xs =>
      obtain ⟨⟨hxlo, hxhi⟩, hxs⟩ := List.forall_mem_cons.mp hw
      change x ≠ 3 at hhead
      change x + xs.sum = n at hsum
      simp only [List.modifyHead_cons, List.forall_mem_cons, List.head?_cons, Option.getD_some,
        List.sum_cons]
      exact ⟨⟨⟨by omega, by omega⟩, hxs⟩, by omega, by omega⟩⟩
  left_inv w := by
    apply Subtype.ext
    obtain ⟨w, hw, _, _⟩ := w
    cases w with
    | nil => rfl
    | cons x xs =>
      have hx := hw x (by simp)
      change x.pred.succ :: xs = x :: xs
      rw [Nat.succ_pred_eq_of_pos hx.1]
  right_inv w := by
    apply Subtype.ext
    obtain ⟨w, _⟩ := w
    cases w <;> rfl


private def modThreeEquiv (n : ℕ) (hn : 1 ≤ n) :
    ColorCompAllowed 2 (n + 1) ≃ {c : Composition n // ∀ k ∈ c.blocks, ValidResidue k} :=
  (coloredRunsEquiv (n + 1)).trans <|
    (runsWordEquiv (d := 1) (by decide) (n + 1)).trans <|
      (shiftWordEquiv n hn).trans <|
        ((runsWordEquiv (d := 3) (by decide) n).symm.trans (modThreeRunsEquiv n).symm).trans
          (modThreeCompositionEquiv n)

/-- **n-color compositions with colors 2, 3 and compositions with parts not divisible by 3.** For
every natural number $n \ge 1$, there is a bijection between $\mathrm{CCo}_{2,3}(n+1)$, the
$n$-color compositions of $n+1$ using only the colors $2$ and $3$, and the compositions of $n$ all
of whose parts are congruent to $1$ or $2$ modulo $3$.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Theorem 4. -/
theorem nonempty_equiv_colorCompAllowed_two_composition_mod_three
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (ColorCompAllowed 2 (n + 1) ≃
      { c : Composition n // ∀ k ∈ c.blocks, k % 3 = 1 ∨ k % 3 = 2 }) :=
  ⟨modThreeEquiv n hn⟩

end MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted
