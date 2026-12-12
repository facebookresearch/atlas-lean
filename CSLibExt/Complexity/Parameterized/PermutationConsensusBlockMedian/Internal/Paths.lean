/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus

/-!
# Short traces of block interchanges

Relate the finite distance predicate to legal cut sequences. Moving one desired letter at a
time gives a diameter bound; capping each path preserves its budget.
-/

@[expose] public section

section

open Cslib.Complexity.PermutationConsensus

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

/- Natural cut indices, in the same order as the four loops in `neighbors`. -/
abbrev Cuts := ℕ × ℕ × ℕ × ℕ

def legal (n : ℕ) (c : Cuts) : Bool :=
  decide (c.1 < c.2.1 ∧ c.2.1 ≤ c.2.2.1 ∧ c.2.2.1 < c.2.2.2 ∧ c.2.2.2 ≤ n)

def move (x : List ℕ) (c : Cuts) : List ℕ :=
  let (i, j, k, l) := c
  x.take i ++ (x.drop k).take (l - k) ++ (x.drop j).take (k - j) ++
    (x.drop i).take (j - i) ++ x.drop l

-- A certificate consumes exactly the moves it records; malformed moves reject.
def readPath : List ℕ → List Cuts → Option (List ℕ)
  | x, [] => some x
  | x, c :: cs => if legal x.length c then readPath (move x c) cs else none

lemma neighbor_iff_cut {x y : List ℕ} :
    y ∈ neighbors .blockInterchange x ↔ ∃ c, legal x.length c = true ∧ move x c = y := by
  simp only [neighbors, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range, List.mem_range'_1,
    List.pure_def, ite_true, List.mem_singleton]
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, l, hl, h⟩
    refine ⟨(i, j, k, l), ?_, h.symm⟩
    simp only [legal, decide_eq_true_eq]
    omega
  · rintro ⟨⟨i, j, k, l⟩, h, rfl⟩
    simp only [legal, decide_eq_true_eq] at h
    exact ⟨i, by omega, j, by omega, k, by omega, l, by omega, rfl⟩

lemma within_step (x y : List ℕ) (t : ℕ) :
    within (.moves .blockInterchange) x y (t + 1) = true ↔
      x = y ∨ ∃ c, legal x.length c = true ∧
        within (.moves .blockInterchange) (move x c) y t = true := by
  simp only [within, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, neighbor_iff_cut]
  constructor
  · rintro (h | ⟨z, ⟨c, h, rfl⟩, hz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, h, hz⟩
  · rintro (h | ⟨c, h, hc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨move x c, ⟨c, h, rfl⟩, hc⟩

lemma within_iff_path (x y : List ℕ) (t : ℕ) :
    within (.moves .blockInterchange) x y t = true ↔
      ∃ cs : List Cuts, cs.length ≤ t ∧ readPath x cs = some y := by
  induction t generalizing x with
  | zero =>
    constructor
    · intro h
      simp only [within, beq_iff_eq] at h
      exact ⟨[], by simp, by simp [readPath, h]⟩
    · rintro ⟨cs, hc, hr⟩
      have h : cs = [] := List.length_eq_zero_iff.mp (by omega)
      simpa [h, readPath, within] using hr
  | succ t ih =>
    rw [within_step]
    constructor
    · rintro (h | ⟨c, hc, hy⟩)
      · exact ⟨[], by simp, by simp [readPath, h]⟩
      · obtain ⟨cs, hl, hr⟩ := (ih (move x c)).1 hy
        exact ⟨c::cs, by simpa using Nat.succ_le_succ hl, by simpa [readPath, hc] using hr⟩
    · rintro ⟨cs, hl, hr⟩
      cases cs with
      | nil => exact Or.inl (by simpa [readPath] using hr)
      | cons c cs =>
        cases hc : legal x.length c with
        | false => simp [readPath, hc] at hr
        | true =>
          exact Or.inr ⟨c, hc,(ih (move x c)).2 ⟨cs, by simpa
            using hl, by simpa [readPath, hc] using hr⟩⟩

def shift (n : ℕ) (c : Cuts) : Cuts := (n + c.1, n + c.2.1, n + c.2.2.1, n + c.2.2.2)

lemma shiftedLegal (n m : ℕ) (c : Cuts) : legal (n + m) (shift n c) = legal m c := by
  rcases c with ⟨i, j, k, l⟩
  simp [legal, shift]

lemma shiftedMove (p x : List ℕ) (c : Cuts) :
    move (p ++ x) (shift p.length c) = p ++ move x c := by
  rcases c with ⟨i, j, k, l⟩
  simp only [move, shift, List.take_length_add_append, List.drop_length_add_append,
    Nat.add_sub_add_left, List.append_assoc]

lemma readPath_prefix (p : List ℕ) {x y : List ℕ} {cs : List Cuts}
    (h : readPath x cs = some y) : readPath (p ++ x) (cs.map (shift p.length)) = some (p ++ y) := by
  induction cs generalizing x with
  | nil => simpa [readPath, Option.some.injEq] using congrArg (fun z => z.map (p ++ ·)) h
  | cons c cs ih =>
    cases hc : legal x.length c with
    | false => simp [readPath, hc] at h
    | true =>
      simp only [List.map_cons, readPath, List.length_append, shiftedLegal, hc, ite_true,
        shiftedMove]
      exact ih (by simpa [readPath, hc] using h)

lemma diameter_path {x y : List ℕ} (h : x.Perm y) :
    ∃ cs : List Cuts, cs.length ≤ y.length ∧ readPath x cs = some y := by
  induction y generalizing x with
  | nil =>
    have hx : x = [] := List.length_eq_zero_iff.mp (by simpa using h.length_eq)
    exact ⟨[], by simp, by simp [readPath, hx]⟩
  | cons b y ih =>
    obtain ⟨p, s, rfl⟩ := List.append_of_mem (h.mem_iff.mpr (by simp : b ∈ b :: y))
    have h' : (p ++ s).Perm y := List.Perm.cons_inv (List.perm_middle.symm.trans h)
    obtain ⟨cs, hc, hr⟩ := ih h'
    let suffix := cs.map (shift 1)
    have hx : readPath (b :: (p ++ s)) suffix = some (b :: y) := by
      simpa [suffix] using readPath_prefix [b] hr
    by_cases hp : p = []
    · subst p
      exact ⟨suffix, by simpa [suffix] using Nat.le_succ_of_le hc, by simpa using hx⟩
    · let c : Cuts := (0, p.length, p.length, p.length+1)
      have hl : legal (p ++ b :: s).length c = true := by
        have hp' := List.length_pos_iff_ne_nil.mpr hp
        simp only [legal, c, List.length_append, List.length_cons, decide_eq_true_eq]
        omega
      have hm : move (p ++ b :: s) c = b :: (p ++ s) := by
        simp [move, c, List.drop_length_add_append]
      refine ⟨c :: suffix, by simpa [suffix] using Nat.succ_le_succ hc, ?_⟩
      rw [readPath, ite_eq_left hl, hm]
      exact hx

lemma capped_path {x y : List ℕ} (hp : x.Perm y) {t : ℕ}
    (h : within (.moves .blockInterchange) x y t = true) :
    ∃ cs : List Cuts, cs.length ≤ t ∧ cs.length ≤ y.length ∧ readPath x cs = some y := by
  by_cases ht : t ≤ y.length
  · obtain ⟨cs, hc, hr⟩ := (within_iff_path x y t).1 h
    exact ⟨cs, hc, hc.trans ht, hr⟩
  · obtain ⟨cs, hc, hr⟩ := diameter_path hp
    exact ⟨cs, hc.trans (by omega), hc, hr⟩

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

end

section

open Cslib.Complexity.PermutationConsensus

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

abbrev PathsOK (s : List ℕ) (rows : List (List ℕ)) (ps : List (List Cuts)) : Prop :=
  List.Forall₂ (fun a c => readPath s c = some a) rows ps

def cost (ps : List (List Cuts)) : ℕ := (ps.map List.length).sum

lemma fits_cons_iff (s a : List ℕ) (as : List (List ℕ)) (t : ℕ) :
    fits (.moves .blockInterchange) .median s (a :: as) t = true ↔
      ∃ u ≤ t, within (.moves .blockInterchange) s a u = true ∧
        fits (.moves .blockInterchange) .median s as (t - u) = true := by
  simp only [fits, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    exact ⟨u, by omega, h1, h2⟩
  · rintro ⟨u, hu, h1, h2⟩
    exact ⟨u, by omega, h1, h2⟩

lemma paths_imp_fits (s : List ℕ) {rows : List (List ℕ)} {ps : List (List Cuts)}
    (h : PathsOK s rows ps) (t : ℕ) (ht : cost ps ≤ t) :
    fits (.moves .blockInterchange) .median s rows t = true := by
  induction h generalizing t with
  | nil => simp [fits]
  | @cons a c rows ps h1 h2 ih =>
    have hs : c.length + cost ps ≤ t := by simpa [cost] using ht
    apply (fits_cons_iff s a rows t).mpr
    exact ⟨c.length, by omega,(within_iff_path s a c.length).2 ⟨c, le_rfl, h1⟩,
      ih (t - c.length) (by omega)⟩

-- Even if the budget has exponentially large numerical value in its bit length, each row
-- needs at most the degree in a certificate. Preserve the original total budget.
lemma fits_imp_short_paths (s : List ℕ) (rows : List (List ℕ)) (t : ℕ)
    (hperm : ∀ a ∈ rows, s.Perm a)
    (h : fits (.moves .blockInterchange) .median s rows t = true) :
    ∃ ps, PathsOK s rows ps ∧ cost ps ≤ t ∧ ∀ c ∈ ps, c.length ≤ s.length := by
  induction rows generalizing t with
  | nil => exact ⟨[], .nil, by simp [cost], by simp⟩
  | cons a rows ih =>
    obtain ⟨u, hu, hm, hr⟩ := (fits_cons_iff s a rows t).mp h
    have hp : s.Perm a := hperm a (by simp)
    obtain ⟨cs, hc, hn, hpath⟩ := capped_path hp hm
    obtain ⟨ps, hok, hs, hshort⟩ := ih (t - u) (fun a ha => hperm a (by simp [ha])) hr
    refine ⟨cs :: ps, .cons hpath hok, ?_, ?_⟩
    · change cs.length + cost ps ≤ t
      omega
    · intro c hh
      rcases List.mem_cons.mp hh with rfl | hh
      · rwa [hp.length_eq]
      · exact hshort c hh

lemma wellFormed_three (a b c : List ℕ) :
    wellFormed [a, b, c] = true ↔
      a.Perm (List.range' 1 a.length) ∧ b.Perm (List.range' 1 a.length) ∧
        c.Perm (List.range' 1 a.length) := by
  simp [wellFormed, List.all_cons, Bool.and_eq_true]

lemma mem_permutation_alphabet (a s : List ℕ) :
    s ∈ (List.range' 1 a.length).permutations ↔ s.Perm (List.range' 1 a.length) := by
  exact List.mem_permutations

-- This separates the mathematical witness and safety checks from the bit-level implementation.
lemma accepts_three_has_short_paths (a b c : List ℕ) (t : ℕ) :
    accepts (.moves .blockInterchange) .median (some 3) ([a, b, c], t) = true ↔
      wellFormed [a, b, c] = true ∧ ∃ s, s.Perm (List.range' 1 a.length) ∧
        ∃ ps, PathsOK s [a, b, c] ps ∧ cost ps ≤ t ∧ ∀ cs ∈ ps, cs.length ≤ a.length := by
  have ha' : accepts (.moves .blockInterchange) .median (some 3) ([a, b, c], t) =
      (wellFormed [a, b, c] && (List.range' 1 a.length).permutations.any
        (fun s => fits (.moves .blockInterchange) .median s [a, b, c] t)) := by
    simp [accepts]
  rw [ha']
  simp only [Bool.and_eq_true, List.any_eq_true, mem_permutation_alphabet]
  constructor
  · rintro ⟨hw, s, hs, hfits⟩
    obtain ⟨ha, hb, hc⟩ := (wellFormed_three a b c).1 hw
    have hp : ∀ x ∈ [a, b, c], s.Perm x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hs.trans ha.symm
      · exact hs.trans hb.symm
      · exact hs.trans hc.symm
    obtain ⟨ps, hp', ht, hn⟩ := fits_imp_short_paths s [a, b, c] t hp hfits
    refine ⟨hw, s, hs, ps, hp', ht, ?_⟩
    intro cs hm
    have he : s.length = a.length := by simpa using hs.length_eq
    rw [← he]
    exact hn cs hm
  · rintro ⟨hw, s, hs, ps, hp, ht, _⟩
    exact ⟨hw, s, hs, paths_imp_fits s hp t ht⟩

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

end
