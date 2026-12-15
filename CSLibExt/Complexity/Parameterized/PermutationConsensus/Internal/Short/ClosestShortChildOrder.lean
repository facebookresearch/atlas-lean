/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortSolver
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortChildren

/-! # Closest Short Child Order -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace

open Equiv Equiv.Perm
open Cslib.Complexity.ClosestShortMove (Choice moveAt width)
open Cslib.Complexity.ClosestShortChildren (choices rowsAt rowsFrom)

def choiceOf : Kind → Choice
  | .swap => .swap2
  | .left => .left3
  | .right => .right3

private lemma width_choice (k : Kind) : width (choiceOf k) = k.first+k.second := by
  cases k <;> rfl

private lemma moveAt_shortCut (k : Kind) (row : List ℕ) (i : ℕ)
    (h : i + k.first + k.second ≤ row.length) :
    moveAt (choiceOf k) i row = some (shortCut row i k.first k.second) := by
  let tail := row.drop i
  have hlen : k.first+k.second ≤ tail.length := by simp only [tail,List.length_drop]; omega
  rw [ClosestShortMove.moveAt_take_drop]
  have hdrop : row.drop i = tail := rfl
  have h1 : row.drop (i+k.first) = tail.drop k.first := by
    change row.drop (i+k.first) = (row.drop i).drop k.first
    rw [List.drop_drop]
  have h2 : row.drop (i+k.first+k.second) = tail.drop (k.first+k.second) := by
    change row.drop (i+k.first+k.second) = (row.drop i).drop (k.first+k.second)
    rw [List.drop_drop,Nat.add_assoc]
  rw [shortCut,h1,h2,hdrop]
  change ((ClosestShortMove.localMove (choiceOf k) tail).map ((row.take i) ++ ·)) = _
  rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩ <;> cases k <;>
    simp [choiceOf, Kind.first, Kind.second, ClosestShortMove.localMove] at hlen ⊢

def maskWord {n : ℕ} (S : Finset (Fin n)) := List.ofFn fun i => decide (i ∈ S)

private lemma window_iff {n : ℕ} (S : Finset (Fin n)) (i w : ℕ) (hw : 0 < w) :
    ((maskWord S).drop i).take w = List.replicate w true ↔
      i+w ≤ n ∧ ∀ j : Fin n, i ≤ j.val → j.val < i+w → j ∈ S := by
  constructor
  · intro h
    have hl := congrArg List.length h
    simp only [maskWord,List.length_take,List.length_drop,List.length_ofFn,
      List.length_replicate] at hl
    have hlen : i+w≤n := by omega
    refine ⟨hlen,?_⟩
    intro j hj hj'
    let u := j.val-i
    have hu : u < w := by dsimp [u]; omega
    have he := congrArg (fun a : List Bool => a[u]?) h
    have hidx : u < (((maskWord S).drop i).take w).length := by
      rw [h, List.length_replicate]
      exact hu
    have hidx' : u < (List.replicate w true).length := by rw [List.length_replicate]; exact hu
    rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hidx', Option.some.injEq,
      List.getElem_take,List.getElem_drop,List.getElem_replicate] at he
    simp only [maskWord,List.getElem_ofFn,decide_eq_true_eq] at he
    have hE : (⟨i+u,by dsimp [u]; omega⟩ : Fin n) = j := Fin.ext (by dsimp [u]; omega)
    rwa [← hE]
  · rintro ⟨hlen,hS⟩
    apply List.ext_getElem (by
      simp only [maskWord,List.length_take,List.length_drop,List.length_ofFn,List.length_replicate]
      omega)
    intro j hj hj'
    have hlt : j < w := by simpa only [List.length_replicate] using hj'
    rw [List.getElem_take,List.getElem_drop,List.getElem_replicate]
    simp only [maskWord,List.getElem_ofFn,decide_eq_true_eq]
    exact hS ⟨i+j,by omega⟩ (by simp) (by simp; omega)

private lemma window_move_iff {n : ℕ} (S : Finset (Fin n)) (i : ℕ) (k : Kind)
    (h : i + k.first + k.second ≤ n) :
    ((maskWord S).drop i).take (width (choiceOf k)) = List.replicate (width (choiceOf k)) true ↔
      (makeMove i k h).span ⊆ S := by
  rw [width_choice, window_iff S i (k.first+k.second) (by have := k.first_pos; omega)]
  have hp := k.first_pos
  have hq := k.second_pos
  simp only [Nat.add_assoc] at h
  simp only [h,true_and]
  constructor
  · intro hh j hj
    rw [ShortLocalMove.span, Finset.mem_Icc] at hj
    change i ≤ j.val ∧ j.val ≤ i+k.first+k.second-1 at hj
    exact hh j hj.1 (by omega)
  · intro hh j hj hd
    apply hh
    rw [ShortLocalMove.span, Finset.mem_Icc]
    exact ⟨hj,by change j.val ≤ i+k.first+k.second-1; omega⟩

private lemma choices_eq (m : List Bool) :
    choices m = (Kind.all.map choiceOf).filter fun c =>
      decide (m.take (width c) = List.replicate (width c) true) := by
  rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨z, m⟩⟩⟩
  · decide
  · cases a <;> decide
  · cases a <;> cases b <;> decide
  · cases a <;> cases b <;> cases z <;>
      simp [choices, Cslib.Complexity.ClosestShortChildren.window, Kind.all, choiceOf,width,
        List.take_succ_cons]

private lemma filterMap_as_flatMap {α β : Type*} (xs : List α) (f : α → Option β) :
    xs.filterMap f = xs.flatMap (fun x => (f x).toList) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hf : f a <;> simp [List.flatMap_cons, hf, ih]

private lemma rowsAt_eq {n : ℕ} (x : Perm (Fin n)) (S : Finset (Fin n)) (i : ℕ) :
    rowsAt (permWord x) i ((maskWord S).drop i) =
      ((atStart n i).filter fun m => decide (m.span ⊆ S)).map fun m => permWord (x*m.perm) := by
  rw [rowsAt, choices_eq, List.filterMap_filter,List.filterMap_map,filterMap_as_flatMap,
    atStart,List.filter_flatMap,List.map_flatMap]
  congr 1
  funext k
  simp only [Function.comp_def, decide_eq_true_eq]
  by_cases h : i+k.first+k.second ≤ n
  · have hv : i+k.first+k.second ≤ (permWord x).length := by simpa only [length_permWord] using h
    by_cases hs : (makeMove i k h).span ⊆ S
    · have hmask := (window_move_iff S i k h).mpr hs
      simp [h,hmask,hs,moveAt_shortCut k (permWord x) i hv,permWord_mul_makeMove]
    · have hmask := (window_move_iff S i k h).not.mpr hs
      simp [h,hmask,hs]
  · have hmask : ¬ (((maskWord S).drop i).take (width (choiceOf k)) =
          List.replicate (width (choiceOf k)) true) := by
      rw [width_choice,window_iff S i (k.first+k.second) (by have := k.first_pos; omega)]
      intro hm
      exact h (by have := hm.1; omega)
    simp [h,hmask]

private lemma rowsFrom_range (row : List ℕ) (m : List Bool) (i : ℕ) :
    rowsFrom row i m = (List.range m.length).flatMap fun j => rowsAt row (i+j) (m.drop j) := by
  induction m generalizing i with
  | nil => rfl
  | cons b bs ih =>
    rw [rowsFrom, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      ih (i+1)]
    simp only [Nat.add_zero,List.drop_zero,List.drop_succ_cons]
    congr 1
    exact congrArg (fun f : ℕ → List (List ℕ) => (List.range bs.length).flatMap f)
      (funext (fun j => by rw [show i+j.succ = i+1+j by omega]))

private lemma map_finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [Fin.val_zero]
    have he : (Fin.val : Fin (n+1) → ℕ) ∘ Fin.succ = Nat.succ ∘ Fin.val := by
      funext i
      rfl
    rw [he,←List.map_map,ih]

private lemma drop_starts_filter {n : ℕ} (S : Finset (Fin n)) (xs : List (Fin n)) :
    (xs.filter (fun i => decide (i ∈ S))).flatMap
        (fun i => (atStart n i.val).filter fun m => decide (m.span ⊆ S)) =
      xs.flatMap (fun i => (atStart n i.val).filter fun m => decide (m.span ⊆ S)) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    by_cases h : i ∈ S
    · simp only [List.filter_cons, decide_eq_true h, ite_true,List.flatMap_cons,ih]
    · have he : ((atStart n i.val).filter fun m => decide (m.span ⊆ S)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro m hm
        obtain ⟨hl,hs⟩ := List.mem_filter.mp hm
        have hlo := ((mem_atStart_iff (n := n) (i := i.val)).mp hl).2
        have hi : m.lo = i := Fin.ext hlo
        exact h (hi ▸ (decide_eq_true_eq.mp hs) m.lo_mem_span)
      simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, ite_false,
        List.flatMap_cons,he,List.nil_append,ih]

/- The wire generator's order is exactly the pure algorithm's order, including both rotations. -/
lemma rowsFrom_eq_movesNear {n : ℕ} (x : Perm (Fin n)) (t : ℕ) (s : Finset (Fin n)) :
    rowsFrom (permWord x) 0 (List.ofFn fun i => decide (i ∈ neighborhood t s)) =
      (movesNear t s).map (fun m => permWord (x*m.perm)) := by
  let S := neighborhood t s
  change rowsFrom (permWord x) 0 (maskWord S) = _
  rw [rowsFrom_range]
  simp only [maskWord,List.length_ofFn,Nat.zero_add]
  rw [← map_finRange_val n, List.flatMap_map]
  change (List.finRange n).flatMap (fun i => rowsAt (permWord x) i.val ((maskWord S).drop i.val))
    = _
  unfold movesNear
  change _ = (((List.finRange n).filter fun i => decide (i ∈ S)).flatMap
    (fun i => (atStart n i.val).filter fun m => decide (m.span ⊆ S))).map _
  rw [drop_starts_filter,List.map_flatMap]
  simp only [rowsAt_eq]

end Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace
