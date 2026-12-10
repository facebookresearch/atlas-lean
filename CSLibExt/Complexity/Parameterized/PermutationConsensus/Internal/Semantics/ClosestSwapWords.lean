/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestWord
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSwapFactors

/-! # Closest Swap Words -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

def swapCut {α : Type*} (x : List α) (i k : ℕ) : List α :=
  x.take i ++ (x.drop k).take 1 ++ (x.drop (i+1)).take (k-(i+1)) ++
    (x.drop i).take 1 ++ x.drop (k+1)

private lemma length_swapCut {α : Type*} (x : List α) {i k : ℕ}
    (hi : i < k) (hk : k < x.length) : (swapCut x i k).length = x.length := by
  simp only [swapCut, List.length_append, List.length_take, List.length_drop]
  omega

private lemma getElem_swapCut {α : Type*} (x : List α) {i k r : ℕ}
    (hi : i < k) (hk : k < x.length) (hr : r < x.length)
    (hr' : r < (swapCut x i k).length) :
    (swapCut x i k)[r] = if r = i then x[k] else if r = k then x[i]'(by omega) else x[r] := by
  let a := x.take i
  let b := (x.drop k).take 1
  let c := (x.drop (i+1)).take (k-(i+1))
  let d := (x.drop i).take 1
  let e := x.drop (k+1)
  have ha : a.length = i := by simp only [a,List.length_take]; omega
  have hb : b.length = 1 := by simp only [b,List.length_take,List.length_drop]; omega
  have hc : c.length = k-(i+1) := by simp only [c,List.length_take,List.length_drop]; omega
  have hd : d.length = 1 := by simp only [d,List.length_take,List.length_drop]; omega
  have hlist : swapCut x i k = a ++ (b ++ (c ++ (d ++ e))) := by
    simp only [swapCut, a, b, c, d, e, List.append_assoc]
  simp only [hlist]
  by_cases h₁ : r < i
  · rw [List.getElem_append_left (by omega : r < a.length)]
    change (x.take i)[r] = _
    rw [List.getElem_take, ite_eq_right (by omega : r ≠ i), ite_eq_right (by omega : r ≠ k)]
  · rw [List.getElem_append_right (by omega : a.length ≤ r)]
    by_cases h₂ : r = i
    · rw [List.getElem_append_left (by omega : r-a.length < b.length)]
      change ((x.drop k).take 1)[r-a.length] = _
      rw [List.getElem_take,List.getElem_drop,ite_eq_left h₂]
      congr 1
      omega
    · rw [List.getElem_append_right (by omega : b.length ≤ r-a.length)]
      by_cases h₃ : r < k
      · rw [List.getElem_append_left (by omega : r-a.length-b.length < c.length)]
        change ((x.drop (i+1)).take (k-(i+1)))[r-a.length-b.length] = _
        rw [List.getElem_take,List.getElem_drop,ite_eq_right h₂,ite_eq_right (by omega : r ≠ k)]
        congr 1
        omega
      · rw [List.getElem_append_right (by omega : c.length ≤ r-a.length-b.length)]
        by_cases h₄ : r = k
        · rw [List.getElem_append_left (by omega : r-a.length-b.length-c.length < d.length)]
          change ((x.drop i).take 1)[r-a.length-b.length-c.length] = _
          rw [List.getElem_take,List.getElem_drop,ite_eq_right h₂,ite_eq_left h₄]
          congr 1
          omega
        · rw [List.getElem_append_right (by omega : d.length ≤ r-a.length-b.length-c.length)]
          change (x.drop (k+1))[r-a.length-b.length-c.length-d.length]'(by
            simp only [List.length_drop]; omega) = _
          rw [List.getElem_drop,ite_eq_right h₂,ite_eq_right h₄]
          congr 1
          omega

private lemma permWord_mul_swapCut {n : ℕ} (p : Perm (Fin n)) {i k : Fin n}
    (h : i < k) :
    permWord (p * swap i k) = swapCut (permWord p) i.val k.val := by
  have hi : i.val < k.val := h
  have hk : k.val < (permWord p).length := by simpa only [length_permWord] using k.isLt
  apply List.ext_getElem (by rw [length_swapCut _ hi hk,length_permWord,length_permWord])
  intro r hr ht
  have hr' : r < (permWord p).length := by simpa only [length_permWord] using hr
  rw [getElem_swapCut _ hi hk hr' ht]
  simp only [permWord,List.getElem_ofFn,mul_apply]
  by_cases hri : r = i.val
  · rw [ite_eq_left hri]
    have he : (⟨r,by simpa only [length_permWord] using hr⟩ : Fin n) = i := Fin.ext hri
    rw [he,swap_apply_left]
  by_cases hrk : r = k.val
  · rw [ite_eq_right hri,ite_eq_left hrk]
    have he : (⟨r,by simpa only [length_permWord] using hr⟩ : Fin n) = k := Fin.ext hrk
    rw [he,swap_apply_right]
  rw [ite_eq_right hri,ite_eq_right hrk,swap_apply_of_ne_of_ne (fun e => hri (congrArg Fin.val e))
    (fun e => hrk (congrArg Fin.val e))]

lemma neighbors_permWord_swap {n : ℕ} (p : Perm (Fin n)) (y : List ℕ) :
    y ∈ neighbors .swap (permWord p) ↔
      ∃ τ : Perm (Fin n), τ.IsSwap ∧ permWord (p * τ) = y := by
  rw [neighbors_swap_iff]
  constructor
  · rintro ⟨i,k,hi,hk,he⟩
    have hn : k < n := by simpa only [length_permWord] using hk
    let I : Fin n := ⟨i,by omega⟩
    let K : Fin n := ⟨k,hn⟩
    refine ⟨swap I K, ⟨I,K,?_,rfl⟩, (permWord_mul_swapCut p (show I < K from hi)).trans he.symm⟩
    exact (show I < K from hi).ne
  · rintro ⟨τ,⟨i,k,hik,rfl⟩,rfl⟩
    obtain h | h := lt_or_gt_of_ne hik
    · exact ⟨i.val,k.val,h, by simpa only [length_permWord] using k.isLt,
        permWord_mul_swapCut p h⟩
    · rw [swap_comm i k]
      exact ⟨k.val,i.val,h, by simpa only [length_permWord] using i.isLt,
        permWord_mul_swapCut p h⟩

end Cslib.Complexity.PermutationConsensus.ClosestSearch
