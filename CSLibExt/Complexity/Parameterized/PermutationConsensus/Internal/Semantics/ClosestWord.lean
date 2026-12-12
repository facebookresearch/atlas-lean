/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus
public import Mathlib.Data.List.Nodup
public import Mathlib.GroupTheory.Perm.Basic

/-! # Closest Word -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

-- For element swaps, a row is a permutation of positions in one-line form.
def permWord {n : ℕ} (p : Perm (Fin n)) : List ℕ := List.ofFn fun i => (p i).val + 1

@[simp] lemma length_permWord {n : ℕ} (p : Perm (Fin n)) : (permWord p).length = n :=
  List.length_ofFn

lemma permWord_injective (n : ℕ) : Function.Injective (permWord (n := n)) := by
  intro p q he
  ext i
  have h := congrArg (fun w : List ℕ => w[i.val]?) he
  have hb : i.val < (permWord p).length := by rw [length_permWord]; exact i.isLt
  have hc : i.val < (permWord q).length := by rw [length_permWord]; exact i.isLt
  rw [List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hc, Option.some.injEq] at h
  simp only [permWord, List.getElem_ofFn] at h
  change (p i).val + 1 = (q i).val + 1 at h
  omega

lemma exists_permWord {n : ℕ} {x : List ℕ} (hx : x.Perm (List.range' 1 n)) :
    ∃ p : Perm (Fin n), permWord p = x := by
  have hl : x.length = n := hx.length_eq.trans List.length_range'
  have hn : x.Nodup := hx.symm.nodup List.nodup_range'
  have bound (i : Fin n) : i.val < x.length := by rw [hl]; exact i.isLt
  have hv (i : Fin n) : 0 < x[i.val]'(bound i) ∧ x[i.val]'(bound i) ≤ n := by
    have hmem := hx.mem_iff.mp (List.getElem_mem (bound i))
    obtain ⟨j,hj,he⟩ := List.mem_range'.mp hmem
    simp only [Nat.one_mul] at he
    omega
  let f (i : Fin n) : Fin n := ⟨x[i.val]'(bound i) - 1, by have h := hv i; omega⟩
  have hi : Function.Injective f := by
    intro i j h
    have hb := hv i
    have hc := hv j
    have hh := congrArg Fin.val h
    change x[i.val]'(bound i) - 1 = x[j.val]'(bound j) - 1 at hh
    exact Fin.ext (hn.getElem_inj_iff.mp (by omega))
  let p := Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  refine ⟨p, List.ext_getElem (by rw [length_permWord,hl]) ?_⟩
  intro i hp hxi
  have hi' : i < n := by omega
  have hu := (hv ⟨i,hi'⟩).1
  change 0 < x[i]'hxi at hu
  simp only [permWord,List.getElem_ofFn]
  change x[i]'hxi - 1 + 1 = x[i]
  omega

private lemma mem_guarded_singleton {y z : List ℕ} {p : Prop} [Decidable p] :
    y ∈ (if p then [z] else []) ↔ p ∧ y = z := by
  by_cases hp : p <;> simp [hp]

lemma neighbors_swap_iff {x y : List ℕ} :
    y ∈ neighbors .swap x ↔ ∃ i k, i < k ∧ k < x.length ∧
      y = x.take i ++ (x.drop k).take 1 ++ (x.drop (i+1)).take (k-(i+1)) ++
          (x.drop i).take 1 ++ x.drop (k+1) := by
  simp only [neighbors,List.bind_eq_flatMap,List.mem_flatMap,List.mem_range,
    List.mem_range'_1,List.pure_def,mem_guarded_singleton,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨i,hi,j,hj,k,hk,l,hl,⟨rfl,rfl⟩,he⟩
    exact ⟨i,k,by omega,by omega,by simpa only [Nat.add_sub_cancel_left] using he⟩
  · rintro ⟨i,k,hi,hk,he⟩
    exact ⟨i,by omega,i+1,by omega,k,by omega,k+1,by omega,⟨rfl,rfl⟩,
      by simpa only [Nat.add_sub_cancel_left] using he⟩

end Cslib.Complexity.PermutationConsensus.ClosestSearch
