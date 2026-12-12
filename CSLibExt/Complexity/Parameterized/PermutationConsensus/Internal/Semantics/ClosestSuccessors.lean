/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestCyclicOrder
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSwapSolver
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Closest Successors -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

-- Add the immovable anchor 0 to the one-line alphabet. The position
-- equivalent to `some i` carries the original value at position i.
def anchored {n : ℕ} (p : Perm (Fin n)) : Perm (Fin (n+1)) :=
  (finSuccEquiv n).trans ((Equiv.optionCongr p).trans (finSuccEquiv n).symm)

@[simp] lemma anchored_zero {n : ℕ} (p : Perm (Fin n)) : anchored p 0 = 0 := by
  simp [anchored]

@[simp] lemma anchored_succ {n : ℕ} (p : Perm (Fin n)) (i : Fin n) :
    anchored p i.succ = (p i).succ := by
  simp [anchored]

def successor {n : ℕ} (p : Perm (Fin n)) : Perm (Fin (n+1)) :=
  (anchored p).permCongr (finRotate (n+1))

private lemma rotate_val {n : ℕ} (i : Fin (n + 1)) :
    (finRotate (n+1) i).val = (i.val+1) % (n+1) := by
  rw [coe_finRotate]
  split
  · rename_i hi
    rw [hi,Fin.val_last,Nat.mod_self]
  · rename_i hi
    exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last hi))).symm

lemma formPerm_ofFn_equiv {n : ℕ} (e : Perm (Fin (n + 1))) :
    (List.ofFn e).formPerm = e.permCongr (finRotate (n+1)) := by
  apply Equiv.ext
  intro x
  obtain ⟨i,rfl⟩ := e.surjective x
  let w := List.ofFn e
  have hw : w.Nodup := List.nodup_ofFn.mpr e.injective
  have hi : i.val < w.length := by simpa only [w,List.length_ofFn] using i.isLt
  have hg : w[i.val] = e i := by simp only [w,List.getElem_ofFn]
  rw [permCongr_apply, symm_apply_apply, ← hg, List.formPerm_apply_getElem _ hw]
  simp only [w,List.getElem_ofFn,List.length_ofFn]
  congr 1
  exact Fin.ext (rotate_val i).symm

lemma anchoredWord_values {n : ℕ} (p : Perm (Fin n)) :
    (List.ofFn (anchored p)).map Fin.val = 0 :: permWord p := by
  rw [List.ofFn_succ,List.map_cons, anchored_zero, List.map_ofFn]
  congr 1

lemma successor_isFull {n : ℕ} (p : Perm (Fin n)) : (successor p).IsCycleOn Set.univ := by
  let e := anchored p
  let R := finRotate (n+1)
  refine ⟨Set.bijOn_univ.mpr (successor p).bijective, ?_⟩
  intro x _ y _
  obtain ⟨z,rfl⟩ := e.surjective x
  obtain ⟨w,rfl⟩ := e.surjective y
  obtain ⟨t,ht⟩ := (finRotate_isCycleOn_univ (n+1)).2 (Set.mem_univ z) (Set.mem_univ w)
  refine ⟨t, ?_⟩
  change (((e.permCongrHom) R)^t) (e z) = e w
  rw [← map_zpow]
  change (e.permCongr (R^t)) (e z) = e w
  rw [permCongr_apply,symm_apply_apply]
  exact congrArg e ht

lemma successor_of_orbit {n : ℕ} (P : Perm (Fin (n + 1))) (hp : P.IsCycleOn Set.univ) :
    ∃ p : Perm (Fin n), successor p = P := by
  let f (i : Fin (n+1)) := (P^i.val) 0
  have hsur : Function.Surjective f := by
    intro x
    have hm := (mem_orbitPrefix P 0 x).mpr (hp.2 (Set.mem_univ _) (Set.mem_univ _))
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact ⟨⟨t,List.mem_range.mp ht⟩,rfl⟩
  let E : Perm (Fin (n+1)) := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsur, hsur⟩
  have hE : E 0 = 0 := by change (P^0) 0 = 0; simp only [pow_zero,one_apply]
  have hfix (x : Fin (n+1)) : E x ≠ 0 ↔ x ≠ 0 := by
    calc
      E x ≠ 0 ↔ E x ≠ E 0 := by rw [hE]
      _ ↔ x ≠ 0 := E.injective.ne_iff
  let e := finSuccAboveEquiv (0 : Fin (n+1))
  let p : Perm (Fin n) := e.trans ((E.subtypePerm hfix).trans e.symm)
  have hep : anchored p = E := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [anchored_zero,hE]
    · rw [anchored_succ]
      have hsub (s : Fin n) : (e s).val = s.succ := by
        change Fin.succAbove 0 s = s.succ
        rw [Fin.succAbove_zero]
      rw [← hsub]
      change (e (e.symm ((E.subtypePerm hfix) (e i)))).val = E i.succ
      simp only [Equiv.apply_symm_apply,subtypePerm_apply,hsub]
  refine ⟨p, ?_⟩
  unfold successor
  rw [hep]
  apply Equiv.ext
  intro x
  obtain ⟨i,rfl⟩ := E.surjective x
  rw [permCongr_apply,symm_apply_apply]
  change (P^((finRotate (n+1) i).val)) 0 = P ((P^i.val) 0)
  by_cases hlast : i = Fin.last n
  · subst i
    rw [finRotate_last,Fin.val_zero,Fin.val_last,pow_zero,Perm.one_apply,← Perm.mul_apply,←
      pow_succ']
    have hfull : P.IsCycleOn ((Finset.univ : Finset (Fin (n+1))) : Set (Fin (n+1))) := by
      simpa only [Finset.coe_univ] using hp
    have hper := (hfull.pow_apply_eq (Finset.mem_univ (0 : Fin (n+1))) (n := n+1)).mpr (by simp)
    exact hper.symm
  · rw [coe_finRotate_of_ne_last hlast,pow_succ',Perm.mul_apply]

end Cslib.Complexity.PermutationConsensus.ClosestSearch
