/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestFirstReturn
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Closest Cyclic Order -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

private lemma rotate_pow_val {n : ℕ} (x : Fin (n + 1)) (t : ℕ) :
    ((finRotate (n+1) ^ t) x).val = (x.val+t) % (n+1) := by
  induction t with
  | zero => simp only [pow_zero, one_apply, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
  | succ t ih =>
    have step (y : Fin (n+1)) : (finRotate (n+1) y).val = (y.val+1) % (n+1) := by
      rw [coe_finRotate]
      split
      · rename_i hy
        rw [hy, Fin.val_last, Nat.mod_self]
      · rename_i hy
        exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last hy))).symm
    rw [pow_succ', Equiv.Perm.mul_apply, step, ih, Nat.mod_add_mod, Nat.add_assoc]

lemma finRotate_isCycleOn_univ (n : ℕ) : (finRotate n).IsCycleOn Set.univ := by
  refine ⟨Set.bijOn_univ.mpr (finRotate n).bijective, ?_⟩
  intro i _ j _
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let t := j.val + (n+1) - i.val
    have hsum : i.val + t = j.val + (n+1) := by dsimp [t]; omega
    refine ⟨(t : ℤ), ?_⟩
    rw [zpow_natCast]
    apply Fin.ext
    rw [rotate_pow_val,hsum,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]

private lemma ordered_cycle_firstReturn {n k : ℕ} (e : Fin (k + 1) ↪o Fin (n + 1)) :
    HasFirstReturn (finRotate (n+1)) e.toEmbedding (finRotate (k+1)) := by
  intro i
  let f := (fun x : Fin (k+1) => (e x).val)
  change ∃ m : ℕ, 0 < m ∧ (finRotate (n+1)^m) (e i) = e (finRotate (k+1) i) ∧
    ∀ t, 0 < t → t < m → (finRotate (n+1)^t) (e i) ∉ Set.range e.toEmbedding
  by_cases hlast : i = Fin.last k
  · subst i
    rw [finRotate_last]
    let L := f (Fin.last k)
    let F := f 0
    have hL : L < n+1 := (e (Fin.last k)).isLt
    have hF : F < n+1 := (e 0).isLt
    let m := (n+1)-L+F
    refine ⟨m, by dsimp [m]; omega, ?_, ?_⟩
    · apply Fin.ext
      rw [rotate_pow_val]
      change (L+m) % (n+1) = F
      rw [show L+m = F+(n+1) by dsimp [m]; omega, Nat.add_mod_right, Nat.mod_eq_of_lt hF]
    · intro t ht hm
      rintro ⟨j,hj⟩
      have hFj : F ≤ f j := e.monotone (Fin.zero_le _)
      have hjL : f j ≤ L := e.monotone (Fin.le_last _)
      have h := congrArg Fin.val hj
      rw [rotate_pow_val] at h
      change f j = (L+t) % (n+1) at h
      by_cases hu : L+t < n+1
      · rw [Nat.mod_eq_of_lt hu] at h
        omega
      · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hu),
          Nat.mod_eq_of_lt (by
            dsimp [m] at hm
            omega)] at h
        dsimp [m] at hm
        omega
  · let j := finRotate (k+1) i
    have hj : j.val = i.val+1 := coe_finRotate_of_ne_last hlast
    have hm : f i < f j := e.strictMono (by change i.val < j.val; omega)
    have hb : f j < n+1 := (e j).isLt
    refine ⟨f j - f i, by omega, ?_, ?_⟩
    · apply Fin.ext
      rw [rotate_pow_val]
      change (f i + (f j - f i)) % (n+1) = f j
      rw [Nat.add_sub_of_le hm.le,Nat.mod_eq_of_lt hb]
    · intro t h0 ht
      rintro ⟨u,hu⟩
      have h := congrArg Fin.val hu
      rw [rotate_pow_val] at h
      change f u = (f i+t) % (n+1) at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      have hiu : i < u := e.lt_iff_lt.mp (show f i < f u by omega)
      have huj : u < j := e.lt_iff_lt.mp (show f u < f j by omega)
      change i.val < u.val at hiu
      change u.val < j.val at huj
      omega

lemma full_cycle_of_ordered_pattern_iff {n k : ℕ} (a : Perm (Fin (k + 1)))
    (e : Fin (k + 1) ↪o Fin (n + 1)) :
    (finRotate (n+1) * a.viaEmbedding e.toEmbedding).IsCycleOn Set.univ ↔
      (finRotate (k+1) * a).IsCycleOn Set.univ :=
  isCycleOn_univ_iff_firstReturn (hasFirstReturn_mul_viaEmbedding (ordered_cycle_firstReturn e))
    (hits_viaEmbedding_of_full (finRotate_isCycleOn_univ _) 0)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
