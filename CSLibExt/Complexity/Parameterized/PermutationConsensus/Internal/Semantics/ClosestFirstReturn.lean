/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! # Closest First Return -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

variable {α β : Type*}

-- Return to the selected labels after a positive number of successor edges.
def HasFirstReturn (p : Perm α) (e : β ↪ α) (g : Perm β) : Prop :=
  ∀ i, ∃ m : ℕ, 0 < m ∧ (p^m) (e i) = e (g i) ∧
    ∀ t, 0 < t → t < m → (p^t) (e i) ∉ Set.range e

lemma sameCycle_firstReturn_iff [Finite α] [Finite β] {p : Perm α} {e : β ↪ α}
    {g : Perm β} (h : HasFirstReturn p e g) (i j : β) :
    p.SameCycle (e i) (e j) ↔ g.SameCycle i j := by
  constructor
  · intro hs
    have walk (t : ℕ) (i j : β) (ht : (p^t) (e i) = e j) : g.SameCycle i j := by
      induction t using Nat.strongRecOn generalizing i j with
      | ind t ih =>
        by_cases hz : t = 0
        · subst t
          have he : i = j := e.injective (by simpa only [pow_zero, one_apply] using ht)
          subst j
          exact SameCycle.refl g i
        · obtain ⟨m,hm,hret,hno⟩ := h i
          have hle : m ≤ t := by
            by_contra hn
            exact hno t (Nat.pos_of_ne_zero hz) (Nat.lt_of_not_ge hn) ⟨j, ht.symm⟩
          have hrest : (p^(t-m)) (e (g i)) = e j := by
            rw [← hret, ← mul_apply, ← pow_add, Nat.sub_add_cancel hle, ht]
          exact (show g.SameCycle i (g i) from ⟨1, by simp only [zpow_one]⟩).trans
            (ih (t-m) (by omega) (g i) j hrest)
    obtain ⟨t, ht⟩ := hs.exists_nat_pow_eq
    exact walk t i j ht
  · intro hs
    have step (k : β) : p.SameCycle (e k) (e (g k)) := by
      obtain ⟨m,_,hm,_⟩ := h k
      exact ⟨(m : ℤ), by simpa only [zpow_natCast] using hm⟩
    obtain ⟨t, rfl⟩ := hs.exists_nat_pow_eq
    clear hs
    induction t with
    | zero => simpa only [pow_zero, one_apply] using SameCycle.refl p (e i)
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (step ((g^t) i))

lemma isCycleOn_univ_iff_firstReturn [Finite α] [Finite β] {p : Perm α} {e : β ↪ α}
    {g : Perm β} (h : HasFirstReturn p e g) (hit : ∀ a, ∃ i, p.SameCycle a (e i)) :
    p.IsCycleOn Set.univ ↔ g.IsCycleOn Set.univ := by
  constructor
  · intro hp
    refine ⟨Set.bijOn_univ.mpr g.bijective, ?_⟩
    intro i _ j _
    exact (sameCycle_firstReturn_iff h i j).mp (hp.2 (Set.mem_univ _) (Set.mem_univ _))
  · intro hg
    refine ⟨Set.bijOn_univ.mpr p.bijective, ?_⟩
    intro x _ y _
    obtain ⟨i,hi⟩ := hit x
    obtain ⟨j,hj⟩ := hit y
    exact hi.trans (((sameCycle_firstReturn_iff h i j).mpr
      (hg.2 (Set.mem_univ _) (Set.mem_univ _))).trans hj.symm)

-- Replacing successors at the selected labels composes the return map with
-- the chosen permutation pattern; all intermediate successors are unchanged.
lemma hasFirstReturn_mul_viaEmbedding {p : Perm α} {e : β ↪ α} {g a : Perm β}
    (h : HasFirstReturn p e g) : HasFirstReturn (p * a.viaEmbedding e) e (g*a) := by
  intro i
  obtain ⟨m,hm,hret,hno⟩ := h (a i)
  let R := p * a.viaEmbedding e
  have path (t : ℕ) (hp : 0 < t) (ht : t ≤ m) : (R^t) (e i) = (p^t) (e (a i)) := by
    induction t with
    | zero => exact False.elim (Nat.not_lt_zero _ hp)
    | succ t ih =>
      cases t with
      | zero =>
        change R (e i) = p (e (a i))
        simp only [R, Equiv.Perm.mul_apply, viaEmbedding_apply]
      | succ t =>
        have hR := congrArg (fun z : Perm α => z (e i)) (pow_succ' R (t+1))
        have hP := congrArg (fun z : Perm α => z (e (a i))) (pow_succ' p (t+1))
        rw [hR, hP, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          ih (Nat.succ_pos _) (Nat.le_of_succ_le ht)]
        exact congrArg p (viaEmbedding_apply_of_notMem _ _ _
          (hno (t+1) (Nat.succ_pos _) (Nat.lt_of_succ_le ht)))
  refine ⟨m,hm,?_,fun t ht0 ht => ?_⟩
  · change (R^m) (e i) = e (g (a i))
    rw [path m hm le_rfl]
    exact hret
  · change (R^t) (e i) ∉ Set.range e
    rw [path t ht0 ht.le]
    exact hno t ht0 ht

-- A cycle cannot be lost outside the selected labels: before its first hit,
-- a path from any vertex follows the unmodified permutation.
lemma hits_viaEmbedding_of_full [Finite α] {p : Perm α} {e : β ↪ α} {a : Perm β}
    (hp : p.IsCycleOn Set.univ) (i₀ : β) (x : α) :
    ∃ i, (p * a.viaEmbedding e).SameCycle x (e i) := by
  classical
  obtain ⟨n, hn⟩ := (hp.2 (Set.mem_univ x) (Set.mem_univ (e i₀))).exists_nat_pow_eq
  have hex : ∃ t : ℕ, (p^t) x ∈ Set.range e := ⟨n,i₀,hn.symm⟩
  let t := Nat.find hex
  obtain ⟨i,hi⟩ := Nat.find_spec hex
  let R := p * a.viaEmbedding e
  have step (m : ℕ) (hm : m ≤ t) : (R^m) x = (p^m) x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
        ih (Nat.le_of_succ_le hm)]
      exact congrArg p (viaEmbedding_apply_of_notMem _ _ _ (Nat.find_min hex (Nat.lt_of_succ_le
        hm)))
  exact ⟨i, (t : ℤ), by rw [zpow_natCast, step t le_rfl]; exact hi.symm⟩

end Cslib.Complexity.PermutationConsensus.ClosestSearch
