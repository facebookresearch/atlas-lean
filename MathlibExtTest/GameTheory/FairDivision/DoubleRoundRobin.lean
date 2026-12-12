/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FairDivision.DoubleRoundRobin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the double round-robin algorithm

* The instance of the source's Proposition 3: two agents value one good at `2` and three chores
  at `-3`. A round-robin draft can give the first agent the good and a chore, which is not EF1.
  A run of the double round-robin algorithm gives the first agent one chore, and its allocation
  is EF1, although the second agent envies the first.
* An agent who values the only remaining item negatively passes in the second phase.
* Every instance has a run, and so an allocation that is EF1 for goods and chores.
-/

namespace MathlibExtTest.GameTheory.FairDivision.DoubleRoundRobin

open MathlibExt.GameTheory.FairDivision.Indivisible

section Proposition3

-- Agents `0` and `1` value item `0` at `2` and items `1`, `2`, `3` at `-3`.
private noncomputable def v (_ : Fin 2) (o : Fin 4) : ℝ := if o = 0 then 2 else -3

private def order : Fin 2 ≃ Fin 2 := Equiv.refl _

private theorem v_chore (o : Fin 4) (ho : o ≠ 0) : ∀ i, v i o ≤ 0 := by
  intro i
  simp [v, ho]

private theorem v_good : ∃ i, 0 < v i 0 := ⟨0, by norm_num [v]⟩

-- A round-robin draft: agent `0` takes the good, then each agent takes chores.
private theorem draft : IsRoundRobinDraft order v (Equiv.refl (Fin 4)) := by
  intro t u h
  fin_cases t <;> fin_cases u <;> norm_num [order, v, Fin.ofNat] at *

private theorem not_ef1_draft :
    ¬ ∀ i j : Fin 2, (bundle (roundRobinAllocation order (Equiv.refl (Fin 4))) i ∪
        bundle (roundRobinAllocation order (Equiv.refl (Fin 4))) j).Nonempty →
      ∃ o ∈ bundle (roundRobinAllocation order (Equiv.refl (Fin 4))) i ∪
          bundle (roundRobinAllocation order (Equiv.refl (Fin 4))) j,
        bundleValue v i ((bundle (roundRobinAllocation order (Equiv.refl (Fin 4))) j).erase o) ≤
          bundleValue v i
            ((bundle (roundRobinAllocation order (Equiv.refl (Fin 4))) i).erase o) := by
  have h0 : bundle (roundRobinAllocation order (Equiv.refl (Fin 4))) 0 = {0, 2} := by decide
  have h1 : bundle (roundRobinAllocation order (Equiv.refl (Fin 4))) 1 = {1, 3} := by decide
  intro h
  obtain ⟨o, ho, hle⟩ := h 1 0 (by rw [h0, h1]; decide)
  rw [h0, h1] at ho hle
  fin_cases o <;> norm_num [bundleValue, v] at ho hle

-- The first phase: agent `0` takes the dummy item, then the agents take items `1`, `2`, `3`.
private def chores : Fin (2 * 2) ≃ ({o : Fin 4 // ∀ i, v i o ≤ 0} ⊕ Fin 1) where
  toFun t := if h : t = 0 then Sum.inr 0 else Sum.inl ⟨t, v_chore t h⟩
  invFun := Sum.elim (fun o => o.1) fun _ => 0
  left_inv t := by
    fin_cases t <;> rfl
  right_inv b := by
    rcases b with ⟨o, ho⟩ | d
    · have : o ≠ 0 := by
        rintro rfl
        norm_num [v] at ho
      simp [this]
    · fin_cases d
      rfl

-- The second phase: agent `1` takes item `0`.
private def goods : Fin 1 ≃ ({o : Fin 4 // ∃ i, 0 < v i o} ⊕ Fin 0) where
  toFun _ := Sum.inl ⟨0, v_good⟩
  invFun _ := 0
  left_inv t := Subsingleton.elim _ _
  right_inv b := by
    rcases b with ⟨o, ho⟩ | d
    · have : o = 0 := by
        by_contra h
        obtain ⟨i, hi⟩ := ho
        norm_num [v, h] at hi
      subst this
      rfl
    · exact d.elim0

private theorem run : IsDoubleRoundRobinRun order v chores goods := by
  refine ⟨?_, ?_, ?_⟩
  · intro t u h
    fin_cases t <;> fin_cases u <;> norm_num [order, v, chores, Fin.ofNat] at *
  · intro t u _
    rw [Subsingleton.elim t u]
  · intro t o ho
    have : o = ⟨0, v_good⟩ := by
      rw [← Sum.inl.injEq]
      exact ho.symm
    subst this
    norm_num [order, v]

-- Agent `1` takes the good; each chore goes to the agent at the position of its turn.
private theorem alloc_zero : doubleRoundRobinAllocation order v chores goods 0 = 1 := by
  have h : ¬ ∀ i, v i 0 ≤ 0 := fun h => by
    have := h 0
    norm_num [v] at this
  simp only [doubleRoundRobinAllocation, h, ↓reduceDIte]
  rfl

private theorem alloc_chore (o : Fin 4) (ho : o ≠ 0) :
    doubleRoundRobinAllocation order v chores goods o = Fin.ofNat 2 o.val := by
  simp only [doubleRoundRobinAllocation, v_chore o ho]
  rfl

private theorem bundle_zero :
    bundle (doubleRoundRobinAllocation order v chores goods) 0 = {2} := by
  ext o
  fin_cases o <;> simp [bundle, alloc_zero, alloc_chore, Fin.ofNat]

private theorem bundle_one :
    bundle (doubleRoundRobinAllocation order v chores goods) 1 = {0, 1, 3} := by
  ext o
  fin_cases o <;> simp [bundle, alloc_zero, alloc_chore, Fin.ofNat]

-- Agent `1` envies agent `0`: its bundle is worth `-4` to it, agent `0`'s bundle `-3`.
example : bundleValue v 1 (bundle (doubleRoundRobinAllocation order v chores goods) 1) <
    bundleValue v 1 (bundle (doubleRoundRobinAllocation order v chores goods) 0) := by
  rw [bundle_zero, bundle_one]
  norm_num [bundleValue, v]

-- Erasing one of its chores removes the envy, as the theorem guarantees.
example : ∃ o ∈ bundle (doubleRoundRobinAllocation order v chores goods) 1 ∪
      bundle (doubleRoundRobinAllocation order v chores goods) 0,
    bundleValue v 1 ((bundle (doubleRoundRobinAllocation order v chores goods) 0).erase o) ≤
      bundleValue v 1 ((bundle (doubleRoundRobinAllocation order v chores goods) 1).erase o) :=
  ef1_doubleRoundRobinAllocation run 1 0 (by rw [bundle_zero]; simp)

end Proposition3

section Pass

-- Agent `0` values the only item at `1`, agent `1` at `-1`.
private noncomputable def w (i : Fin 2) (_ : Fin 1) : ℝ := if i = 0 then 1 else -1

private theorem w_good : ∃ i, 0 < w i 0 := ⟨0, by norm_num [w]⟩

private def noChores : Fin (0 * 2) ≃ ({o : Fin 1 // ∀ i, w i o ≤ 0} ⊕ Fin 0) where
  toFun t := t.elim0
  invFun b := by
    rcases b with ⟨o, ho⟩ | d
    · exact absurd (ho 0) (by norm_num [w])
    · exact d.elim0
  left_inv t := t.elim0
  right_inv b := by
    rcases b with ⟨o, ho⟩ | d
    · exact absurd (ho 0) (by norm_num [w])
    · exact d.elim0

-- In the second phase agent `1` picks first and passes; then agent `0` takes the item.
private def passGoods : Fin 2 ≃ ({o : Fin 1 // ∃ i, 0 < w i o} ⊕ Fin 1) where
  toFun t := if t = 0 then Sum.inr 0 else Sum.inl ⟨0, w_good⟩
  invFun := Sum.elim (fun _ => 1) fun _ => 0
  left_inv t := by
    fin_cases t <;> rfl
  right_inv b := by
    rcases b with ⟨o, ho⟩ | d
    · obtain rfl : o = 0 := Subsingleton.elim _ _
      rfl
    · fin_cases d
      rfl

-- Agent `1` taking the item would not be a run: it values the item negatively.
private def noPassGoods : Fin 2 ≃ ({o : Fin 1 // ∃ i, 0 < w i o} ⊕ Fin 1) where
  toFun t := if t = 0 then Sum.inl ⟨0, w_good⟩ else Sum.inr 0
  invFun := Sum.elim (fun _ => 0) fun _ => 1
  left_inv t := by
    fin_cases t <;> rfl
  right_inv b := by
    rcases b with ⟨o, ho⟩ | d
    · obtain rfl : o = 0 := Subsingleton.elim _ _
      rfl
    · fin_cases d
      rfl

private theorem passRun : IsDoubleRoundRobinRun (Equiv.refl (Fin 2)) w noChores passGoods := by
  refine ⟨fun t => t.elim0, ?_, ?_⟩
  · intro t u h
    fin_cases t <;> fin_cases u <;> norm_num [w, passGoods, Fin.ofNat, Fin.rev] at *
  · intro t o ho
    fin_cases t
    · simp [passGoods] at ho
    · obtain ⟨o, -⟩ := o
      obtain rfl : o = 0 := Subsingleton.elim _ _
      norm_num [w, Fin.ofNat, Fin.rev]

example : ¬ IsDoubleRoundRobinRun (Equiv.refl (Fin 2)) w noChores noPassGoods := by
  rintro ⟨-, -, h⟩
  have := h 0 ⟨0, w_good⟩ (by simp [noPassGoods])
  norm_num [w, Fin.ofNat, Fin.rev] at this

-- Agent `0` receives the item, and the allocation is EF1.
example : doubleRoundRobinAllocation (Equiv.refl (Fin 2)) w noChores passGoods 0 = 0 := by
  unfold doubleRoundRobinAllocation
  split_ifs with h
  · norm_num [w] at h
  · rfl

example (i j : Fin 2)
    (hne : (bundle (doubleRoundRobinAllocation (Equiv.refl (Fin 2)) w noChores passGoods) i ∪
      bundle (doubleRoundRobinAllocation (Equiv.refl (Fin 2)) w noChores passGoods) j).Nonempty) :
    ∃ o ∈ bundle (doubleRoundRobinAllocation (Equiv.refl (Fin 2)) w noChores passGoods) i ∪
        bundle (doubleRoundRobinAllocation (Equiv.refl (Fin 2)) w noChores passGoods) j,
      bundleValue w i
          ((bundle (doubleRoundRobinAllocation (Equiv.refl (Fin 2)) w noChores passGoods) j).erase
            o) ≤
        bundleValue w i
          ((bundle (doubleRoundRobinAllocation (Equiv.refl (Fin 2)) w noChores passGoods) i).erase
            o) :=
  ef1_doubleRoundRobinAllocation passRun i j hne

end Pass

-- Every instance has a run, so an allocation that is EF1 for goods and chores exists.
example {ι γ : Type*} [Fintype γ] [DecidableEq γ] [DecidableEq ι] {n : ℕ} [NeZero n]
    (order : Fin n ≃ ι) (v : ι → γ → ℝ) :
    ∃ A : γ → ι, ∀ i j : ι, (bundle A i ∪ bundle A j).Nonempty →
      ∃ o ∈ bundle A i ∪ bundle A j,
        bundleValue v i ((bundle A j).erase o) ≤ bundleValue v i ((bundle A i).erase o) := by
  obtain ⟨a, k, T, D, chores, goods, -, h⟩ := exists_isDoubleRoundRobinRun order v
  exact ⟨_, ef1_doubleRoundRobinAllocation h⟩

end MathlibExtTest.GameTheory.FairDivision.DoubleRoundRobin
