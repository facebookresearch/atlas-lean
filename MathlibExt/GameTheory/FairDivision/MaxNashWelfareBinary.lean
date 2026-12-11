/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BinaryAdditiveValuations
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfare
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfareEF1
public import Mathlib.Order.PiLex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum Nash welfare with binary valuations

With binary additive valuations, maximum Nash welfare with lexicographic tie-breaking in a fixed
order of the agents, allocating only the goods that some agent values, is well defined,
envy-free up to one good, Pareto optimal and group strategyproof
(`maxNashWelfareTie_fair_groupStrategyproof`).

## Main results

* `maxNashWelfareTie_fair_groupStrategyproof`: the theorem.

## Implementation notes

* The rule's allocations are maps from the goods that some agent values at one (`valuedGoods`) to
  the agents, so the goods that no agent values stay unallocated, as in the source; the values
  are those of the profile on these goods (`onGoods`), so `IsMaxNashWelfare`, `IsEF1` and
  `IsParetoOptimal` apply to them. `IsMaxNashWelfareTie v A` says that `A` is a maximum Nash
  welfare allocation whose value vector is greatest in `Lex (ι → ℝ)` among those of all maximum
  Nash welfare allocations.
* The source's Theorem 5 (Appendix B, in the numbering of arXiv:2007.06073v2, the version read)
  shows why the goods that no agent values stay unallocated: no deterministic rule can always
  return a maximum Nash welfare allocation, always allocate all goods and be strategyproof,
  already for two agents and six goods, since an agent can gain by hiding that it values some
  goods.
* With binary valuations, a maximum Nash welfare allocation of the valued goods gives every good to
  an agent who values it (`heldByLikers_of_isMaxNashWelfare`), so an agent's value is the number
  of its goods. In the graph of such an allocation, `i → j` when `i` values a good of `j`
  (`LikesBundle`). Passing goods back along a path from `i` to `j` (`exists_passBack`, along a
  shortest path, so that no agent of the path occurs twice) gives `i` one more good and `j` one
  fewer. Hence no agent reachable from `k` has two goods more than `k`
  (`card_le_card_add_one_of_reflTransGen`), and a path from `k` to an agent `j > k` with one more
  good than `k` would give a maximum Nash welfare allocation with a lexicographically greater value
  vector (`exists_lex_improvement`, with `isMaxNashWelfare_of_value_swap`).
* Group strategyproofness (`exists_not_lt_of_isMaxNashWelfareTie`) follows the source's proof:
  take `i` in the coalition with the fewest goods under the truthful output, first in the order
  among those; let `S` be the agents reachable from `i` and from the agents with fewer goods than
  `i`, and `R` those agents of `S` from which a coalition member is reachable in the graph of the
  output for the reports. Counting goods shows that some agent of `R` outside the coalition has
  fewer goods under the reports; passing goods back to it from a coalition member then gives a
  maximum Nash welfare allocation for the reports with a lexicographically greater value vector.

Public helpers: `HeldByLikers`, `LikesBundle`, `card_bundle_update` and its three corollaries,
`value_eq_card_of_heldByLikers`, `heldByLikers_of_isMaxNashWelfare`, `exists_passBack`,
`card_le_card_add_one_of_reflTransGen`, `isMaxNashWelfare_of_value_swap`,
`exists_lex_improvement`, `valuedGoods`, `onGoods`, `mem_valuedGoods`, `isBinary_onGoods`,
`IsMaxNashWelfareTie`, `exists_isMaxNashWelfareTie`, `heldByLikers_of_isMaxNashWelfareTie` and
`exists_not_lt_of_isMaxNashWelfareTie`.

## References

* D. Halpern, A. D. Procaccia, A. Psomas and N. Shah, *Fair division with binary valuations: one
  rule to rule them all*, Web and Internet Economics (WINE 2020), Lecture Notes in Computer
  Science, Springer, 2020, 370–383.
* I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang, *The unreasonable
  fairness of maximum Nash welfare*, ACM Transactions on Economics and Computation 7(3), 2019,
  article 12.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

open Finset

/-! ### Allocations whose goods are held by agents who like them -/

section Generic

variable {ι δ : Type*} [DecidableEq ι] [Fintype δ]

-- Every good is held by an agent who values it at one.
def HeldByLikers (w : ι → δ → ℝ) (A : δ → ι) : Prop :=
  ∀ g, w (A g) g = 1

-- The edge `i → j` of the graph of `A`: agent `i` values at one a good of agent `j`'s bundle.
def LikesBundle (w : ι → δ → ℝ) (A : δ → ι) (i j : ι) : Prop :=
  ∃ g, A g = j ∧ w i g = 1

-- Moving one good changes the bundle sizes by one.
theorem card_bundle_update [DecidableEq δ] (A : δ → ι) (g : δ) (m t : ι) :
    (bundle (Function.update A g m) t).card + (if A g = t then 1 else 0) =
      (bundle A t).card + (if m = t then 1 else 0) := by
  classical
  have hsplit : ∀ B : δ → ι, (bundle B t).card =
      ((univ.erase g).filter (fun x => B x = t)).card + (if B g = t then 1 else 0) := by
    intro B
    unfold bundle
    rw [← Finset.insert_erase (Finset.mem_univ g), Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
      congr 2
      ext x
      simp
    · rw [add_zero]
      congr 1
      ext x
      simp
  have hrest : (univ.erase g).filter (fun x => Function.update A g m x = t) =
      (univ.erase g).filter (fun x => A x = t) := by
    refine Finset.filter_congr fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hsplit (Function.update A g m), hsplit A, hrest, Function.update_self]
  omega

-- The agent receiving a good gains one good.
theorem card_bundle_update_self [DecidableEq δ] (A : δ → ι) {g : δ} {m : ι}
    (h : A g ≠ m) : (bundle (Function.update A g m) m).card = (bundle A m).card + 1 := by
  have := card_bundle_update A g m m
  simp only [h, ↓reduceIte] at this
  omega

-- The agent giving a good loses one good.
theorem card_bundle_update_owner [DecidableEq δ] (A : δ → ι) {g : δ} {m : ι}
    (h : A g ≠ m) : (bundle (Function.update A g m) (A g)).card + 1 = (bundle A (A g)).card := by
  have := card_bundle_update A g m (A g)
  simp only [Ne.symm h, ↓reduceIte] at this
  omega

-- The other agents keep their numbers of goods.
theorem card_bundle_update_of_ne [DecidableEq δ] (A : δ → ι) {g : δ} {m t : ι}
    (hm : t ≠ m) (hg : t ≠ A g) :
    (bundle (Function.update A g m) t).card = (bundle A t).card := by
  have := card_bundle_update A g m t
  simp only [Ne.symm hm, Ne.symm hg, ↓reduceIte] at this
  omega

-- With binary values, the value of a bundle held by likers is its size.
theorem value_eq_card_of_heldByLikers {w : ι → δ → ℝ} {A : δ → ι} (hA : HeldByLikers w A)
    (t : ι) : value w A t = ((bundle A t).card : ℝ) := by
  unfold value bundleValue
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hgt : A g = t := by simpa [bundle] using hg
  rw [← hgt, hA g, Nat.cast_one]

-- With binary values, if every good is liked by some agent, a maximum Nash welfare allocation
-- gives every good to an agent who likes it.
theorem heldByLikers_of_isMaxNashWelfare [Fintype ι] {w : ι → δ → ℝ} (hw : IsBinary w)
    (hval : ∀ g, ∃ i, w i g = 1) {A : δ → ι} (hA : IsMaxNashWelfare w A) : HeldByLikers w A := by
  classical
  intro g
  rcases hw (A g) g with h0 | h1
  · exfalso
    obtain ⟨i, hi⟩ := hval g
    have hne : A g ≠ i := fun h => by rw [h] at h0; rw [h0] at hi; norm_num at hi
    have hnn : ∀ j g, 0 ≤ w j g := fun j g => by rcases hw j g with h | h <;> simp [h]
    apply isParetoOptimal_of_isMaxNashWelfare w hnn hA
    refine ⟨Function.update A g i, fun j => ?_, i, ?_⟩
    · -- no agent loses
      unfold value bundleValue
      by_cases hj : j = i
      · subst hj
        rw [show bundle (Function.update A g j) j = insert g (bundle A j) from
          bundle_transfer_self A hne, Finset.sum_insert (by simp [bundle, hne])]
        linarith [hnn j g]
      · by_cases hjg : j = A g
        · subst hjg
          rw [show bundle (Function.update A g i) (A g) = (bundle A (A g)).erase g from
            bundle_transfer_owner A hne, ← Finset.sum_erase_add _ _
              (show g ∈ bundle A (A g) by simp [bundle]), h0, add_zero]
        · have : bundle (Function.update A g i) j = bundle A j := by
            ext x
            by_cases hx : x = g
            · subst hx
              simp [bundle, Function.update_self, Ne.symm hj, Ne.symm hjg]
            · simp [bundle, Function.update_of_ne hx]
          rw [this]
    · -- agent `i` gains
      unfold value bundleValue
      rw [show bundle (Function.update A g i) i = insert g (bundle A i) from
        bundle_transfer_self A hne, Finset.sum_insert (by simp [bundle, hne]), hi]
      linarith
  · exact h1

end Generic

/-! ### Passing goods back along a path -/

section Paths

variable {ι : Type*}

-- Paths of exactly `n` steps in a relation.
private def PathLen (R : ι → ι → Prop) : ℕ → ι → ι → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ m, PathLen R n i m ∧ R m j

-- A reflexive-transitive path has some length.
private theorem exists_pathLen_of_reflTransGen {R : ι → ι → Prop} {i j : ι}
    (h : Relation.ReflTransGen R i j) : ∃ n, PathLen R n i j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hmj ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hn, hmj⟩

variable {δ : Type*} [DecidableEq ι] [Fintype δ]

-- Passing goods back along a shortest path of `n + 1` steps from `i` to `j`: each agent of the
-- path takes from the next one a good it likes. Agent `i` gains a good, agent `j` loses one, the
-- others keep their numbers of goods, and only agents within `n + 1` steps of `i` are involved.
private theorem passBack_aux {w : ι → δ → ℝ} (n : ℕ) :
    ∀ (A : δ → ι) (i j : ι), HeldByLikers w A → PathLen (LikesBundle w A) (n + 1) i j →
      (∀ k < n + 1, ¬ PathLen (LikesBundle w A) k i j) →
      ∃ A' : δ → ι, HeldByLikers w A' ∧
        (bundle A' i).card = (bundle A i).card + 1 ∧
        (bundle A' j).card + 1 = (bundle A j).card ∧
        (∀ t, t ≠ i → t ≠ j → (bundle A' t).card = (bundle A t).card) ∧
        ∀ g, A' g ≠ A g → (∃ k ≤ n + 1, PathLen (LikesBundle w A) k i (A g)) ∧
          ∃ k ≤ n + 1, PathLen (LikesBundle w A) k i (A' g) := by
  classical
  induction n with
  | zero =>
    intro A i j hA hpath hmin
    obtain ⟨m, hm, g₀, hg₀, hlike⟩ := hpath
    have hmi : i = m := hm
    subst hmi
    have hij : i ≠ j := fun h => hmin 0 (by omega) h
    refine ⟨Function.update A g₀ i, fun g => ?_, ?_, ?_, ?_, fun g hg => ?_⟩
    · by_cases hg : g = g₀
      · subst hg
        rw [Function.update_self]
        exact hlike
      · rw [Function.update_of_ne hg]
        exact hA g
    · exact card_bundle_update_self A (by rw [hg₀]; exact Ne.symm hij)
    · have := card_bundle_update_owner A (g := g₀) (m := i) (by rw [hg₀]; exact Ne.symm hij)
      rwa [hg₀] at this
    · intro t hti htj
      exact card_bundle_update_of_ne A hti (by rw [hg₀]; exact htj)
    · have hgg : g = g₀ := by
        by_contra hne
        exact hg (Function.update_of_ne hne _ _)
      subst hgg
      rw [Function.update_self, hg₀]
      exact ⟨⟨1, le_refl _, i, rfl, g, hg₀, hlike⟩, 0, Nat.zero_le _, rfl⟩
  | succ n ih =>
    intro A i j hA hpath hmin
    obtain ⟨m, hm, g₀, hg₀, hlike⟩ := hpath
    have hminm : ∀ k < n + 1, ¬ PathLen (LikesBundle w A) k i m := fun k hk hk' =>
      hmin (k + 1) (by omega) ⟨m, hk', g₀, hg₀, hlike⟩
    obtain ⟨A₁, hA₁, hi₁, hm₁, hrest₁, hmoved₁⟩ := ih A i m hA hm hminm
    have hjfar : ∀ k ≤ n + 1, ¬ PathLen (LikesBundle w A) k i j := fun k hk =>
      hmin k (by omega)
    have hij : i ≠ j := fun h => hmin 0 (by omega) h
    have hmj : m ≠ j := fun h => hmin (n + 1) (by omega) (h ▸ hm)
    have hmi : i ≠ m := fun h => hmin 1 (by omega) ⟨i, rfl, g₀, hg₀, by rw [h]; exact hlike⟩
    have hg₀₁ : A₁ g₀ = j := by
      by_contra hne
      obtain ⟨⟨k, hk, hpk⟩, -⟩ := hmoved₁ g₀ (by rw [hg₀]; exact hne)
      rw [hg₀] at hpk
      exact hjfar k hk hpk
    refine ⟨Function.update A₁ g₀ m, fun g => ?_, ?_, ?_, ?_, fun g hg => ?_⟩
    · by_cases hg : g = g₀
      · subst hg
        rw [Function.update_self]
        exact hlike
      · rw [Function.update_of_ne hg]
        exact hA₁ g
    · rw [card_bundle_update_of_ne A₁ hmi (by rw [hg₀₁]; exact hij)]
      exact hi₁
    · have := card_bundle_update_owner A₁ (g := g₀) (m := m) (by rw [hg₀₁]; exact Ne.symm hmj)
      rw [hg₀₁] at this
      have h2 := hrest₁ j (Ne.symm hij) (Ne.symm hmj)
      omega
    · intro t hti htj
      by_cases htm : t = m
      · subst htm
        rw [card_bundle_update_self A₁ (by rw [hg₀₁]; exact Ne.symm hmj)]
        omega
      · rw [card_bundle_update_of_ne A₁ htm (by rw [hg₀₁]; exact htj)]
        exact hrest₁ t hti htm
    · by_cases hgg : g = g₀
      · subst hgg
        rw [Function.update_self, hg₀]
        exact ⟨⟨n + 2, le_refl _, m, hm, g, hg₀, hlike⟩, n + 1, by omega, hm⟩
      · rw [Function.update_of_ne hgg] at hg ⊢
        obtain ⟨⟨k, hk, hpk⟩, k', hk', hpk'⟩ := hmoved₁ g hg
        exact ⟨⟨k, by omega, hpk⟩, k', by omega, hpk'⟩

-- **Passing back along a path** (Lemma 4 of Halpern, Procaccia, Psomas and Shah): if every good
-- is held by an agent who likes it and `j ≠ i` is reachable from `i` in the graph of `A`, some
-- allocation in which every good is held by an agent who likes it gives `i` one more good and
-- `j` one fewer, and every other agent as many goods as `A`.
theorem exists_passBack {w : ι → δ → ℝ} {A : δ → ι} (hA : HeldByLikers w A) {i j : ι}
    (hij : Relation.ReflTransGen (LikesBundle w A) i j) (hne : i ≠ j) :
    ∃ A' : δ → ι, HeldByLikers w A' ∧
      (bundle A' i).card = (bundle A i).card + 1 ∧
      (bundle A' j).card + 1 = (bundle A j).card ∧
      ∀ t, t ≠ i → t ≠ j → (bundle A' t).card = (bundle A t).card := by
  classical
  have hex := exists_pathLen_of_reflTransGen hij
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact hne this
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hpath := Nat.find_spec hex
  rw [hn] at hpath
  obtain ⟨A', h1, h2, h3, h4, -⟩ := passBack_aux n A i j hA hpath fun k hk hk' =>
    Nat.find_min hex (by omega) hk'
  exact ⟨A', h1, h2, h3, h4⟩

end Paths

/-! ### Maximum Nash welfare allocations along paths -/

section Nash

variable {ι δ : Type*} [Fintype ι] [DecidableEq ι] [Fintype δ]

-- In a maximum Nash welfare allocation whose goods are held by likers, no agent reachable from
-- `k` has two goods more than `k` (the easy half of Lemma 5 of Halpern, Procaccia, Psomas and
-- Shah).
theorem card_le_card_add_one_of_reflTransGen {w : ι → δ → ℝ} {A : δ → ι}
    (hA : IsMaxNashWelfare w A) (hH : HeldByLikers w A) {k j : ι}
    (hkj : Relation.ReflTransGen (LikesBundle w A) k j) :
    (bundle A j).card ≤ (bundle A k).card + 1 := by
  classical
  by_contra hgap
  push Not at hgap
  have hkj' : k ≠ j := fun h => by rw [h] at hgap; omega
  obtain ⟨A', hH', hk', hj', hrest'⟩ := exists_passBack hH hkj hkj'
  have hval : ∀ t, value w A t = ((bundle A t).card : ℝ) := value_eq_card_of_heldByLikers hH
  have hval' : ∀ t, value w A' t = ((bundle A' t).card : ℝ) := value_eq_card_of_heldByLikers hH'
  have hpos : ∀ (B : δ → ι), (∀ t, value w B t = ((bundle B t).card : ℝ)) →
      positiveAgents w B = univ.filter (fun t => 0 < (bundle B t).card) := by
    intro B hB
    ext t
    rw [mem_positiveAgents, hB t, Finset.mem_filter, Nat.cast_pos]
    simp
  have hmemP : ∀ (B : δ → ι), (∀ t, value w B t = ((bundle B t).card : ℝ)) → ∀ t,
      t ∈ positiveAgents w B ↔ 0 < (bundle B t).card := by
    intro B hB t
    rw [hpos B hB, Finset.mem_filter]
    simp
  have hk'r : ((bundle A' k).card : ℝ) = (bundle A k).card + 1 := by exact_mod_cast hk'
  have hj'r : ((bundle A' j).card : ℝ) + 1 = (bundle A j).card := by exact_mod_cast hj'
  have hgapr : ((bundle A k).card : ℝ) + 1 < (bundle A j).card := by exact_mod_cast hgap
  rcases Nat.eq_zero_or_pos (bundle A k).card with hk0 | hk0
  · -- agent `k` had nothing: one more agent with positive value
    have hset : positiveAgents w A' = insert k (positiveAgents w A) := by
      ext t
      rw [hmemP A' hval', Finset.mem_insert, hmemP A hval]
      by_cases htk : t = k
      · rw [htk]
        exact iff_of_true (by omega) (Or.inl rfl)
      · by_cases htj : t = j
        · rw [htj]
          exact iff_of_true (by omega) (Or.inr (by omega))
        · rw [hrest' t htk htj]
          exact ⟨Or.inr, fun h => h.resolve_left htk⟩
    have hknot : k ∉ positiveAgents w A := by
      rw [hmemP A hval]
      omega
    have := (hA A').1
    rw [hset, Finset.card_insert_of_notMem hknot] at this
    omega
  · -- the same agents, and a larger product
    have hset : positiveAgents w A' = positiveAgents w A := by
      ext t
      rw [hmemP A' hval', hmemP A hval]
      by_cases htk : t = k
      · rw [htk]
        exact iff_of_true (by omega) hk0
      · by_cases htj : t = j
        · rw [htj]
          exact iff_of_true (by omega) (by omega)
        · rw [hrest' t htk htj]
    set P := positiveAgents w A with hP
    have hkP : k ∈ P := by rw [hP, hmemP A hval]; exact hk0
    have hjP : j ∈ P := by rw [hP, hmemP A hval]; omega
    have hjP' : j ∈ P.erase k := Finset.mem_erase.2 ⟨Ne.symm hkj', hjP⟩
    have hsplit : ∀ f : ι → ℝ, ∏ t ∈ P, f t = f k * (f j * ∏ t ∈ (P.erase k).erase j, f t) :=
      fun f => by rw [Finset.mul_prod_erase _ _ hjP', Finset.mul_prod_erase _ _ hkP]
    have hrestprod : ∏ t ∈ (P.erase k).erase j, value w A' t =
        ∏ t ∈ (P.erase k).erase j, value w A t := by
      refine Finset.prod_congr rfl fun t ht => ?_
      have htj := Finset.ne_of_mem_erase ht
      have htk := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      rw [hval', hval, hrest' t htk htj]
    have hQpos : 0 < ∏ t ∈ (P.erase k).erase j, value w A t := by
      refine Finset.prod_pos fun t ht => ?_
      have := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
      rw [hP, mem_positiveAgents] at this
      exact this
    have hkr : (0 : ℝ) < (bundle A k).card := by exact_mod_cast hk0
    have key : ((bundle A k).card : ℝ) * (bundle A j).card <
        ((bundle A' k).card : ℝ) * (bundle A' j).card := by
      rw [hk'r]
      nlinarith
    have hW : positiveWelfare w A < positiveWelfare w A' := by
      unfold positiveWelfare
      rw [hset, ← hP, hsplit, hsplit (fun t => value w A' t), hrestprod, hval, hval, hval',
        hval', ← mul_assoc, ← mul_assoc]
      exact mul_lt_mul_of_pos_right key hQpos
    have := (hA A').2 (by rw [hset])
    linarith

-- Two allocations whose values differ by exchanging those of two agents have the same numbers of
-- positive agents and the same products, so one is of maximum Nash welfare if the other is.
theorem isMaxNashWelfare_of_value_swap {w : ι → δ → ℝ} {A A' : δ → ι}
    (hA : IsMaxNashWelfare w A) (a b : ι)
    (h : ∀ t, value w A' t = value w A (Equiv.swap a b t)) : IsMaxNashWelfare w A' := by
  classical
  have hmem : ∀ t, t ∈ positiveAgents w A' ↔ Equiv.swap a b t ∈ positiveAgents w A := by
    intro t
    rw [mem_positiveAgents, mem_positiveAgents, h]
  have hcard : (positiveAgents w A').card = (positiveAgents w A).card := by
    refine Finset.card_bij' (fun t _ => Equiv.swap a b t) (fun t _ => Equiv.swap a b t)
      (fun t ht => (hmem t).1 ht) (fun t ht => ?_) (fun t _ => Equiv.swap_apply_self _ _ _)
      (fun t _ => Equiv.swap_apply_self _ _ _)
    rw [hmem, Equiv.swap_apply_self]
    exact ht
  have hwel : positiveWelfare w A' = positiveWelfare w A := by
    unfold positiveWelfare
    refine Finset.prod_bij' (fun t _ => Equiv.swap a b t) (fun t _ => Equiv.swap a b t)
      (fun t ht => (hmem t).1 ht) (fun t ht => ?_) (fun t _ => Equiv.swap_apply_self _ _ _)
      (fun t _ => Equiv.swap_apply_self _ _ _) (fun t _ => h t)
    rw [hmem, Equiv.swap_apply_self]
    exact ht
  intro B
  rw [hcard, hwel]
  exact hA B

omit [Fintype ι] [DecidableEq ι] in
-- A vector is lexicographically below another if they agree before some index where it is
-- smaller.
private theorem toLex_lt_of_eq_of_lt [LinearOrder ι] {x y : ι → ℝ} (a : ι)
    (h₁ : ∀ t < a, x t = y t) (h₂ : x a < y a) : toLex x < toLex y :=
  ⟨a, h₁, h₂⟩

-- In a maximum Nash welfare allocation whose goods are held by likers, a path from `k` to an
-- agent `j > k` with one more good than `k` gives, by passing goods back, a maximum Nash
-- welfare allocation with a lexicographically greater value vector.
theorem exists_lex_improvement [LinearOrder ι] {w : ι → δ → ℝ} {A : δ → ι}
    (hA : IsMaxNashWelfare w A) (hH : HeldByLikers w A) {k j : ι}
    (hkj : Relation.ReflTransGen (LikesBundle w A) k j) (hlt : k < j)
    (hcard : (bundle A j).card = (bundle A k).card + 1) :
    ∃ A'' : δ → ι, IsMaxNashWelfare w A'' ∧
      toLex (fun t => value w A t) < toLex (fun t => value w A'' t) := by
  classical
  obtain ⟨A'', hH'', hk'', hj'', hrest''⟩ := exists_passBack hH hkj (ne_of_lt hlt)
  have hval : ∀ t, value w A t = ((bundle A t).card : ℝ) := value_eq_card_of_heldByLikers hH
  have hval'' : ∀ t, value w A'' t = ((bundle A'' t).card : ℝ) :=
    value_eq_card_of_heldByLikers hH''
  refine ⟨A'', isMaxNashWelfare_of_value_swap hA k j fun t => ?_, ?_⟩
  · rw [hval'', hval]
    by_cases htk : t = k
    · subst htk
      rw [Equiv.swap_apply_left, hk'', hcard]
    · by_cases htj : t = j
      · subst htj
        rw [Equiv.swap_apply_right]
        congr 1
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne htk htj, hrest'' t htk htj]
  · refine toLex_lt_of_eq_of_lt k (fun t ht => ?_) ?_
    · rw [hval, hval'', hrest'' t (ne_of_lt ht) (ne_of_lt (ht.trans hlt))]
    · rw [hval, hval'', hk'']
      push_cast
      linarith

end Nash

/-! ### The rule -/

section Rule

variable {ι γ : Type*} [Fintype ι] [Fintype γ]

-- The goods that some agent values at one.
noncomputable def valuedGoods (v : ι → γ → ℝ) : Finset γ :=
  univ.filter fun g => ∃ i, v i g = 1

-- The profile `w` on a set `S` of goods.
def onGoods (w : ι → γ → ℝ) (S : Finset γ) : ι → S → ℝ :=
  fun i g => w i g

-- Membership in the valued goods.
theorem mem_valuedGoods {v : ι → γ → ℝ} {g : γ} : g ∈ valuedGoods v ↔ ∃ i, v i g = 1 := by
  simp [valuedGoods]

omit [Fintype ι] [Fintype γ] in
-- The binary profile on a set of goods is binary.
theorem isBinary_onGoods {w : ι → γ → ℝ} (hw : IsBinary w) (S : Finset γ) :
    IsBinary (onGoods w S) :=
  fun i g => hw i g

-- The outputs of maximum Nash welfare with lexicographic tie-breaking on the profile `v`: the
-- allocations of the goods that some agent values at one, the others staying unallocated, that
-- are of maximum Nash welfare and whose value vector is lexicographically greatest, in the order
-- of the agents, among those of the maximum Nash welfare allocations.
def IsMaxNashWelfareTie [LinearOrder ι] (v : ι → γ → ℝ) (A : valuedGoods v → ι) : Prop :=
  IsMaxNashWelfare (onGoods v (valuedGoods v)) A ∧
    ∀ B : valuedGoods v → ι, IsMaxNashWelfare (onGoods v (valuedGoods v)) B →
      toLex (fun t => value (onGoods v (valuedGoods v)) B t) ≤
        toLex (fun t => value (onGoods v (valuedGoods v)) A t)

-- The rule is well defined.
theorem exists_isMaxNashWelfareTie [LinearOrder ι] [Nonempty ι] (v : ι → γ → ℝ) :
    ∃ A, IsMaxNashWelfareTie v A := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_isMaxNashWelfare (onGoods v (valuedGoods v))
  obtain ⟨A, hAS, hmax⟩ := Finset.exists_max_image
    (univ.filter fun B : valuedGoods v → ι => IsMaxNashWelfare (onGoods v (valuedGoods v)) B)
    (fun B => toLex (fun t => value (onGoods v (valuedGoods v)) B t))
    ⟨A₀, by simpa using hA₀⟩
  exact ⟨A, (Finset.mem_filter.1 hAS).2, fun B hB => hmax B (by simpa using hB)⟩

-- In an output, every good is held by an agent who values it at one.
theorem heldByLikers_of_isMaxNashWelfareTie [LinearOrder ι] {v : ι → γ → ℝ} (hv : IsBinary v)
    {A : valuedGoods v → ι} (hA : IsMaxNashWelfareTie v A) :
    HeldByLikers (onGoods v (valuedGoods v)) A :=
  heldByLikers_of_isMaxNashWelfare (isBinary_onGoods hv _)
    (fun g => (mem_valuedGoods (v := v) (g := g.1)).1 g.2) hA.1

end Rule

/-! ### Group strategyproofness -/

section GroupStrategyproof

variable {ι γ : Type*} [Fintype ι] [LinearOrder ι] [Fintype γ]

-- Group strategyproofness: if the agents of a nonempty coalition `C` report `v'` instead of their
-- true binary valuations `v`, the others reporting truthfully, then some member of `C` does not
-- strictly gain, in true value, from any output for `v'` over any output for `v`.
theorem exists_not_lt_of_isMaxNashWelfareTie {v v' : ι → γ → ℝ} (hv : IsBinary v)
    (hv' : IsBinary v') {C : Finset ι} (hC : C.Nonempty) (hvv' : ∀ k ∉ C, v' k = v k)
    {A : valuedGoods v → ι} {A' : valuedGoods v' → ι} (hA : IsMaxNashWelfareTie v A)
    (hA' : IsMaxNashWelfareTie v' A') :
    ∃ j ∈ C, value (onGoods v (valuedGoods v')) A' j ≤ value (onGoods v (valuedGoods v)) A j := by
  classical
  by_contra hcon
  push Not at hcon
  have hH := heldByLikers_of_isMaxNashWelfareTie hv hA
  have hH' := heldByLikers_of_isMaxNashWelfareTie hv' hA'
  have hvalA : ∀ t, value (onGoods v (valuedGoods v)) A t = ((bundle A t).card : ℝ) :=
    value_eq_card_of_heldByLikers hH
  -- the true values of the second output, as numbers of goods
  have hτval : ∀ t, value (onGoods v (valuedGoods v')) A' t =
      ((bundle A' t ∩ desiredGoods (onGoods v (valuedGoods v')) t).card : ℝ) :=
    ((binaryAdditiveValuations_iff (onGoods v (valuedGoods v'))).1
      (isBinary_onGoods hv _)).2.2.1 A'
  have hτset : ∀ t, bundle A' t ∩ desiredGoods (onGoods v (valuedGoods v')) t =
      (bundle A' t).filter (fun g : valuedGoods v' => v t g = 1) := by
    intro t
    ext g
    rw [Finset.mem_inter, Finset.mem_filter, desiredGoods, Finset.mem_filter]
    simp [onGoods]
  have hgain : ∀ j ∈ C, (bundle A j).card <
      ((bundle A' j).filter fun g : valuedGoods v' => v j g = 1).card := by
    intro j hj
    have := hcon j hj
    rw [hvalA, hτval, hτset] at this
    exact_mod_cast this
  have hτle : ∀ t,
      ((bundle A' t).filter fun g : valuedGoods v' => v t g = 1).card ≤ (bundle A' t).card :=
    fun t => Finset.card_filter_le _ _
  have hτeq : ∀ t ∉ C,
      (bundle A' t).filter (fun g : valuedGoods v' => v t g = 1) = bundle A' t := by
    intro t ht
    refine Finset.filter_true_of_mem fun g hg => ?_
    have hgt : A' g = t := by simpa [bundle] using hg
    have := hH' g
    rw [hgt] at this
    simpa [onGoods, hvv' t ht] using this
  -- the coalition member with the fewest goods, the first in the order among those
  obtain ⟨i, hiC, himin⟩ := C.exists_min_image (fun t => toLex ((bundle A t).card, t)) hC
  have hi : ∀ c ∈ C, (bundle A i).card < (bundle A c).card ∨
      ((bundle A i).card = (bundle A c).card ∧ i ≤ c) := fun c hc =>
    Prod.Lex.toLex_le_toLex.1 (himin c hc)
  -- the agents reachable from those with fewer goods than `i`, or from `i`
  set S : Finset ι := univ.filter fun s => ∃ k, ((bundle A k).card < (bundle A i).card ∨ k = i) ∧
    Relation.ReflTransGen (LikesBundle (onGoods v (valuedGoods v)) A) k s with hS
  have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, i, Or.inr rfl,
    Relation.ReflTransGen.refl⟩
  -- Lemma 6: the agents of `S` hold every good some agent of `S` likes
  have hclos : ∀ s ∈ S, ∀ g : valuedGoods v, v s g = 1 → A g ∈ S := by
    intro s hs g hg
    obtain ⟨k, hk, hks⟩ := (Finset.mem_filter.1 hs).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k, hk, hks.tail ⟨g, rfl, hg⟩⟩
  -- Lemma 7: no agent of `S` has two goods more than `i`, nor one more if it comes after `i`
  have h7 : ∀ j ∈ S, (bundle A j).card ≤ (bundle A i).card + 1 ∧
      (i ≤ j → (bundle A j).card ≤ (bundle A i).card) := by
    intro j hj
    obtain ⟨k, hk, hkj⟩ := (Finset.mem_filter.1 hj).2
    have hgap := card_le_card_add_one_of_reflTransGen hA.1 hH hkj
    have hki : (bundle A k).card ≤ (bundle A i).card := by
      rcases hk with hk | hk
      · exact hk.le
      · rw [hk]
    refine ⟨by omega, fun hij => ?_⟩
    by_contra hlt
    push Not at hlt
    rcases hk with hk | rfl
    · omega
    · have hne : k ≠ j := fun h => by rw [h] at hlt; omega
      obtain ⟨A'', hA'', hlex⟩ := exists_lex_improvement hA.1 hH hkj
        (lt_of_le_of_ne hij hne) (by omega)
      exact absurd (hA.2 A'' hA'') (not_le.2 hlex)
  -- the agents of `S` from which a coalition member is reachable in the graph of `A'`
  set R : Finset ι := S.filter fun t => ∃ c ∈ C,
    Relation.ReflTransGen (LikesBundle (onGoods v' (valuedGoods v')) A') t c with hR
  have hiR : i ∈ R := Finset.mem_filter.2 ⟨hiS, i, hiC, Relation.ReflTransGen.refl⟩
  -- Lemma 8: some agent of `R` outside the coalition has fewer goods under `A'` than under `A`
  have h8 : ∃ j ∈ R, j ∉ C ∧ (bundle A' j).card < (bundle A j).card := by
    by_contra h8
    push Not at h8
    have hRS : ∀ t ∈ R, t ∈ S := fun t ht => (Finset.mem_filter.1 ht).1
    set X : Finset γ := R.biUnion fun t =>
      ((bundle A' t).filter fun g : valuedGoods v' => ∃ s ∈ S, v s g = 1).map
        (Function.Embedding.subtype _) with hXdef
    set Y : Finset γ := R.biUnion fun t => (bundle A t).map (Function.Embedding.subtype _)
      with hYdef
    have hdisj : ∀ (T : Finset γ) (B : T → ι) (F : ι → Finset T),
        (∀ t, F t ⊆ bundle B t) →
        (R : Set ι).PairwiseDisjoint fun t => (F t).map (Function.Embedding.subtype _) := by
      intro T B F hF t _ t' _ htt'
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨b, hb, hab⟩ := Finset.mem_map.1 hx'
      have := (Function.Embedding.subtype _).injective hab
      subst this
      have h1 : B b = t := by simpa [bundle] using hF t ha
      have h2 : B b = t' := by simpa [bundle] using hF t' hb
      exact htt' (h1.symm.trans h2)
    have hY : Y.card = ∑ t ∈ R, (bundle A t).card := by
      rw [hYdef, Finset.card_biUnion]
      · simp
      · exact hdisj (valuedGoods v) A (fun t => bundle A t) (fun t => Finset.Subset.refl _)
    have hX : X.card = ∑ t ∈ R,
        ((bundle A' t).filter fun g : valuedGoods v' => ∃ s ∈ S, v s g = 1).card := by
      rw [hXdef, Finset.card_biUnion]
      · simp
      · exact hdisj (valuedGoods v') A' _ (fun t => Finset.filter_subset _ _)
    have hlt : Y.card < X.card := by
      rw [hX, hY]
      refine Finset.sum_lt_sum (fun t ht => ?_) ⟨i, hiR, ?_⟩
      · by_cases htC : t ∈ C
        · refine (hgain t htC).le.trans (Finset.card_le_card fun g hg => ?_)
          rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, t, hRS t ht, hg.2⟩
        · have hfil : (bundle A' t).filter
              (fun g : valuedGoods v' => ∃ s ∈ S, v s g = 1) = bundle A' t := by
            refine Finset.filter_true_of_mem fun g hg => ⟨t, hRS t ht, ?_⟩
            have hg2 : g ∈ (bundle A' t).filter (fun g : valuedGoods v' => v t g = 1) := by
              rw [hτeq t htC]
              exact hg
            exact (Finset.mem_filter.1 hg2).2
          rw [hfil]
          exact h8 t ht htC
      · refine (hgain i hiC).trans_le (Finset.card_le_card fun g hg => ?_)
        rw [Finset.mem_filter] at hg ⊢
        exact ⟨hg.1, i, hiS, hg.2⟩
    obtain ⟨x, hxX, hxY⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨t, htR, hxt⟩ := Finset.mem_biUnion.1 hxX
    obtain ⟨g', hg', rfl⟩ := Finset.mem_map.1 hxt
    rw [Finset.mem_filter] at hg'
    obtain ⟨hg't, s, hsS, hsg⟩ := hg'
    have hg'v : (g' : γ) ∈ valuedGoods v := mem_valuedGoods.2 ⟨s, hsg⟩
    set g : valuedGoods v := ⟨g', hg'v⟩ with hg
    have hkS : A g ∈ S := hclos s hsS g hsg
    have hkR : A g ∉ R := by
      intro hkR
      apply hxY
      exact Finset.mem_biUnion.2 ⟨A g, hkR, Finset.mem_map.2 ⟨g, by simp [bundle], rfl⟩⟩
    have hkC : A g ∉ C := fun hkC => hkR (Finset.mem_filter.2 ⟨hkS, A g, hkC,
      Relation.ReflTransGen.refl⟩)
    have hlike : v (A g) g' = 1 := hH g
    have hlike' : v' (A g) g' = 1 := by rw [hvv' _ hkC]; exact hlike
    have hedge : LikesBundle (onGoods v' (valuedGoods v')) A' (A g) t :=
      ⟨g', by simpa [bundle] using hg't, hlike'⟩
    obtain ⟨c, hcC, htc⟩ := (Finset.mem_filter.1 htR).2
    exact hkR (Finset.mem_filter.2 ⟨hkS, c, hcC, Relation.ReflTransGen.head hedge htc⟩)
  -- the final step
  obtain ⟨j, hjR, hjC, hju⟩ := h8
  obtain ⟨hjS, c, hcC, hjc⟩ := Finset.mem_filter.1 hjR
  have hgap' := card_le_card_add_one_of_reflTransGen hA'.1 hH' hjc
  have h7j := h7 j hjS
  have hgc := hgain c hcC
  have hτc := hτle c
  have hic := hi c hcC
  have hjc' : (bundle A' c).card = (bundle A' j).card + 1 := by omega
  have hci : (bundle A c).card = (bundle A i).card := by omega
  have hji : j < i := by
    by_contra h
    push Not at h
    have := h7j.2 h
    omega
  have hic' : i ≤ c := by
    rcases hic with h | h
    · omega
    · exact h.2
  obtain ⟨A'', hA'', hlex⟩ := exists_lex_improvement hA'.1 hH' hjc (lt_of_lt_of_le hji hic') hjc'
  exact absurd (hA'.2 A'' hA'') (not_le.2 hlex)

end GroupStrategyproof

/-! ### The theorem -/

/-- **Maximum Nash welfare with binary valuations is fair and group-strategyproof.** Let $N$ be a
nonempty finite set of agents with a fixed order, and $M$ a finite set of goods, and let agent $i$
value good $g$ at $v_i(g) \in \{0, 1\}$ (`IsBinary`) and a bundle additively. The rule allocates
the goods that some agent values at one, the others staying unallocated (`valuedGoods`), and
returns a maximum Nash welfare allocation of them, maximizing the number of agents with positive
value and then the product of the positive values (`IsMaxNashWelfare`), whose vector of values
$(v_i(A_i))_{i \in N}$ is lexicographically greatest, in the order of the agents, among those of
all maximum Nash welfare allocations (`IsMaxNashWelfareTie`). Then:

1. the rule is well defined: such an allocation exists;
2. every such allocation is envy-free up to one good (`IsEF1`) and Pareto optimal
   (`IsParetoOptimal`);
3. the rule is group strategyproof: let the agents of a nonempty coalition $C$ report binary
   valuations $v'$, the others reporting their true valuations $v$. For every allocation $A$
   that the rule may return for $v$ and every allocation $A'$ that it may return for $v'$, some
   agent $j \in C$ values $A'_j$ at most $v_j(A_j)$ under its true valuation $v_j$, so the members
   of $C$ cannot all strictly gain.

The coalition is required to be nonempty, which the source's definition of group
strategyproofness leaves implicit: for the empty coalition its condition would fail trivially.
The goods that no agent values stay unallocated, as in the source's rule.

Source: D. Halpern, A. D. Procaccia, A. Psomas and N. Shah, "Fair division with binary valuations:
one rule to rule them all", Web and Internet Economics (WINE 2020), Lecture Notes in Computer
Science, Springer, 2020, 370–383; numbering of arXiv:2007.06073v2 (the version read): Theorem 1,
its envy-freeness up to one good, Pareto optimality and group strategyproofness, for the rule of
Definition 8 with the group strategyproofness of Definition 7, and its proof (Lemmas 4–8), which
holds for every allocation satisfying Definition 8. As the source's proof of Theorem 1 recalls,
every maximum Nash welfare allocation is envy-free up to one good and Pareto optimal by
I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang, "The unreasonable
fairness of maximum Nash welfare", ACM Transactions on Economics and Computation 7(3) (2019),
article 12. -/
theorem maxNashWelfareTie_fair_groupStrategyproof {ι γ : Type*} [Fintype ι] [LinearOrder ι]
    [Nonempty ι] [Fintype γ] [DecidableEq γ] {v : ι → γ → ℝ} (hv : IsBinary v) :
    (∃ A, IsMaxNashWelfareTie v A) ∧
      (∀ A, IsMaxNashWelfareTie v A →
        IsEF1 (onGoods v (valuedGoods v)) A ∧ IsParetoOptimal (onGoods v (valuedGoods v)) A) ∧
      ∀ v' : ι → γ → ℝ, IsBinary v' → ∀ C : Finset ι, C.Nonempty → (∀ k ∉ C, v' k = v k) →
        ∀ (A : valuedGoods v → ι) (A' : valuedGoods v' → ι), IsMaxNashWelfareTie v A →
          IsMaxNashWelfareTie v' A' →
            ∃ j ∈ C, value (onGoods v (valuedGoods v')) A' j ≤
              value (onGoods v (valuedGoods v)) A j := by
  have hnn : ∀ i g, 0 ≤ onGoods v (valuedGoods v) i g := fun i g => by
    rcases hv i g with h | h <;> simp [onGoods, h]
  refine ⟨exists_isMaxNashWelfareTie v, fun A hA => ⟨isEF1_of_isMaxNashWelfare hnn hA.1,
    isParetoOptimal_of_isMaxNashWelfare _ hnn hA.1⟩, ?_⟩
  intro v' hv' C hC hvv' A A' hA hA'
  exact exists_not_lt_of_isMaxNashWelfareTie hv hv' hC hvv' hA hA'

end MathlibExt.GameTheory.FairDivision.Indivisible
