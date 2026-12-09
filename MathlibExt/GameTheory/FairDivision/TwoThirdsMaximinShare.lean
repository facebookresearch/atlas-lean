/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.MaximinShareValidReductions
public import MathlibExt.GameTheory.FairDivision.OrderedInstanceReduction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-thirds maximin share allocations always exist

With additive nonnegative valuations, every instance with `n` agents has a complete allocation that
gives every agent at least `2n / (3n - 1)` times its maximin share, and hence at least `2/3` of it
(`exists_alphaMMS_two_thirds`). The module also contains the α-MMS predicates
(`alphaMMSPredicates`).

## Main results

* `alphaMMSPredicates`: α-maximin-share and maximin-share allocations.
* `exists_alphaMMS_two_thirds`: the theorem.

## Implementation notes

The proof is by induction on the number `n` of agents, for the ratio `r_n = 2n / (3n - 1)`
(`mmsRatio`), which decreases with `n` (`mmsRatio_succ_le`). One agent receives every good. With
`n ≥ 2` agents, the instance is replaced by its ordered instance (`ordered_instance_reduction`), in
which every agent's values decrease along the goods `0, …, m - 1`. Then:

This is Garg and Taki's route (reductions, then bag filling from seeded bags), run at `r_n`.

* if some agent values the good `0`, or the pair of goods `n - 1` and `n`, at least `r_n` times its
  maximin share, it receives that bundle; the other agents' maximin shares for the other goods do
  not drop (`maximinShare_le_restrictedMaximinShare_and_alphaMMS`), and the induction hypothesis,
  with `r_{n - 1} ≥ r_n`, allocates the other goods (`exists_of_reduction`);
* otherwise every good is worth less than `r_n μ_i` to every agent `i`, and every good from `n` on
  less than `r_n μ_i / 2`. The `k`-th seed holds the goods `k` and `2n - 1 - k` (`seedBag`), worth
  less than `3 r_n μ_i / 2`, and the pool the goods from `2n` on (`bagPool`). Bag filling
  (`exists_bagFilling`) fills one seed at a time with goods of the pool until some agent values it
  at least `r_n μ_i`, and gives it to that agent; the others value it less than `3 r_n μ_i / 2`.
  An agent's value for all goods is at least `n μ_i = r_n μ_i + (n - 1) · 3 r_n μ_i / 2`
  (`card_mul_maximinShare_le_sum`, `mmsRatio_add_mul`), which is exactly what bag filling needs.

Public helpers: `maximinShare_nonneg`, `unionList` and its lemmas, `exists_bagFilling`, `mmsRatio`
and its lemmas, `exists_of_reduction`, `seedBag`, `bagPool` and their lemmas,
`exists_mmsRatio_ordered` and `exists_mmsRatio_aux`.

## References

* D. Kurokawa, A. D. Procaccia and J. Wang, *Fair enough: guaranteeing approximate maximin shares*,
  Journal of the ACM 65(2) (2018), Article 8.
* S. Barman and S. K. Krishnamurthy, *Approximation algorithms for maximin fair division*, ACM
  Transactions on Economics and Computation 8(1) (2020), 1–28.
* J. Garg and S. Taki, *An improved approximation algorithm for maximin shares*, Artificial
  Intelligence 300 (2021), 103547.
-/

@[expose] public section

universe u

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-! ### α-maximin-share allocations -/

/-- **α-maximin-share and maximin-share allocation predicates.** The first
predicate of the returned pair is α-MMS: valuations are nonnegative, `0 < α ≤ 1`,
and every agent receives value at least α times its maximin share. The second
predicate is MMS, the specialization of the first at `α = 1`.

Agents and goods are finite. The agent type is nonempty so that the minimum over
one bundle per agent is defined. The imported `bundleValue` sums individual good
values, and `maximinShare` maximizes the minimum bundle value over all partitions.
A total function `A : γ → ι` assigns every good to exactly one agent; empty
bundles and an empty goods type are permitted. The predicates are false outside
the domain of nonnegative valuations and, for α-MMS, outside `(0, 1]`.

Source: D. Kurokawa, A. D. Procaccia and J. Wang, *Fair Enough: Guaranteeing
Approximate Maximin Shares*, Journal of the ACM 65(2) (2018); EC 2016. -/
def alphaMMSPredicates {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] [DecidableEq ι] [Nonempty ι] (v : ι → γ → ℝ) :
    { P : (ℝ → (γ → ι) → Prop) × ((γ → ι) → Prop) //
      (∀ (α : ℝ) (A : γ → ι), P.1 α A ↔
        (∀ i g, 0 ≤ v i g) ∧ (0 < α ∧ α ≤ 1) ∧
          ∀ i, α * maximinShare v i ≤ value v A i) ∧
      (∀ (A : γ → ι), P.2 A ↔ P.1 1 A) } :=
  ⟨((fun α A => (∀ i g, 0 ≤ v i g) ∧ (0 < α ∧ α ≤ 1) ∧ ∀ i, α * maximinShare v i ≤ value v A i),
    fun A => (∀ i g, 0 ≤ v i g) ∧ (0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1) ∧
      ∀ i, 1 * maximinShare v i ≤ value v A i),
    fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

/-! ### Maximin shares -/

section Helpers

variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype γ] [DecidableEq γ]

-- With nonnegative values, an agent's maximin share is nonnegative.
theorem maximinShare_nonneg (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) (i : ι) :
    0 ≤ maximinShare v i := by
  have : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
  unfold maximinShare
  obtain ⟨A⟩ := this
  refine le_trans ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ A)))
  refine Finset.le_min' _ _ _ fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.sum_nonneg fun g _ => hv i g

-- An agent's maximin share is at most its proportional share: `n μ_i ≤ v_i(M)`.
private theorem card_mul_maximinShare_le_sum (v : ι → γ → ℝ) (i : ι) :
    (Fintype.card ι : ℝ) * maximinShare v i ≤ ∑ g, v i g := by
  have : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
  obtain ⟨A, -, hA⟩ := Finset.mem_image.mp (Finset.max'_mem
    (Finset.univ.image fun A : γ → ι =>
      (Finset.univ.image fun j : ι => bundleValue v i (bundle A j)).min'
        (Finset.image_nonempty.mpr Finset.univ_nonempty))
    (Finset.image_nonempty.mpr Finset.univ_nonempty))
  have hle : ∀ j, maximinShare v i ≤ bundleValue v i (bundle A j) := fun j => by
    unfold maximinShare
    rw [← hA]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  calc (Fintype.card ι : ℝ) * maximinShare v i = ∑ _j : ι, maximinShare v i := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ j, bundleValue v i (bundle A j) := Finset.sum_le_sum fun j _ => hle j
    _ = ∑ g, v i g := by
        unfold bundleValue bundle
        exact Finset.sum_fiberwise Finset.univ A (v i)

end Helpers

/-! ### Bag filling -/

section BagFilling

variable {ι γ : Type*} [DecidableEq ι] [DecidableEq γ]

-- The goods of a list of bundles.
def unionList (L : List (Finset γ)) : Finset γ :=
  L.foldr (· ∪ ·) ∅

omit [DecidableEq ι] in
-- The goods of a nonempty list of bundles.
theorem unionList_cons (S : Finset γ) (L : List (Finset γ)) :
    unionList (S :: L) = S ∪ unionList L := rfl

omit [DecidableEq ι] in
-- A set disjoint from every bundle of a list is disjoint from their goods.
theorem disjoint_unionList {S : Finset γ} :
    ∀ {L : List (Finset γ)}, (∀ T ∈ L, Disjoint S T) → Disjoint S (unionList L)
  | [], _ => by simp [unionList]
  | T :: L, h => by
    rw [unionList_cons, Finset.disjoint_union_right]
    exact ⟨h T (by simp), disjoint_unionList fun U hU => h U (by simp [hU])⟩

omit [DecidableEq ι] in
-- A good of the goods of a list of bundles lies in one of them.
theorem mem_unionList {g : γ} : ∀ {L : List (Finset γ)}, g ∈ unionList L ↔ ∃ S ∈ L, g ∈ S
  | [] => by simp [unionList]
  | T :: L => by
    rw [unionList_cons, Finset.mem_union, mem_unionList]
    simp

omit [DecidableEq ι] in
-- The value of the goods of pairwise disjoint bundles, each worth at most `c`, is at most
-- `c` times their number.
theorem bundleValue_unionList_le (w : γ → ℝ) (c : ℝ) :
    ∀ L : List (Finset γ), L.Pairwise Disjoint → (∀ S ∈ L, ∑ g ∈ S, w g ≤ c) →
      ∑ g ∈ unionList L, w g ≤ L.length * c
  | [], _, _ => by simp [unionList]
  | S :: L, hL, hc => by
    rw [List.pairwise_cons] at hL
    have hdisj : Disjoint S (unionList L) := disjoint_unionList hL.1
    rw [unionList_cons, Finset.sum_union hdisj, List.length_cons, Nat.cast_succ, add_mul,
      one_mul, add_comm]
    exact add_le_add (bundleValue_unionList_le w c L hL.2 fun T hT => hc T (by simp [hT]))
      (hc S (by simp))

-- **Bag filling.** Let the agents of a finite set `T` have thresholds `τ` and caps `c`, and let
-- the goods be split into `|T|` pairwise disjoint bundles, the list `L`, and a pool `P`. If every
-- agent values every bundle of `L` at most `c`, every good of the pool at most `c - τ`, and all
-- these goods at least `τ + (|T| - 1) c`, then the goods can be allocated to the agents of `T`
-- so that each receives a set of goods worth at least its threshold: fill the first bundle with
-- goods of the pool, one at a time, until some agent values it at least its threshold, give it
-- to that agent, and continue with the other agents and bundles.
theorem exists_bagFilling (w : ι → γ → ℝ) (hw : ∀ i g, 0 ≤ w i g) (τ c : ι → ℝ) :
    ∀ (L : List (Finset γ)) (P : Finset γ) (T : Finset ι), L.length = T.card → T.Nonempty →
      L.Pairwise Disjoint → (∀ S ∈ L, Disjoint S P) →
      (∀ i ∈ T, ∀ S ∈ L, ∑ g ∈ S, w i g ≤ c i) → (∀ i ∈ T, ∀ g ∈ P, w i g ≤ c i - τ i) →
      (∀ i ∈ T, τ i + ((T.card : ℝ) - 1) * c i ≤ ∑ g ∈ unionList L ∪ P, w i g) →
      ∃ A : γ → ι, (∀ g ∈ unionList L ∪ P, A g ∈ T) ∧
        ∀ i ∈ T, τ i ≤ ∑ g ∈ (unionList L ∪ P).filter (fun g => A g = i), w i g
  | [], _, T, hlen, hT, _, _, _, _, _ => by
    simp only [List.length_nil] at hlen
    exact absurd (Finset.card_pos.2 hT) (by omega)
  | S :: L, P, T, hlen, hT, hpair, hdisjP, hcap, hpool, hinv => by
    classical
    rw [List.length_cons] at hlen
    rw [List.pairwise_cons] at hpair
    have hSL : ∀ g ∈ S, g ∉ unionList L := fun g hg hg' =>
      Finset.disjoint_left.1 (disjoint_unionList hpair.1) hg hg'
    have hSP : ∀ g ∈ S, g ∉ P := fun g hg hg' =>
      Finset.disjoint_left.1 (hdisjP S (by simp)) hg hg'
    have hLP : ∀ g ∈ unionList L, g ∉ P := fun g hg hg' => by
      obtain ⟨S', hS', hgS'⟩ := mem_unionList.1 hg
      exact Finset.disjoint_left.1 (hdisjP S' (by simp [hS'])) hgS' hg'
    -- the value of the goods of the other bundles
    have hLle : ∀ i ∈ T, ∑ g ∈ unionList L, w i g ≤ L.length * c i := fun i hi =>
      bundleValue_unionList_le (w i) (c i) L hpair.2 fun S' hS' => hcap i hi S' (by simp [hS'])
    have hsplit : ∀ i, ∑ g ∈ unionList (S :: L) ∪ P, w i g =
        ∑ g ∈ S ∪ P, w i g + ∑ g ∈ unionList L, w i g := fun i => by
      have hset : unionList (S :: L) ∪ P = (S ∪ P) ∪ unionList L := by
        rw [unionList_cons]
        ext g
        simp only [Finset.mem_union]
        tauto
      rw [hset, Finset.sum_union]
      rw [Finset.disjoint_left]
      intro g hg hgL
      rcases Finset.mem_union.1 hg with hg | hg
      · exact hSL g hg hgL
      · exact hLP g hgL hg
    by_cases hLnil : L = []
    · -- one agent left: she receives every good
      subst hLnil
      obtain ⟨i₀, hi₀⟩ := hT
      have hTeq : T = {i₀} := by
        rw [List.length_nil, zero_add] at hlen
        exact (Finset.card_eq_one.1 hlen.symm).elim fun a ha => by
          rw [ha] at hi₀ ⊢
          rw [Finset.mem_singleton.1 hi₀]
      refine ⟨fun _ => i₀, fun _ _ => hTeq ▸ Finset.mem_singleton_self _, fun i hi => ?_⟩
      rw [hTeq, Finset.mem_singleton] at hi
      subst hi
      have h := hinv i (hTeq ▸ Finset.mem_singleton_self _)
      rw [hTeq, Finset.card_singleton, Nat.cast_one, sub_self, zero_mul, add_zero] at h
      simpa using h
    · -- fill the first bundle with goods of the pool
      have hLne : L ≠ [] := hLnil
      set ps := P.toList with hps
      have hpsnd : ps.Nodup := Finset.nodup_toList P
      set f : ℕ → Finset γ := fun j => S ∪ (ps.take j).toFinset with hf
      have hfP : ∀ j, ∀ g ∈ (ps.take j).toFinset, g ∈ P := fun j g hg => by
        rw [List.mem_toFinset] at hg
        exact Finset.mem_toList.1 (List.mem_of_mem_take hg)
      -- with the whole pool, every agent values the first bundle at least its threshold
      have hfullgood : ∃ i ∈ T, τ i ≤ ∑ g ∈ f ps.length, w i g := by
        obtain ⟨i, hi⟩ := hT
        refine ⟨i, hi, ?_⟩
        have hfull : f ps.length = S ∪ P := by
          simp only [hf, List.take_length, hps, Finset.toList_toFinset]
        rw [hfull]
        have h1 := hinv i hi
        have h2 := hLle i hi
        rw [hsplit i] at h1
        have hcard : (T.card : ℝ) - 1 = L.length := by
          rw [← hlen]
          push_cast
          ring
        rw [hcard] at h1
        linarith
      have hgood : ∃ j, ∃ i ∈ T, τ i ≤ ∑ g ∈ f j, w i g := ⟨_, hfullgood⟩
      set j₀ := Nat.find hgood with hj₀
      obtain ⟨i₀, hi₀T, hi₀⟩ := Nat.find_spec hgood
      set B := f j₀ with hB
      have hj₀le : j₀ ≤ ps.length := Nat.find_min' hgood hfullgood
      -- every agent values the filled bundle at most its cap
      have hBcap : ∀ i ∈ T, ∑ g ∈ B, w i g ≤ c i := by
        intro i hi
        rcases Nat.eq_zero_or_pos j₀ with h0 | hpos
        · have hB0 : B = S := by
            simp only [hB, hf, h0, List.take_zero, List.toFinset_nil, Finset.union_empty]
          rw [hB0]
          exact hcap i hi S (by simp)
        · obtain ⟨j, hj⟩ : ∃ j, j₀ = j + 1 := ⟨j₀ - 1, by omega⟩
          have hjlt : j < ps.length := by omega
          have hnot : ¬ ∃ i ∈ T, τ i ≤ ∑ g ∈ f j, w i g := Nat.find_min hgood (by omega)
          push Not at hnot
          have hfj : f (j + 1) = insert (ps[j]) (f j) := by
            simp only [hf, List.take_add_one, List.getElem?_eq_getElem hjlt, Option.toList_some,
              List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
            ext g
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hnotin : ps[j] ∉ f j := by
            simp only [hf, Finset.mem_union, List.mem_toFinset, not_or]
            refine ⟨fun h => hSP _ h (Finset.mem_toList.1 (List.getElem_mem hjlt)), ?_⟩
            intro h
            obtain ⟨k, hk, hkj⟩ := List.mem_iff_getElem.1 h
            rw [List.length_take] at hk
            rw [List.getElem_take] at hkj
            have := (List.Nodup.getElem_inj_iff hpsnd).1 hkj
            omega
          rw [hB, hj, hfj, Finset.sum_insert hnotin]
          have h1 := hnot i hi
          have h2 := hpool i hi (ps[j]) (Finset.mem_toList.1 (List.getElem_mem hjlt))
          linarith
      -- the rest: the other bundles and the remaining pool
      set P' := P \ (ps.take j₀).toFinset with hP'
      have hset : unionList (S :: L) ∪ P = B ∪ (unionList L ∪ P') := by
        rw [unionList_cons]
        ext g
        simp only [hB, hf, hP', Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · by_cases hg : g ∈ (ps.take j₀).toFinset
            · exact Or.inl (Or.inr hg)
            · exact Or.inr (Or.inr ⟨h, hg⟩)
        · rintro ((h | h) | (h | h))
          · exact Or.inl (Or.inl h)
          · exact Or.inr (hfP j₀ g h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h.1
      have hBdisj : ∀ g ∈ B, g ∉ unionList L ∪ P' := by
        intro g hgB hg
        simp only [hB, hf, Finset.mem_union] at hgB
        rcases Finset.mem_union.1 hg with hg | hg
        · rcases hgB with h | h
          · exact hSL g h hg
          · exact hLP g hg (hfP j₀ g h)
        · rcases hgB with h | h
          · exact hSP g h (Finset.mem_sdiff.1 hg).1
          · exact (Finset.mem_sdiff.1 hg).2 h
      have hsum : ∀ i, ∑ g ∈ unionList (S :: L) ∪ P, w i g =
          ∑ g ∈ B, w i g + ∑ g ∈ unionList L ∪ P', w i g := fun i => by
        rw [hset, Finset.sum_union (Finset.disjoint_left.2 hBdisj)]
      have hcardT' : (T.erase i₀).card = L.length := by
        rw [Finset.card_erase_of_mem hi₀T]
        omega
      obtain ⟨A', hA'T, hA'⟩ := exists_bagFilling w hw τ c L P' (T.erase i₀) hcardT'.symm
        (Finset.card_pos.1 (by rw [hcardT']; exact List.length_pos_iff.2 hLne)) hpair.2
        (fun S' hS' => Finset.disjoint_of_subset_right Finset.sdiff_subset
          (hdisjP S' (by simp [hS'])))
        (fun i hi S' hS' => hcap i (Finset.mem_of_mem_erase hi) S' (by simp [hS']))
        (fun i hi g hg => hpool i (Finset.mem_of_mem_erase hi) g (Finset.mem_sdiff.1 hg).1)
        (fun i hi => by
          have hiT := Finset.mem_of_mem_erase hi
          have h1 := hinv i hiT
          have h2 := hBcap i hiT
          rw [hsum i] at h1
          have hc1 : ((T.erase i₀).card : ℝ) - 1 = (T.card : ℝ) - 1 - 1 := by
            rw [Finset.card_erase_of_mem hi₀T, Nat.cast_sub (Finset.card_pos.2 ⟨i₀, hi₀T⟩)]
            push_cast
            ring
          rw [hc1]
          nlinarith)
      refine ⟨fun g => if g ∈ B then i₀ else A' g, fun g hg => ?_, fun i hi => ?_⟩
      · by_cases hgB : g ∈ B
        · simp only [hgB, ↓reduceIte]
          exact hi₀T
        · simp only [hgB, ↓reduceIte]
          rw [hset] at hg
          rcases Finset.mem_union.1 hg with h | h
          · exact absurd h hgB
          · exact Finset.mem_of_mem_erase (hA'T g h)
      · by_cases hii : i = i₀
        · subst hii
          refine hi₀.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => ?_)
            fun g _ _ => hw i g)
          rw [Finset.mem_filter]
          refine ⟨?_, by simp [hg]⟩
          rw [hset]
          exact Finset.mem_union_left _ hg
        · have hfil : (unionList (S :: L) ∪ P).filter (fun g => (if g ∈ B then i₀ else A' g) = i) =
              (unionList L ∪ P').filter (fun g => A' g = i) := by
            ext g
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hg, hgi⟩
              by_cases hgB : g ∈ B
              · simp only [hgB, ↓reduceIte] at hgi
                exact absurd hgi.symm hii
              · simp only [hgB, ↓reduceIte] at hgi
                rw [hset] at hg
                exact ⟨(Finset.mem_union.1 hg).resolve_left hgB, hgi⟩
            · rintro ⟨hg, hgi⟩
              have hgB : g ∉ B := fun h => hBdisj g h hg
              refine ⟨by rw [hset]; exact Finset.mem_union_right _ hg, ?_⟩
              simp only [hgB, ↓reduceIte]
              exact hgi
          rw [hfil]
          exact hA' i (Finset.mem_erase.2 ⟨hii, hi⟩)

end BagFilling

/-! ### The ratio `2n / (3n - 1)` -/

-- A fraction `2n / (3n - 1)` of the maximin share that all `n` agents can be guaranteed at once.
noncomputable def mmsRatio (n : ℕ) : ℝ := 2 * n / (3 * n - 1)

-- The ratio is positive.
theorem mmsRatio_pos {n : ℕ} (hn : 1 ≤ n) : 0 < mmsRatio n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold mmsRatio
  exact div_pos (by linarith) (by linarith)

-- The ratio is at most `1`.
theorem mmsRatio_le_one {n : ℕ} (hn : 1 ≤ n) : mmsRatio n ≤ 1 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold mmsRatio
  rw [div_le_one (by linarith)]
  linarith

-- The ratio exceeds `2/3`.
theorem two_thirds_lt_mmsRatio {n : ℕ} (hn : 1 ≤ n) : 2 / 3 < mmsRatio n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold mmsRatio
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

-- The ratio decreases with the number of agents.
theorem mmsRatio_succ_le {n : ℕ} (hn : 1 ≤ n) : mmsRatio (n + 1) ≤ mmsRatio n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold mmsRatio
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

-- The counting identity of bag filling: `r + (n - 1) (3r/2) = n` for `r = 2n / (3n - 1)`.
theorem mmsRatio_add_mul {n : ℕ} (hn : 1 ≤ n) :
    mmsRatio n + ((n : ℝ) - 1) * (3 / 2 * mmsRatio n) = n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (3 * (n : ℝ) - 1) ≠ 0 := by linarith
  have hr : mmsRatio n * (3 * n - 1) = 2 * n := by
    unfold mmsRatio
    exact div_mul_cancel₀ _ h3
  linear_combination (1 / 2 : ℝ) * hr

/-! ### Reductions -/

section Reduction

variable {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype γ] [DecidableEq γ]

omit [Nonempty ι] [DecidableEq γ] in
-- A sum over the goods that an allocation built from `Y` gives to `j ≠ i` is the sum over `Y`'s
-- bundle of `j`.
private theorem value_extend (w : ι → γ → ℝ) (X₀ : γ → ι) (i : ι)
    (Y : {g // X₀ g ∈ Finset.univ.erase i} → ↥(Finset.univ.erase i)) (j : ι)
    (hj : j ∈ Finset.univ.erase i) :
    value w (fun g => if h : X₀ g ∈ Finset.univ.erase i then (Y ⟨g, h⟩ : ι) else i) j =
      value (fun (k : ↥(Finset.univ.erase i)) (g : {g // X₀ g ∈ Finset.univ.erase i}) => w k g) Y
        ⟨j, hj⟩ := by
  classical
  unfold value bundleValue bundle
  have hji : j ≠ i := (Finset.mem_erase.1 hj).1
  refine Finset.sum_bij' (fun g hg => ⟨g, ?_⟩) (fun g' _ => g'.1) ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    by_contra hX
    simp only [hX, ↓reduceDIte] at hg
    exact hji hg.symm
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    have hX : X₀ g ∈ Finset.univ.erase i := by
      by_contra hX
      simp only [hX, ↓reduceDIte] at hg
      exact hji hg.symm
    simp only [hX, ↓reduceDIte] at hg
    exact Subtype.ext hg
  · intro g' hg'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
    simp only [g'.2, ↓reduceDIte, hg']
  · intro g hg
    rfl
  · intro g' hg'
    rfl
  · intro g hg
    rfl

omit [Nonempty ι] [DecidableEq γ] in
-- The allocation built from `Y` gives agent `i` the bundle that `X₀` gives it.
private theorem value_extend_self (w : ι → γ → ℝ) (X₀ : γ → ι) (i : ι)
    (Y : {g // X₀ g ∈ Finset.univ.erase i} → ↥(Finset.univ.erase i)) :
    value w (fun g => if h : X₀ g ∈ Finset.univ.erase i then (Y ⟨g, h⟩ : ι) else i) i =
      value w X₀ i := by
  unfold value bundleValue bundle
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hX : X₀ g ∈ Finset.univ.erase i
  · simp only [hX, ↓reduceDIte]
    exact ⟨fun h => absurd h (Finset.mem_erase.1 (Y ⟨g, hX⟩).2).1,
      fun h => absurd h (Finset.mem_erase.1 hX).1⟩
  · simp only [hX, ↓reduceDIte, true_iff]
    by_contra h
    exact hX (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)

-- A valid reduction: if agent `i` values its bundle under `X₀` at least `r ≥ 0` times its maximin
-- share, no other agent's maximin share drops when `i` leaves with it, and the other goods can be
-- allocated to the other agents with at least `r' ≥ r` times their maximin shares for them, then
-- every agent can be given at least `r` times its maximin share.
theorem exists_of_reduction (w : ι → γ → ℝ) (hw : ∀ i g, 0 ≤ w i g) (X₀ : γ → ι) (i : ι)
    {r r' : ℝ} (hr : 0 ≤ r) (hrr' : r ≤ r') (hi : r * maximinShare w i ≤ value w X₀ i)
    (hred : ∀ j (hji : j ≠ i), maximinShare w j ≤ restrictedMaximinShare w X₀
      (Finset.univ.erase i) ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩)
    (hY : ∃ Y : {g // X₀ g ∈ Finset.univ.erase i} → ↥(Finset.univ.erase i),
      ∀ k, r' * restrictedMaximinShare w X₀ (Finset.univ.erase i) k ≤
        value (fun (k : ↥(Finset.univ.erase i)) (g : {g // X₀ g ∈ Finset.univ.erase i}) =>
          w k g) Y k) :
    ∃ A : γ → ι, ∀ k, r * maximinShare w k ≤ value w A k := by
  obtain ⟨Y, hY⟩ := hY
  refine ⟨fun g => if h : X₀ g ∈ Finset.univ.erase i then (Y ⟨g, h⟩ : ι) else i, fun k => ?_⟩
  by_cases hki : k = i
  · subst hki
    rw [value_extend_self]
    exact hi
  · have hk : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
    rw [value_extend w X₀ i Y k hk]
    have hnn : 0 ≤ restrictedMaximinShare w X₀ (Finset.univ.erase i) ⟨k, hk⟩ := by
      have : Nonempty ↥(Finset.univ.erase i) := ⟨⟨k, hk⟩⟩
      exact maximinShare_nonneg _ (fun _ _ => hw _ _) _
    calc r * maximinShare w k
        ≤ r * restrictedMaximinShare w X₀ (Finset.univ.erase i) ⟨k, hk⟩ :=
          mul_le_mul_of_nonneg_left (hred k hki) hr
      _ ≤ r' * restrictedMaximinShare w X₀ (Finset.univ.erase i) ⟨k, hk⟩ :=
          mul_le_mul_of_nonneg_right hrr' hnn
      _ ≤ _ := hY ⟨k, hk⟩

end Reduction

/-! ### Seeded bag filling on ordered instances -/

section Seeds

-- The `k`-th seed for `n` agents and the goods `0, …, m - 1`: the goods with indices `k` and
-- `2n - 1 - k`.
def seedBag (n m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun g => (g : ℕ) = k ∨ (g : ℕ) = 2 * n - 1 - k

-- The pool for `n` agents: the goods with indices at least `2n`.
def bagPool (n m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun g => 2 * n ≤ (g : ℕ)

-- The seeds are pairwise disjoint.
theorem pairwise_disjoint_seedBag (n m : ℕ) :
    ((List.range n).map (seedBag n m)).Pairwise Disjoint := by
  rw [List.pairwise_map]
  refine (List.nodup_range).imp_of_mem fun {k k'} hk hk' hne => ?_
  rw [List.mem_range] at hk hk'
  rw [Finset.disjoint_left]
  intro g hg hg'
  simp only [seedBag, Finset.mem_filter, Finset.mem_univ, true_and] at hg hg'
  omega

-- The seeds are disjoint from the pool.
theorem disjoint_seedBag_bagPool (n m : ℕ) :
    ∀ S ∈ (List.range n).map (seedBag n m), Disjoint S (bagPool n m) := by
  intro S hS
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hS
  rw [List.mem_range] at hk
  rw [Finset.disjoint_left]
  intro g hg hg'
  simp only [seedBag, bagPool, Finset.mem_filter, Finset.mem_univ, true_and] at hg hg'
  omega

-- The seeds and the pool hold every good.
theorem unionList_seedBag_union_bagPool (n m : ℕ) :
    unionList ((List.range n).map (seedBag n m)) ∪ bagPool n m = Finset.univ := by
  ext g
  simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_unionList, List.mem_map,
    List.mem_range]
  by_cases hg : 2 * n ≤ (g : ℕ)
  · exact Or.inr (by simp [bagPool, hg])
  · left
    by_cases hgn : (g : ℕ) < n
    · exact ⟨_, ⟨g, hgn, rfl⟩, by simp [seedBag]⟩
    · refine ⟨_, ⟨2 * n - 1 - g, by omega, rfl⟩, ?_⟩
      simp only [seedBag, Finset.mem_filter, Finset.mem_univ, true_and]
      omega

end Seeds

/-! ### The theorem for ordered instances -/

section Ordered

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]

-- Agent `i`'s bundle under an allocation that gives it exactly the goods of `S`.
omit [Fintype ι] [Nonempty ι] in
private theorem value_eq_sum_of_iff {m : ℕ} (w : ι → Fin m → ℝ) (X : Fin m → ι) (i : ι)
    (S : Finset (Fin m)) (hX : ∀ g, X g = i ↔ g ∈ S) : value w X i = ∑ g ∈ S, w i g := by
  unfold value bundleValue bundle
  congr 1
  ext g
  simp [hX g]

-- **Ordered instances.** Let the agents form a finite type with `n ≥ 2` agents, let the goods be
-- `0, …, m - 1`, and let every agent's values be nonnegative and nonincreasing. If every instance
-- with `n - 1` agents has an allocation giving every agent at least `2(n - 1)/(3(n - 1) - 1)`
-- times its maximin share, then this instance has one giving every agent at least
-- `2n / (3n - 1)` times its maximin share.
theorem exists_mmsRatio_ordered (hn : 2 ≤ Fintype.card ι)
    (ih : ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [Nonempty κ] {δ : Type} [Fintype δ]
      [DecidableEq δ], Fintype.card κ = Fintype.card ι - 1 → ∀ w : κ → δ → ℝ,
        (∀ k g, 0 ≤ w k g) → ∃ A : δ → κ, ∀ k,
          mmsRatio (Fintype.card ι - 1) * maximinShare w k ≤ value w A k)
    {m : ℕ} (w : ι → Fin m → ℝ) (hw : ∀ i g, 0 ≤ w i g) (hord : ∀ i, Antitone (w i)) :
    ∃ A : Fin m → ι, ∀ i, mmsRatio (Fintype.card ι) * maximinShare w i ≤ value w A i := by
  classical
  set n := Fintype.card ι with hndef
  set r := mmsRatio n with hrdef
  have hr : 0 < r := mmsRatio_pos (by omega)
  have hrr' : r ≤ mmsRatio (n - 1) := by
    have := mmsRatio_succ_le (n := n - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hμ : ∀ i, 0 ≤ maximinShare w i := maximinShare_nonneg w hw
  have hother : ∀ i : ι, ∃ j, j ≠ i := fun i => by
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    exact ⟨j, hj⟩
  -- a valid reduction leaves an instance with `n - 1` agents
  have hreduce : ∀ (i : ι) (X₀ : Fin m → ι), r * maximinShare w i ≤ value w X₀ i →
      (∀ j (hji : j ≠ i), maximinShare w j ≤ restrictedMaximinShare w X₀ (Finset.univ.erase i)
        ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩⟩) →
      ∃ A : Fin m → ι, ∀ k, r * maximinShare w k ≤ value w A k := by
    intro i X₀ hi hred
    refine exists_of_reduction w hw X₀ i hr.le hrr' hi hred ?_
    have hcard : Fintype.card ↥(Finset.univ.erase i) = n - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have : Nonempty ↥(Finset.univ.erase i) := by
      obtain ⟨j, hj⟩ := hother i
      exact ⟨⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩⟩
    obtain ⟨Y, hY⟩ := ih hcard
      (fun (k : ↥(Finset.univ.erase i)) (g : {g // X₀ g ∈ Finset.univ.erase i}) => w k g)
      (fun _ _ => hw _ _)
    exact ⟨Y, fun k => hY k⟩
  -- no goods: every maximin share is `0`
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨fun g => g.elim0, fun i => ?_⟩
    have h1 := card_mul_maximinShare_le_sum w i
    have hval : value w (fun g => g.elim0) i = 0 := by
      unfold value bundleValue
      exact Finset.sum_eq_zero fun g _ => g.elim0
    rw [hval, Finset.univ_eq_empty, Finset.sum_empty] at *
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have : maximinShare w i ≤ 0 := by nlinarith
    nlinarith
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  -- the first reduction: a single good
  by_cases ha : ∃ i, r * maximinShare w i ≤ w i ⟨0, hm⟩
  · obtain ⟨i, hi⟩ := ha
    obtain ⟨j₀, hj₀⟩ := hother i
    set X₀ : Fin m → ι := fun g => if (g : ℕ) = 0 then i else j₀ with hX₀
    have hshape : ∀ g : Fin m, X₀ g = i ↔ (g : ℕ) = 0 := fun g => by
      simp only [hX₀]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun h' => absurd h' hj₀, fun h' => absurd h' h⟩
    have hval : value w X₀ i = w i ⟨0, hm⟩ := by
      rw [value_eq_sum_of_iff w X₀ i {⟨0, hm⟩} fun g => by
        rw [hshape, Finset.mem_singleton, Fin.ext_iff]]
      exact Finset.sum_singleton _ _
    exact hreduce i X₀ (hval ▸ hi)
      (maximinShare_le_restrictedMaximinShare_and_alphaMMS w hw hord X₀ i
        (Or.inl ⟨hm, hshape⟩)).1
  -- the second reduction: the goods `n - 1` and `n`
  by_cases hb : ∃ i, ∃ hnm : n < m, r * maximinShare w i ≤ w i ⟨n - 1, by omega⟩ + w i ⟨n, hnm⟩
  · obtain ⟨i, hnm, hi⟩ := hb
    obtain ⟨j₀, hj₀⟩ := hother i
    set X₀ : Fin m → ι := fun g => if (g : ℕ) = n - 1 ∨ (g : ℕ) = n then i else j₀ with hX₀
    have hshape : ∀ g : Fin m, X₀ g = i ↔ (g : ℕ) = n - 1 ∨ (g : ℕ) = n := fun g => by
      simp only [hX₀]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun h' => absurd h' hj₀, fun h' => absurd h' h⟩
    have hval : value w X₀ i = w i ⟨n - 1, by omega⟩ + w i ⟨n, hnm⟩ := by
      rw [value_eq_sum_of_iff w X₀ i {⟨n - 1, by omega⟩, ⟨n, hnm⟩} fun g => by
        rw [hshape, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]]
      rw [Finset.sum_pair (by rw [Ne, Fin.ext_iff]; simp only; omega)]
    exact hreduce i X₀ (hval ▸ hi)
      (maximinShare_le_restrictedMaximinShare_and_alphaMMS w hw hord X₀ i
        (Or.inr (Or.inl ⟨hnm, hshape⟩))).1
  -- no reduction applies: seeded bag filling
  push Not at ha hb
  have hbig : ∀ i (g : Fin m), w i g < r * maximinShare w i := fun i g =>
    lt_of_le_of_lt (hord i (show (⟨0, hm⟩ : Fin m) ≤ g from Nat.zero_le _)) (ha i)
  have hsmall : ∀ i (g : Fin m), n ≤ (g : ℕ) → w i g < r * maximinShare w i / 2 := by
    intro i g hg
    have hnm : n < m := lt_of_le_of_lt hg g.isLt
    have h1 := hb i hnm
    have h2 : w i g ≤ w i ⟨n, hnm⟩ := hord i (show (⟨n, hnm⟩ : Fin m) ≤ g from hg)
    have h3 : w i ⟨n, hnm⟩ ≤ w i ⟨n - 1, by omega⟩ :=
      hord i (show (⟨n - 1, by omega⟩ : Fin m) ≤ ⟨n, hnm⟩ from Nat.sub_le n 1)
    linarith
  obtain ⟨A, -, hA⟩ := exists_bagFilling w hw (fun i => r * maximinShare w i)
    (fun i => 3 / 2 * (r * maximinShare w i)) ((List.range n).map (seedBag n m)) (bagPool n m)
    Finset.univ (by rw [List.length_map, List.length_range, Finset.card_univ])
    Finset.univ_nonempty (pairwise_disjoint_seedBag n m) (disjoint_seedBag_bagPool n m)
    (fun i _ S hS => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hS
      rw [List.mem_range] at hk
      have hsplit : seedBag n m k = Finset.univ.filter (fun g : Fin m => (g : ℕ) = k) ∪
          Finset.univ.filter (fun g : Fin m => (g : ℕ) = 2 * n - 1 - k) := by
        ext g
        simp [seedBag]
      have hdisj : Disjoint (Finset.univ.filter (fun g : Fin m => (g : ℕ) = k))
          (Finset.univ.filter (fun g : Fin m => (g : ℕ) = 2 * n - 1 - k)) := by
        rw [Finset.disjoint_left]
        intro g hg hg'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg hg'
        omega
      have hle1 : ∀ (P : Finset (Fin m)) (b : ℝ), 0 ≤ b → P.card ≤ 1 → (∀ g ∈ P, w i g ≤ b) →
          ∑ g ∈ P, w i g ≤ b := fun P b hb0 hP hPb => by
        calc ∑ g ∈ P, w i g ≤ ∑ _g ∈ P, b := Finset.sum_le_sum hPb
          _ = P.card * b := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hP) hb0
          _ = b := one_mul b
      have hcard1 : ∀ a : ℕ, (Finset.univ.filter (fun g : Fin m => (g : ℕ) = a)).card ≤ 1 :=
        fun a => Finset.card_le_one.2 fun x hx y hy => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact Fin.ext (hx.trans hy.symm)
      rw [hsplit, Finset.sum_union hdisj]
      have hμi := hμ i
      have e1 := hle1 (Finset.univ.filter (fun g : Fin m => (g : ℕ) = k))
        (r * maximinShare w i) (by positivity) (hcard1 k) fun g _ => (hbig i g).le
      have e2 := hle1 (Finset.univ.filter (fun g : Fin m => (g : ℕ) = 2 * n - 1 - k))
        (r * maximinShare w i / 2) (by positivity) (hcard1 _) fun g hg => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          exact (hsmall i g (by omega)).le
      linarith)
    (fun i _ g hg => by
      simp only [bagPool, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have := hsmall i g (by omega)
      linarith)
    (fun i _ => by
      rw [unionList_seedBag_union_bagPool n m, Finset.card_univ]
      have h1 := card_mul_maximinShare_le_sum w i
      have h2 := mmsRatio_add_mul (n := n) (by omega)
      rw [← hrdef] at h2
      have : r * maximinShare w i + ((n : ℝ) - 1) * (3 / 2 * (r * maximinShare w i)) =
          (n : ℝ) * maximinShare w i := by
        linear_combination (maximinShare w i) * h2
      rw [this]
      exact h1)
  refine ⟨A, fun i => ?_⟩
  have h := hA i (Finset.mem_univ i)
  rw [unionList_seedBag_union_bagPool n m] at h
  exact h

end Ordered

/-! ### All instances -/

-- By induction on the number of agents, through the ordered instance at each step: every
-- instance with `n` agents and nonnegative values has an allocation giving every agent at least
-- `2n / (3n - 1)` times its maximin share.
theorem exists_mmsRatio_aux : ∀ (n : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {δ : Type} [Fintype δ] [DecidableEq δ], Fintype.card ι = n → ∀ v : ι → δ → ℝ,
      (∀ i g, 0 ≤ v i g) → ∃ A : δ → ι, ∀ i, mmsRatio n * maximinShare v i ≤ value v A i
  | 0, ι, _, _, _, _, _, _, hcard, _, _ => absurd hcard Fintype.card_ne_zero
  | n + 1, ι, _, _, _, δ, _, _, hcard, v, hv => by
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · -- one agent: she receives every good
      obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
      refine ⟨fun _ => i₀, fun i => ?_⟩
      have hi : i = i₀ := Fintype.card_le_one_iff.1 (by omega) i i₀
      subst hi
      have h1 := card_mul_maximinShare_le_sum v i
      rw [hcard, Nat.cast_one, one_mul] at h1
      have hm1 : mmsRatio (0 + 1) = 1 := by norm_num [mmsRatio]
      rw [hm1, one_mul]
      unfold value bundleValue bundle
      simpa using h1
    · -- pass to the ordered instance
      have hord := ordered_instance_reduction v
      obtain ⟨A', hA'⟩ := exists_mmsRatio_ordered (ι := ι) (by omega)
        (fun {κ} _ _ _ {δ'} _ _ hκ w hw => by
          have := exists_mmsRatio_aux n (ι := κ) (δ := δ') (by omega) w hw
          simpa [hcard] using this)
        (orderedValuation v)
        (fun i k => by
          obtain ⟨σ, hσ⟩ := (hord.1 i).2
          rw [hσ k]
          exact hv i (σ k))
        (fun i => (hord.1 i).1)
      refine ⟨choosingAllocation v A', ?_⟩
      have := hord.2.2.2 (mmsRatio (Fintype.card ι)) A' hA'
      simpa [hcard] using this

/-! ### The theorem -/

/-- **Two-thirds maximin share allocations always exist.** Let $N$ be a nonempty finite set of
$n$ agents and $M$ a finite set of goods, and let agent $i$ value each good $g$ at $v_i(g) \ge 0$
and each bundle $S$ additively, $v_i(S) = \sum_{g \in S} v_i(g)$. Let $\mu_i$ be agent $i$'s
maximin share: the maximum, over the partitions of $M$ into $n$ bundles, some of which may be
empty, of the smallest value $v_i(S)$ of a bundle $S$ of the partition. Then there is a complete
allocation that is $\frac{2n}{3n - 1}$-MMS: it gives every agent $i$ a bundle worth at least
$\frac{2n}{3n - 1} \mu_i$ (`alphaMMSPredicates`). Hence, as $\frac{2n}{3n - 1} > \frac23$, there
is a complete $\frac23$-MMS allocation.

Source: D. Kurokawa, A. D. Procaccia and J. Wang, "Fair enough: guaranteeing approximate maximin
shares", Journal of the ACM 65(2) (2018), Article 8 (the published version, the version read: the
copy on A. D. Procaccia's homepage), Theorem 3.1, whose first sentence states that a
$\gamma_n$-MMS allocation exists, with
$\gamma_n = \frac{2 n_{\mathrm{odd}}}{3 n_{\mathrm{odd}} - 1} > \frac23$ for the largest odd
number $n_{\mathrm{odd}}$ at most $n$; the source proves it in Section 3.1 with its Algorithm 1,
which uses picking, cut and choose for two players and envy-cycle elimination. The bound
$\frac{2n}{3n - 1}$ for every $n$, which is $\gamma_n$ for odd $n$ and smaller for even $n$, is
Theorem 1 of S. Barman and S. K. Krishnamurthy, "Approximation algorithms for maximin fair
division", ACM Transactions on Economics and Computation 8(1) (2020), 1–28 (EC 2017); numbering of
arXiv:1703.01851v3 (the version read), where it is proved by envy-cycle elimination on ordered
instances. The proof here follows the route of J. Garg and S. Taki, "An improved approximation
algorithm for maximin shares", Artificial Intelligence 300 (2021), 103547; numbering of
arXiv:1903.00029v3 (the version read): the valid reductions $\{g_1\}$ and $\{g_n, g_{n+1}\}$ of
Section 3.1, then bag filling from the bags $\{g_k, g_{2n+1-k}\}$ of equation (3) with the other
goods (Section 3.2, Algorithm 3), run here at the ratio $\frac{2n}{3n - 1}$ rather than
$\frac34$. The bound $\frac32 \cdot \frac{2n}{3n - 1} \mu_i$ on a bag that agent $i$ does not take,
and the identity $r + (n - 1) \cdot \frac32 r = n$ for $r = \frac{2n}{3n - 1}$, are derived
here. -/
theorem exists_alphaMMS_two_thirds {ι : Type u} {γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] [DecidableEq ι] [Nonempty ι] (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    (∃ A : γ → ι, (alphaMMSPredicates v).1.1
      (2 * Fintype.card ι / (3 * Fintype.card ι - 1)) A) ∧
      ∃ A : γ → ι, (alphaMMSPredicates v).1.1 (2 / 3) A := by
  classical
  set n := Fintype.card ι with hn
  have hn1 : 1 ≤ n := Fintype.card_pos
  -- pass to the ordered instance, whose goods `0, …, m - 1` form a type in the lowest universe
  have hord := ordered_instance_reduction v
  obtain ⟨A', hA'⟩ := exists_mmsRatio_aux n (ι := ι) (δ := Fin (Fintype.card γ)) rfl
    (orderedValuation v) (fun i k => by
      obtain ⟨σ, hσ⟩ := (hord.1 i).2
      rw [hσ k]
      exact hv i (σ k))
  have hA := hord.2.2.2 (mmsRatio n) A' hA'
  have hμ := maximinShare_nonneg v hv
  refine ⟨⟨choosingAllocation v A', ?_⟩, ⟨choosingAllocation v A', ?_⟩⟩
  · rw [(alphaMMSPredicates v).2.1]
    exact ⟨hv, ⟨mmsRatio_pos hn1, mmsRatio_le_one hn1⟩, hA⟩
  · rw [(alphaMMSPredicates v).2.1]
    refine ⟨hv, ⟨by norm_num, by norm_num⟩, fun i => ?_⟩
    exact (mul_le_mul_of_nonneg_right (two_thirds_lt_mmsRatio hn1).le (hμ i)).trans (hA i)

end MathlibExt.GameTheory.FairDivision.Indivisible
