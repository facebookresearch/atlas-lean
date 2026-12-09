/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.Indivisible
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin

/-!
# Reduction to ordered instances for the maximin share

Agents form a type `ι` and goods a finite type `γ` with `m = Fintype.card γ` goods. Agent `i`
values a good `g` at `v i g`, a real number, and a bundle at the sum of its goods' values
(`bundleValue`). The ordered instance `orderedValuation v` has the goods `0, …, m - 1` and gives
agent `i` the value `orderedValuation v i k` for the good `k`, the `(k + 1)`-th largest of her
values.

## Main definitions

* `orderedValuation v`: the ordered instance.
* `choosingAllocation v A'`: the allocation of the goods `γ` that the choosing sequence of an
  allocation `A'` of the ordered instance gives.

## Main results

* `ordered_instance_reduction`: every agent's values in the ordered instance do not increase and
  are her values in some order; every agent's maximin share is the same in both instances; and
  for every allocation `A'` of the ordered instance, `choosingAllocation v A'` gives every agent
  at least her value in `A'`, so it gives every agent at least `α` times her maximin share
  whenever `A'` does, for every real `α`.

## Implementation notes

The choosing sequence of `A'` has `m` rounds. In round `k`, the agent `A' k`, who receives the good
`k` of the ordered instance, takes one of her most valuable goods among those not yet taken
(`takenAfter`, `pickAt`). Only `k` goods are taken before round `k`, so one of her `k + 1` most
valuable goods is still there, and the good she takes is worth at least `orderedValuation v i k`
to her (`orderedValuation_le_pickAt`). The rounds take every good once (`pickEquiv`), and the
allocation gives each good to the agent who took it. Ties are broken by taking the first most
valuable good in a fixed listing of the goods left; the bounds hold for every tie-break. The cost
of the conversion, `m(m - 1)/2` comparisons of two values, is stated by
`Cslib.Algorithms.Lean.FairDivision.choosingSequence_ret_time` in
`CSLibExt/Algorithms/Lean/FairDivision/ChoosingSequenceCost.lean`.

## References

* S. Bouveret and M. Lemaître, *Characterizing conflicts in fair division of indivisible goods
  using a scale of criteria*, Autonomous Agents and Multi-Agent Systems 30(2) (2016), 259–290.
* U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*,
  Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer, 2022,
  355–372; numbering of arXiv:2104.04977v2 (the version read).
* J. Garg and S. Taki, *An improved approximation algorithm for maximin shares*, Artificial
  Intelligence 300 (2021), 103547; arXiv:1903.00029v2.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*} [Fintype γ]

/-! ### The ordered instance -/

namespace OrderedInstance

-- Agent `i`'s goods listed by her values, largest first: `Tuple.sortDesc` applied to her values
-- in the order of `Fintype.equivFin γ`.
noncomputable def sortingEquiv (v : ι → γ → ℝ) (i : ι) : Fin (Fintype.card γ) ≃ γ :=
  (Tuple.sortDesc fun k => v i ((Fintype.equivFin γ).symm k)).trans (Fintype.equivFin γ).symm

end OrderedInstance

open OrderedInstance

/-- **Ordered instance of a fair-division instance.** Let agent $i$ value each good $g$ of a finite
set $M$ of $m$ goods at a real number $v_i(g)$. The ordered instance has the goods
$0, \dots, m - 1$ and gives agent $i$ the value $v'_i(k)$ for the good $k$, the $(k + 1)$-th largest
of her values $v_i(g)$, $g \in M$, counted with multiplicity: $v'_i(k) = v_i(\sigma_i(k))$ for a
bijection $\sigma_i$ from $\{0, \dots, m - 1\}$ to $M$ along which her values do not increase.

Source: introduced here, for the instance $w^\uparrow$ of S. Bouveret and M. Lemaître,
*Characterizing conflicts in fair division of indivisible goods using a scale of criteria*,
Autonomous Agents and Multi-Agent Systems 30(2) (2016), 259–290, Section 6.1.3 (numbering of the
authors' manuscript, the version read), and the ordered version of an instance of U. Feige,
A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*, Web and Internet
Economics (WINE 2021), Lecture Notes in Computer Science, Springer, 2022, 355–372, Section 1.3
(numbering of arXiv:2104.04977v2, the version read), which are stated there for nonnegative
weights (Bouveret and Lemaître, Section 3; Feige, Sapir and Tauber, Introduction). -/
noncomputable def orderedValuation (v : ι → γ → ℝ) (i : ι) (k : Fin (Fintype.card γ)) : ℝ :=
  v i (sortingEquiv v i k)

-- The values of the ordered instance do not increase.
theorem orderedValuation_antitone (v : ι → γ → ℝ) (i : ι) : Antitone (orderedValuation v i) :=
  Tuple.antitone_sortDesc fun k => v i ((Fintype.equivFin γ).symm k)

-- Any listing of the goods along which agent `i`'s values do not increase gives the ordered
-- values.
theorem orderedValuation_eq_of_antitone (v : ι → γ → ℝ) (i : ι) (σ : Fin (Fintype.card γ) ≃ γ)
    (hσ : Antitone fun k => v i (σ k)) : orderedValuation v i = fun k => v i (σ k) := by
  set e := Fintype.equivFin γ
  have h := Tuple.unique_antitone (f := fun k => v i (e.symm k)) (σ := σ.trans e)
    (τ := Tuple.sortDesc fun k => v i (e.symm k))
    (by simpa [Function.comp_def] using hσ)
    (Tuple.antitone_sortDesc fun k => v i (e.symm k))
  funext k
  have hk := congrFun h k
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply] at hk
  exact hk.symm

/-! ### Relabeling the goods -/

section Relabel

variable [DecidableEq ι]

-- Relabeling the goods along a bijection `σ` keeps the bundle values.
private theorem bundleValue_bundle_comp_symm {γ' : Type*} [Fintype γ'] (w : ι → γ → ℝ)
    (σ : γ' ≃ γ) (i : ι) (B : γ' → ι) (j : ι) :
    bundleValue w i (bundle (B ∘ σ.symm) j) = ∑ g ∈ bundle B j, w i (σ g) := by
  unfold bundleValue bundle
  have hset : (univ.filter fun g => (B ∘ σ.symm) g = j) =
      (univ.filter fun g => B g = j).map σ.toEmbedding := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
      Function.comp_apply]
    exact ⟨fun h => ⟨σ.symm g, h, σ.apply_symm_apply g⟩,
      fun ⟨x, hx, hxg⟩ => by rw [← hxg, σ.symm_apply_apply]; exact hx⟩
  rw [hset, sum_map]
  rfl

variable [DecidableEq γ]

-- An allocation all of whose bundles agent `i` values at least `t` gives `t ≤` her maximin share.
private theorem le_maximinShare_of_le_bundles [Fintype ι] [Nonempty ι] (w : ι → γ → ℝ) (i : ι)
    (A : γ → ι) {t : ℝ} (h : ∀ j, t ≤ bundleValue w i (bundle A j)) : t ≤ maximinShare w i := by
  unfold maximinShare
  refine le_trans ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ A)))
  apply Finset.le_min'
  intro y hy
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
  exact h j

-- Some allocation gives agent `i` her maximin share in every bundle.
private theorem exists_bundles_ge_maximinShare [Fintype ι] [Nonempty ι] (w : ι → γ → ℝ) (i : ι) :
    ∃ A : γ → ι, ∀ j, maximinShare w i ≤ bundleValue w i (bundle A j) := by
  have : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
  unfold maximinShare
  obtain ⟨A, -, hA⟩ := Finset.mem_image.mp (Finset.max'_mem
    (Finset.univ.image fun A : γ → ι =>
      (Finset.univ.image fun j : ι => bundleValue w i (bundle A j)).min'
        (Finset.image_nonempty.mpr Finset.univ_nonempty))
    (Finset.image_nonempty.mpr Finset.univ_nonempty))
  refine ⟨A, fun j => ?_⟩
  rw [← hA]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

-- Relabeling the goods along a bijection keeps every agent's maximin share.
private theorem maximinShare_eq_of_equiv [Fintype ι] [Nonempty ι] {γ' : Type*} [Fintype γ']
    [DecidableEq γ'] (w : ι → γ → ℝ) (w' : ι → γ' → ℝ) (σ : γ' ≃ γ) (i : ι)
    (hw : ∀ g, w' i g = w i (σ g)) : maximinShare w' i = maximinShare w i := by
  have hb : ∀ (B : γ' → ι) (j : ι),
      bundleValue w i (bundle (B ∘ σ.symm) j) = bundleValue w' i (bundle B j) := by
    intro B j
    rw [bundleValue_bundle_comp_symm]
    simp only [bundleValue, hw]
  apply le_antisymm
  · obtain ⟨B, hB⟩ := exists_bundles_ge_maximinShare w' i
    exact le_maximinShare_of_le_bundles w i (B ∘ σ.symm) fun j => (hB j).trans_eq (hb B j).symm
  · obtain ⟨A, hA⟩ := exists_bundles_ge_maximinShare w i
    refine le_maximinShare_of_le_bundles w' i (A ∘ σ) fun j => ?_
    have h := hb (A ∘ σ) j
    have hAA : (A ∘ σ) ∘ σ.symm = A := by funext g; simp
    rw [hAA] at h
    exact (hA j).trans_eq h

end Relabel

/-! ### The choosing sequence -/

variable [DecidableEq γ]

namespace ChoosingSequence

-- The first good of greatest value to `u` among `b` and the goods of `gs`: scanning `gs` in
-- order, the current good gives way only to a good worth strictly more.
noncomputable def bestOf (u : γ → ℝ) : γ → List γ → γ
  | b, [] => b
  | b, g :: gs => bestOf u (if u b < u g then g else b) gs

-- The good `bestOf` returns is `b` or a good of `gs`.
omit [Fintype γ] [DecidableEq γ] in
private theorem bestOf_mem (u : γ → ℝ) : ∀ (b : γ) (gs : List γ), bestOf u b gs ∈ b :: gs
  | b, [] => List.mem_singleton_self b
  | b, g :: gs => by
      have ih := bestOf_mem u (if u b < u g then g else b) gs
      simp only [bestOf]
      split_ifs at ih ⊢ with hlt
      · rcases List.mem_cons.mp ih with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp ih with h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

-- No good of `b :: gs` is worth more to `u` than the one `bestOf` returns.
omit [Fintype γ] [DecidableEq γ] in
private theorem le_bestOf (u : γ → ℝ) :
    ∀ (b : γ) (gs : List γ) (x : γ), x ∈ b :: gs → u x ≤ u (bestOf u b gs)
  | b, [], x, hx => by
      rw [List.mem_singleton.mp hx]
      exact le_rfl
  | b, g :: gs, x, hx => by
      have ih := le_bestOf u (if u b < u g then g else b) gs
      simp only [bestOf]
      rcases List.mem_cons.mp hx with hxb | hx
      · rw [hxb]
        split_ifs at ih ⊢ with hlt
        · exact hlt.le.trans (ih g (List.mem_cons_self ..))
        · exact ih b (List.mem_cons_self ..)
      · rcases List.mem_cons.mp hx with hxg | hx
        · rw [hxg]
          split_ifs at ih ⊢ with hlt
          · exact ih g (List.mem_cons_self ..)
          · exact (not_lt.mp hlt).trans (ih b (List.mem_cons_self ..))
        · split_ifs at ih ⊢ with hlt
          · exact ih x (List.mem_cons_of_mem _ hx)
          · exact ih x (List.mem_cons_of_mem _ hx)

-- One of the goods of greatest value to `u` among those not in `T`, the first of them in the
-- list `(univ \ T).toList`; or `d`, if every good is in `T`.
noncomputable def pickFrom (u : γ → ℝ) (T : Finset γ) (d : γ) : γ :=
  match (univ \ T).toList with
  | [] => d
  | b :: gs => bestOf u b gs

-- If some good is not in `T`, `pickFrom` returns a good not in `T` of greatest value among them.
private theorem pickFrom_spec (u : γ → ℝ) (T : Finset γ) (d : γ) (h : (univ \ T).Nonempty) :
    pickFrom u T d ∉ T ∧ ∀ g ∉ T, u g ≤ u (pickFrom u T d) := by
  unfold pickFrom
  split
  next hnil =>
    rw [Finset.toList_eq_nil] at hnil
    exact absurd hnil h.ne_empty
  next b gs hbg =>
    have hmem : ∀ x, x ∈ b :: gs ↔ x ∉ T := fun x => by
      rw [← hbg, Finset.mem_toList, mem_sdiff]
      simp
    exact ⟨(hmem _).mp (bestOf_mem u b gs), fun g hg => le_bestOf u b gs g ((hmem g).mpr hg)⟩

-- The goods taken in the first `k` rounds of the choosing sequence of `A'`: in round `k`, the
-- agent `A' k` takes `pickFrom` of her values among the goods not yet taken.
noncomputable def takenAfter (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι) : ℕ → Finset γ
  | 0 => ∅
  | k + 1 =>
      if h : k < Fintype.card γ then
        insert (pickFrom (v (A' ⟨k, h⟩)) (takenAfter v A' k) ((Fintype.equivFin γ).symm ⟨k, h⟩))
          (takenAfter v A' k)
      else takenAfter v A' k

-- The good taken in round `k` of the choosing sequence of `A'`.
noncomputable def pickAt (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι)
    (k : Fin (Fintype.card γ)) : γ :=
  pickFrom (v (A' k)) (takenAfter v A' k) ((Fintype.equivFin γ).symm k)

-- One round of the choosing sequence.
private theorem takenAfter_succ (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι) (k : ℕ) :
    takenAfter v A' (k + 1) =
      if h : k < Fintype.card γ then
        insert (pickFrom (v (A' ⟨k, h⟩)) (takenAfter v A' k) ((Fintype.equivFin γ).symm ⟨k, h⟩))
          (takenAfter v A' k)
      else takenAfter v A' k := by
  rw [takenAfter]

-- Round `k` adds its good to those taken.
theorem takenAfter_succ_eq_insert (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι)
    (k : Fin (Fintype.card γ)) :
    takenAfter v A' (k + 1) = insert (pickAt v A' k) (takenAfter v A' k) := by
  rw [takenAfter_succ]
  simp only [k.isLt, ↓reduceDIte, Fin.eta, pickAt]

-- After `k ≤ m` rounds, `k` goods are taken.
theorem card_takenAfter (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι) {k : ℕ}
    (hk : k ≤ Fintype.card γ) : #(takenAfter v A' k) = k := by
  induction k with
  | zero => simp [takenAfter]
  | succ k ih =>
      have hk' : k < Fintype.card γ := by omega
      have hcard := ih hk'.le
      have hne : (univ \ takenAfter v A' k).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
        intro hsub
        have := card_le_card hsub
        rw [card_univ] at this
        omega
      have hnot : pickAt v A' ⟨k, hk'⟩ ∉ takenAfter v A' k := (pickFrom_spec _ _ _ hne).1
      have hins := takenAfter_succ_eq_insert v A' ⟨k, hk'⟩
      simp only at hins
      rw [hins, card_insert_of_notMem hnot, hcard]

-- Before every round some good is left.
private theorem nonempty_sdiff_takenAfter (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι)
    (k : Fin (Fintype.card γ)) : (univ \ takenAfter v A' k).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
  intro hsub
  have h1 := card_le_card hsub
  rw [card_univ, card_takenAfter v A' k.isLt.le] at h1
  exact absurd k.isLt (not_lt.mpr h1)

-- The good of round `k` was not taken before, and is one of the agent's most valuable goods
-- among those left.
private theorem pickAt_spec (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι)
    (k : Fin (Fintype.card γ)) :
    pickAt v A' k ∉ takenAfter v A' k ∧
      ∀ g ∉ takenAfter v A' k, v (A' k) g ≤ v (A' k) (pickAt v A' k) :=
  pickFrom_spec _ _ _ (nonempty_sdiff_takenAfter v A' k)

-- The goods taken only grow.
private theorem takenAfter_mono (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι) {j k : ℕ}
    (hjk : j ≤ k) : takenAfter v A' j ⊆ takenAfter v A' k := by
  induction k, hjk using Nat.le_induction with
  | base => exact subset_rfl
  | succ k _ ih =>
      refine ih.trans ?_
      rw [takenAfter_succ]
      split_ifs
      · exact subset_insert _ _
      · exact subset_rfl

-- The good of round `j` is taken before every later round.
private theorem pickAt_mem_takenAfter (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι)
    (j : Fin (Fintype.card γ)) {k : ℕ} (hjk : (j : ℕ) < k) : pickAt v A' j ∈ takenAfter v A' k :=
  takenAfter_mono v A' hjk (by rw [takenAfter_succ_eq_insert]; exact mem_insert_self _ _)

-- Different rounds take different goods.
theorem pickAt_injective (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι) :
    Function.Injective (pickAt v A') := by
  intro j k h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hm := pickAt_mem_takenAfter v A' j (k := k) hlt
    rw [h] at hm
    exact (pickAt_spec v A' k).1 hm
  · have hm := pickAt_mem_takenAfter v A' k (k := j) hlt
    rw [← h] at hm
    exact (pickAt_spec v A' j).1 hm

-- The rounds take every good exactly once.
noncomputable def pickEquiv (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι) :
    Fin (Fintype.card γ) ≃ γ :=
  Equiv.ofBijective (pickAt v A')
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨pickAt_injective v A', by simp⟩)

-- The good taken in round `k` is worth at least the ordered value of the good `k` to its taker.
private theorem orderedValuation_le_pickAt (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι)
    (k : Fin (Fintype.card γ)) : orderedValuation v (A' k) k ≤ v (A' k) (pickAt v A' k) := by
  let T : Finset γ := (Iic k).map (sortingEquiv v (A' k)).toEmbedding
  have hT : #T = k + 1 := by simp [T, Fin.card_Iic]
  have hS : #(takenAfter v A' k) = k := card_takenAfter v A' k.isLt.le
  obtain ⟨t, htT, htS⟩ := exists_mem_notMem_of_card_lt_card (s := takenAfter v A' k) (t := T)
    (by omega)
  obtain ⟨j, hj, rfl⟩ := mem_map.mp htT
  have h1 : orderedValuation v (A' k) k ≤ orderedValuation v (A' k) j :=
    orderedValuation_antitone v (A' k) (mem_Iic.mp hj)
  exact h1.trans ((pickAt_spec v A' k).2 _ htS)

end ChoosingSequence

open ChoosingSequence

/-- **Choosing-sequence allocation.** Let agent $i$ value each good $g$ of a finite set $M$ of $m$
goods at a real number $v_i(g)$, and let $A'$ be an allocation of the goods $0, \dots, m - 1$ of
the ordered instance. The choosing sequence of $A'$ has $m$ rounds: in round $k$, for
$k = 0, \dots, m - 1$, the agent $A'(k)$, who receives the good $k$ in $A'$, takes one of her most
valuable goods of $M$ among those not yet taken: the first of them in a listing of the goods not
yet taken that depends only on which goods these are. The choosing-sequence allocation gives every
good of $M$ to the agent who took it.

Source: introduced here, for the picking protocol of the proof of Proposition 14 of
S. Bouveret and M. Lemaître, *Characterizing conflicts in fair division of indivisible goods using
a scale of criteria*, Autonomous Agents and Multi-Agent Systems 30(2) (2016), 259–290, with the
sequence of the agents who receive the objects $1, \dots, m$ of the ordered instance (numbering of
the authors' manuscript, the version read), and the choosing sequence of the proof of
Proposition 8 of U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair
allocations*, Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer,
2022, 355–372 (numbering of arXiv:2104.04977v2, the version read), which are stated there for
nonnegative weights, with ties broken arbitrarily (Bouveret and Lemaître, Section 3; Feige, Sapir
and Tauber, Introduction and Proposition 8). -/
noncomputable def choosingAllocation (v : ι → γ → ℝ) (A' : Fin (Fintype.card γ) → ι) : γ → ι :=
  fun g => A' ((pickEquiv v A').symm g)

-- The choosing-sequence allocation gives every agent at least her value in `A'`.
private theorem value_le_value_choosingAllocation [DecidableEq ι] (v : ι → γ → ℝ)
    (A' : Fin (Fintype.card γ) → ι) (i : ι) :
    value (orderedValuation v) A' i ≤ value v (choosingAllocation v A') i := by
  have h : value v (choosingAllocation v A') i = ∑ k ∈ bundle A' i, v i (pickAt v A' k) := by
    have := bundleValue_bundle_comp_symm v (pickEquiv v A') i A' i
    exact this
  rw [h]
  unfold value bundleValue
  refine sum_le_sum fun k hk => ?_
  have hki : A' k = i := (mem_filter.mp hk).2
  have := orderedValuation_le_pickAt v A' k
  rw [hki] at this
  exact this

/-! ### Main result -/

/-- **Reduction to ordered instances for the maximin share.** Let the agents form a nonempty finite
set $N$ and the goods a finite set $M$ of $m$ goods, and let agent $i$ value a bundle $S$ at
$v_i(S) = \sum_{g \in S} v_i(g)$, with real values $v_i(g)$. Let $\mu_i$ be agent $i$'s maximin
share: the maximum, over all allocations of the goods to the agents, of the smallest value $v_i(S)$
of a bundle $S$ of the allocation. Let $v'$ be the ordered instance, on the goods
$0, \dots, m - 1$, in which $v'_i(k)$ is the $(k + 1)$-th largest of agent $i$'s values. Then:
1. every agent's values in the ordered instance do not increase,
   $v'_i(0) \ge v'_i(1) \ge \dots \ge v'_i(m - 1)$, and they are her values in some order:
   $v'_i(k) = v_i(\sigma_i(k))$ for a bijection $\sigma_i$ from $\{0, \dots, m - 1\}$ to $M$;
2. every agent's maximin share is the same in both instances;
3. for every allocation $A'$ of the ordered instance, its choosing-sequence allocation $A$ of $M$
   gives every agent at least her value in $A'$: $v'_i(A'_i) \le v_i(A_i)$;
4. hence, for every real $\alpha$ and every allocation $A'$ of the ordered instance that gives
   every agent $i$ at least $\alpha \mu_i$, its choosing-sequence allocation also gives every
   agent $i$ at least $\alpha \mu_i$.
The choosing sequence has $m$ rounds, each of which lets one agent take a most valuable remaining
good.

Source's version: Bouveret and Lemaître take weights in $\mathbb{R}_+$ (Section 3) and show that
if the ordered instance has an allocation giving every agent her maximin share, then so does the
instance, by the picking protocol of the proof of Proposition 14, which makes every agent at least
as well off. Feige, Sapir and Tauber state 3 for nonnegative additive valuations
(Proposition 8). Garg and Taki state the reduction for $\alpha$-maximin-share allocations, with
$\alpha \in (0, 1)$ (Section 2.1.1, Lemma 3). Derived here: 1, 2 and 3 for real values of any sign,
and 4 for every real $\alpha$.

Source: S. Bouveret and M. Lemaître, *Characterizing conflicts in fair division of indivisible
goods using a scale of criteria*, Autonomous Agents and Multi-Agent Systems 30(2) (2016), 259–290,
Section 6.1.3, Proposition 14 and its proof, and Example 9 (numbering of the authors' manuscript,
the version read); U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair
allocations*, Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer,
2022, 355–372, Section 1.3, Proposition 8 and its proof (numbering of arXiv:2104.04977v2, the
version read); J. Garg and S. Taki, *An improved approximation algorithm for maximin shares*,
Artificial Intelligence 300 (2021), 103547, Section 2.1.1, Lemma 3 (arXiv:1903.00029v2, the version
read). -/
theorem ordered_instance_reduction [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (v : ι → γ → ℝ) :
    (∀ i, Antitone (orderedValuation v i) ∧
      ∃ σ : Fin (Fintype.card γ) ≃ γ, ∀ k, orderedValuation v i k = v i (σ k)) ∧
    (∀ i, maximinShare (orderedValuation v) i = maximinShare v i) ∧
    (∀ (A' : Fin (Fintype.card γ) → ι) (i : ι),
      value (orderedValuation v) A' i ≤ value v (choosingAllocation v A') i) ∧
    (∀ (α : ℝ) (A' : Fin (Fintype.card γ) → ι),
      (∀ i, α * maximinShare (orderedValuation v) i ≤ value (orderedValuation v) A' i) →
        ∀ i, α * maximinShare v i ≤ value v (choosingAllocation v A') i) := by
  have hmms : ∀ i, maximinShare (orderedValuation v) i = maximinShare v i := fun i =>
    maximinShare_eq_of_equiv v (orderedValuation v) (sortingEquiv v i) i fun _ => rfl
  refine ⟨fun i => ⟨orderedValuation_antitone v i, sortingEquiv v i, fun _ => rfl⟩, hmms,
    value_le_value_choosingAllocation v, fun α A' hA' i => ?_⟩
  rw [← hmms i]
  exact (hA' i).trans (value_le_value_choosingAllocation v A' i)

end MathlibExt.GameTheory.FairDivision.Indivisible
