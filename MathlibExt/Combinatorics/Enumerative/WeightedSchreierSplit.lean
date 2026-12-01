/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeightedSchreier

/-!
# Splitting weighted Schreier sets at the zero-weight element

## References

* Hùng Việt Chu and Zachary Louis Vasseur, *Weighted Schreier-type Sets and the
  Fibonacci Sequence*, The Fibonacci Quarterly 62 (2024), no. 4, pp. 305–315.
  See the alternative proof of Theorem 1.1 (p. 308) for the split at the zero-weight element
  on the diagonal. https://www.mathstat.dal.ca/FQ/Papers/62-4/chu08302024rev.pdf
-/

namespace MetaMathlibExt

open Finset

/-- **Splitting at the zero-weight element.** For `1 ≤ k ≤ n`, count the nonmaximal Schreier
subsets of `[1,n]` that omit `k`. They contribute once as they are, and once more with `k` inserted
if their cardinality is strictly less than `k`. -/
public theorem weightedSchreierCount_eq_card_omit_add_card_insert {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    let gap := ((Icc 1 n).erase k).powerset.filter fun E ↦ ∀ m ∈ E, E.card < m
    weightedSchreierCount k n = gap.card + (gap.filter fun E ↦ E.card < k).card := by
  dsimp only
  let F := (Icc 1 n).powerset.filter fun E ↦ ∀ m ∈ E, (E.erase k).card < m
  let G := ((Icc 1 n).erase k).powerset.filter fun E ↦ ∀ m ∈ E, E.card < m
  have hkI : k ∈ Icc 1 n := mem_Icc.mpr ⟨hk, hkn⟩
  have hnot {E : Finset ℕ} (hE : E ∈ G) : k ∉ E := by
    exact fun hkE ↦ (notMem_erase _ _) (mem_powerset.mp (mem_filter.mp hE).1 hkE)
  have hOmit : F.filter (fun E ↦ k ∉ E) = G := by
    ext E
    simp only [F, G, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hlt⟩, hne⟩
      exact ⟨fun m hm ↦ mem_erase.mpr ⟨fun he ↦ hne (he ▸ hm), hsub hm⟩,
        by simpa only [erase_eq_of_notMem hne] using hlt⟩
    · rintro ⟨hsub, hlt⟩
      have hne : k ∉ E := fun he ↦ (notMem_erase _ _) (hsub he)
      exact ⟨⟨fun m hm ↦ mem_of_mem_erase (hsub hm),
        by simpa only [erase_eq_of_notMem hne] using hlt⟩, hne⟩
  have hInsert : (G.filter fun E ↦ E.card < k).card = (F.filter fun E ↦ k ∈ E).card := by
    apply card_bij (fun E _ ↦ insert k E)
    · intro E hE
      obtain ⟨hG, hcard⟩ := mem_filter.mp hE
      obtain ⟨hsub, hlt⟩ := mem_filter.mp hG
      refine mem_filter.mpr ⟨?_, mem_insert_self k E⟩
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
      · intro m hm
        rcases mem_insert.mp hm with rfl | hm
        · exact hkI
        · exact mem_of_mem_erase (mem_powerset.mp hsub hm)
      · intro m hm
        rw [erase_insert (hnot hG)]
        rcases mem_insert.mp hm with rfl | hm
        · exact hcard
        · exact hlt m hm
    · intro E hE D hD heq
      exact (erase_insert (hnot (mem_filter.mp hE).1)).symm.trans
        ((congrArg (fun S : Finset ℕ ↦ S.erase k) heq).trans
          (erase_insert (hnot (mem_filter.mp hD).1)))
    · intro E hE
      obtain ⟨hF, hkE⟩ := mem_filter.mp hE
      obtain ⟨hsub, hlt⟩ := mem_filter.mp hF
      refine ⟨E.erase k, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, hlt k hkE⟩,
        insert_erase hkE⟩
      · intro m hm
        exact mem_erase.mpr ⟨ne_of_mem_erase hm, mem_powerset.mp hsub (mem_of_mem_erase hm)⟩
      · intro m hm
        exact hlt m (mem_of_mem_erase hm)
  simp only [weightedSchreierCount, filter_ne']
  change F.card = G.card + (G.filter fun E ↦ E.card < k).card
  rw [hInsert, ← hOmit, Nat.add_comm, card_filter_add_card_filter_not]

open Finset in
/-- **Diagonal weighted Schreier counts.** For every natural number $n \ge 1$, the weighted
Schreier count satisfies $a_{n,n} = 2F_n$, where $F_n$ is the $n$-th Fibonacci number
($F_0 = 0$, $F_1 = 1$).

Source: Hùng Việt Chu and Zachary Louis Vasseur, *Weighted Schreier-type Sets and the
Fibonacci Sequence*, The Fibonacci Quarterly 62 (2024), no. 4, Theorem 1.1
(`fq-2024-chu08302024rev-thm-1.1`). -/
public theorem weightedSchreierCount_diag {n : ℕ} (hn : 1 ≤ n) :
    weightedSchreierCount n n = 2 * Nat.fib n := by
  rw [weightedSchreierCount_eq_card_omit_add_card_insert hn le_rfl]
  have hI : (Icc 1 n).erase n = Icc 1 (n - 1) := by
    ext x
    simp only [mem_erase, mem_Icc]
    omega
  rw [hI]
  let G := (Icc 1 (n - 1)).powerset.filter fun E ↦ ∀ m ∈ E, E.card < m
  change G.card + (G.filter fun E ↦ E.card < n).card = _
  have hlt : n - 1 < n := by omega
  have hAll : (G.filter fun E ↦ E.card < n) = G := by
    apply filter_eq_self.mpr
    intro E hE
    have hsub := mem_powerset.mp (mem_filter.mp hE).1
    exact (card_le_card hsub).trans_lt (by simpa [Nat.card_Icc] using hlt)
  -- The smaller board omits the zero-weight element, so its weight is the ordinary cardinality.
  have hG : G.card = weightedSchreierCount n (n - 1) := by
    unfold weightedSchreierCount
    apply congrArg Finset.card
    dsimp only [G]
    apply filter_congr
    intro E hE
    have hnot : n ∉ E := fun h ↦ hlt.not_ge (mem_Icc.mp (mem_powerset.mp hE h)).2
    simp only [filter_ne', erase_eq_of_notMem hnot]
  rw [hAll, hG, weightedSchreierCount_of_lt hlt, Nat.sub_add_cancel hn, two_mul]

end MetaMathlibExt
