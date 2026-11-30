/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover
import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverOddMultiple

/-!
# Odd combinations of disjoint parts of a perfect cover

For a perfect cover `S` of a finite abelian group of order `2^n`, disjoint subsets of `S` have
only zero as a common odd combination. In particular, an element of `S` outside a subset of `S`
is not an odd combination of that subset. The proof uses perfectness directly, without needing the
order of the group: rescale the active entries by odd integers and use uniqueness of subset sums.

## References

* John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power of 2*,
  Journal of Integer Sequences 28 (2025), Article 25.7.8, pp. 1–18, Theorem 15 (a), (b)
  (§2, p. 8). The odd-multiple replacement in its proof uses Theorem 10 (2) (§2, p. 6);
  the indexed form used here is `isPerfectMCover_cons_oddMultiple` (Lemma 11, §2, p. 6).
* `MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover` uses `Equiv.finsetCongr` to
  reindex cover counts (`coverCount_reindex`); here we reindex the bijective subset-sum map.
-/

namespace MetaMathlibExt

open PerfectSubsetSumCover

private theorem isPerfectMCover_one_iff_bijective_subsetSum {ι G : Type*} [Fintype ι]
    [AddCommGroup G] [DecidableEq G] {s : ι → G} :
    IsPerfectMCover 1 s ↔ Function.Bijective (fun I : Finset ι => ∑ i ∈ I, s i) := by
  rw [Function.bijective_iff_existsUnique]
  simp only [IsPerfectMCover, coverCount, Finset.card_eq_one_iff_existsUnique,
    Finset.mem_filter, Finset.mem_univ, true_and]

private theorem isPerfectMCover_one_comp_equiv_iff {ι κ G : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup G] [DecidableEq G] (e : ι ≃ κ) {s : κ → G} :
    IsPerfectMCover 1 (s ∘ e) ↔ IsPerfectMCover 1 s := by
  rw [isPerfectMCover_one_iff_bijective_subsetSum, isPerfectMCover_one_iff_bijective_subsetSum]
  have hsum : (fun I : Finset ι => ∑ i ∈ I, (s ∘ e) i) =
      (fun J : Finset κ => ∑ j ∈ J, s j) ∘ e.finsetCongr := by
    funext I
    simp [Equiv.finsetCongr_apply, Finset.sum_map]
  rw [hsum]
  exact Function.Bijective.of_comp_iff _ e.finsetCongr.bijective

-- Reindex the family with the replaced entry first, then undo the reindexing.
private theorem isPerfectMCover_one_update_odd {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G] {s : ι → G} (hs : IsPerfectMCover 1 s) (i : ι)
    {c : ℤ} (hc : Odd c) : IsPerfectMCover 1 (Function.update s i (c • s i)) := by
  let e₁ := (Fintype.equivFin {j : ι // j ≠ i}).symm
  let e := (finSuccEquiv _).trans ((Equiv.optionCongr e₁).trans (Equiv.optionSubtypeNe i))
  let t (j : Fin _) := s (e₁ j)
  have hcons : s ∘ e = Fin.cons (s i) t := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [e, t]
  have hupdate : Function.update s i (c • s i) ∘ e = Fin.cons (c • s i) t := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · change Function.update s i (c • s i) i = c • s i
      simp
    · simp [e, t, Equiv.optionCongr_apply, (e₁ j).property]
  have hhead : IsPerfectMCover (2 ^ 0) (Fin.cons (s i) t) := by
    simpa only [hcons, pow_zero] using (isPerfectMCover_one_comp_equiv_iff e).mpr hs
  have hscaled := isPerfectMCover_cons_oddMultiple hhead (b := c • s i) (by
    obtain ⟨k, rfl⟩ := hc
    exact ⟨k, rfl⟩)
  apply (isPerfectMCover_one_comp_equiv_iff e).mp
  simpa only [hupdate, pow_zero] using hscaled

private theorem isPerfectMCover_one_zsmul {ι G : Type*} [Fintype ι] [AddCommGroup G]
    [DecidableEq G] {s : ι → G} (hs : IsPerfectMCover 1 s) (c : ι → ℤ) (hc : ∀ i, Odd (c i)) :
    IsPerfectMCover 1 (fun i => c i • s i) := by
  classical
  have h (I : Finset ι) : IsPerfectMCover 1 (fun i => if i ∈ I then c i • s i else s i) := by
    induction I using Finset.induction_on with
    | empty => simpa using hs
    | @insert i I hi hI =>
      have heq : Function.update (fun j => if j ∈ I then c j • s j else s j) i (c i • s i) =
          (fun j => if j ∈ insert i I then c j • s j else s j) := by
        funext j
        by_cases hji : j = i <;> simp [hji]
      rw [← heq]
      simpa only [hi, ite_false] using isPerfectMCover_one_update_odd hI i (hc i)
  simpa using h Finset.univ

-- Drop the zero coefficients and lift the remaining support to the index type `S`.
private theorem sum_odd_support {G : Type*} [AddCommGroup G] [DecidableEq G] {S U : Finset G}
    (hU : U ⊆ S) {d : G → ℤ} {c : S → ℤ}
    (hc : ∀ i : S, (i : G) ∈ U → d i ≠ 0 → c i = d i) :
    (∑ i ∈ (U.filter fun x => d x ≠ 0).subtype (· ∈ S), c i • (i : G)) =
      ∑ x ∈ U, d x • x := by
  calc
    _ = ∑ i ∈ (U.filter fun x => d x ≠ 0).subtype (· ∈ S), d i • (i : G) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hiU, hid⟩ := Finset.mem_filter.mp (Finset.mem_subtype.mp hi)
      rw [hc i hiU hid]
    _ = ∑ x ∈ U.filter (fun x => d x ≠ 0), d x • x := by
      exact Finset.sum_subtype_of_mem (fun x => d x • x)
        (fun x hx => hU (Finset.mem_filter.mp hx).1)
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : d x = 0 <;> simp [hx]

private theorem oddCombinations_inter_eq_singleton {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S A B : Finset G} (hS : IsPerfectCover S) (hA : A ⊆ S) (hB : B ⊆ S) (hAB : Disjoint A B) :
    oddCombinations A ∩ oddCombinations B = {0} := by
  ext g
  constructor
  · rintro ⟨⟨a, ha, hga⟩, ⟨b, hb, hgb⟩⟩
    let I := (A.filter fun x => a x ≠ 0).subtype (· ∈ S)
    let J := (B.filter fun x => b x ≠ 0).subtype (· ∈ S)
    let c (i : S) : ℤ :=
      if i ∈ I then a i else if i ∈ J then b i else 1
    have hc (i : S) : Odd (c i) := by
      by_cases hi : i ∈ I
      · obtain ⟨hiA, hia⟩ := Finset.mem_filter.mp (Finset.mem_subtype.mp hi)
        simpa only [c, ite_eq_left hi] using (ha i hiA).resolve_left hia
      · by_cases hj : i ∈ J
        · obtain ⟨hiB, hib⟩ := Finset.mem_filter.mp (Finset.mem_subtype.mp hj)
          simpa only [c, ite_eq_right hi, ite_eq_left hj] using (hb i hiB).resolve_left hib
        · simp [c, hi, hj]
    have hd : Disjoint I J := Finset.disjoint_left.mpr fun _ hi hj =>
      Finset.disjoint_left.mp hAB (Finset.mem_filter.mp (Finset.mem_subtype.mp hi)).1
        (Finset.mem_filter.mp (Finset.mem_subtype.mp hj)).1
    have hsumI : (∑ i ∈ I, c i • (i : G)) = g := by
      rw [hga]
      exact sum_odd_support hA fun i hi hia => ite_eq_left
        (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hi, hia⟩))
    have hsumJ : (∑ i ∈ J, c i • (i : G)) = g := by
      rw [hgb]
      apply sum_odd_support hB
      intro i hi hib
      have hj : i ∈ J := Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hi, hib⟩)
      have hni : i ∉ I := fun h => Finset.disjoint_left.mp hd h hj
      simp [c, hni, hj]
    have hinj := (isPerfectMCover_one_iff_bijective_subsetSum.mp
      (isPerfectMCover_one_zsmul hS c hc)).1
    have heq : I = J := hinj (hsumI.trans hsumJ.symm)
    have hI : I = ∅ := by simpa only [← heq, Finset.disjoint_self_iff_empty] using hd
    simpa only [hI, Finset.sum_empty, Set.mem_singleton_iff] using hsumI.symm
  · intro hg
    rw [Set.mem_singleton_iff] at hg
    subst g
    exact ⟨zero_mem_oddCombinations A, zero_mem_oddCombinations B⟩

/-- **Odd combinations of disjoint parts of a perfect cover.** Let $G$ be an abelian group of
order $2^n$ and $S$ a perfect cover of $G$. For a finite $A \subseteq G$, let $\mathcal{T}(A)$ be
the set of combinations $\sum_{x \in A} c_x x$ in which every integer coefficient $c_x$ is $0$
or odd. Then: (a) for disjoint $A, B \subseteq S$, $\mathcal{T}(A) \cap \mathcal{T}(B) = \{0\}$;
(b) if $A \subseteq S$ and $s \in S \setminus A$, then $s \notin \mathcal{T}(A)$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 15 (a), (b)
(`jis-2025-25.7.8-thm-15`). -/
public theorem oddCombinations_inter_of_isPerfectCover {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G] {n : ℕ} (hG : Fintype.card G = 2 ^ n) {S : Finset G}
    (hS : IsPerfectCover S) :
    (∀ A B : Finset G, A ⊆ S → B ⊆ S → Disjoint A B →
      oddCombinations A ∩ oddCombinations B = {0}) ∧
    ∀ A : Finset G, A ⊆ S → ∀ s ∈ S, s ∉ A → s ∉ oddCombinations A := by
  classical
  -- The source's order hypothesis is retained; perfectness alone suffices for the argument.
  have _ := hG
  refine ⟨fun _ _ => oddCombinations_inter_eq_singleton hS, ?_⟩
  intro A hA s hs hnot hsA
  have hinter := oddCombinations_inter_eq_singleton hS hA
    (Finset.singleton_subset_iff.mpr hs) (Finset.disjoint_singleton_right.mpr hnot)
  have hmem : s ∈ oddCombinations A ∩ oddCombinations {s} :=
    ⟨hsA, mem_oddCombinations_of_mem (Finset.mem_singleton_self s)⟩
  rw [hinter, Set.mem_singleton_iff] at hmem
  let i : S := ⟨s, hs⟩
  have hinj := (isPerfectMCover_one_iff_bijective_subsetSum.mp hS).1
  have heq : ({i} : Finset S) = ∅ := hinj (by simpa [i] using hmem)
  exact Finset.singleton_ne_empty _ heq

end MetaMathlibExt
