/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverOddMultiple

/-!
# Elements of order two among odd combinations

In a finite abelian group of order a power of two, let `A` be a subset of a perfect cover,
with no element of additive order two. Its odd combinations contain either zero or at least two
such elements. Replacing cover entries by odd multiples rules out nontrivial odd combinations
summing to zero. Adding the order-two multiple of an entry with an odd coefficient then gives a
distinct nonzero element of order two.

## References

* John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power of 2*,
  Journal of Integer Sequences 28 (2025), Article 25.7.8, pp. 1–18, Lemma 18 (pp. 9–10).
  The zero-sum step uses the odd replacements from the proof of Theorem 15(a) (p. 8) and
  uses Lemma 11 (p. 6) via `isPerfectMCover_cons_oddMultiple` in
  `MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverOddMultiple`.
* Reindexing uses `coverCount_reindex` from
  `MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover`.
-/

namespace MetaMathlibExt

open PerfectSubsetSumCover

/-- **Odd replacement in an indexed perfect cover.** In a finite indexed perfect $1$-cover
of an abelian group, replacing one entry by an odd integer multiple of itself preserves
perfectness.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Theorem 10, (1) ⇒ (2) (p. 6),
for an indexed family (Lemma 11 with `k = 0`). The paper's `|G| = 2^n` and family length are
not needed. -/
public theorem isPerfectMCover_one_update_zsmul_odd {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G] {s : ι → G} (hs : IsPerfectMCover 1 s) (i : ι)
    {c : ℤ} (hc : Odd c) : IsPerfectMCover 1 (Function.update s i (c • s i)) := by
  let _ : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ι)).ne'
  let e₀ : Fin (k + 1) ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  let e : Fin (k + 1) ≃ ι := (Equiv.swap 0 (e₀.symm i)).trans e₀
  have he : e 0 = i := by simp [e]
  let t : Fin k → G := fun j => s (e j.succ)
  have hcons : s ∘ e = Fin.cons (s i) t := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [he]
    · simp [t]
  have hupdate : Function.update s i (c • s i) ∘ e = Fin.cons (c • s i) t := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [he]
    · have hne : e l.succ ≠ i := by
        rw [← he]
        exact fun h => Fin.succ_ne_zero _ (e.injective h)
      simp [hne, t]
  have hbase : IsPerfectMCover (2 ^ 0) (Fin.cons (s i) t) := by
    intro g
    rw [← hcons, coverCount_reindex]
    exact hs g
  have hscaled := isPerfectMCover_cons_oddMultiple hbase (b := c • s i) (by
    obtain ⟨j, hj⟩ := hc
    exact ⟨j, by rw [hj, two_mul]⟩)
  intro g
  rw [← coverCount_reindex e, hupdate]
  exact hscaled g

private theorem eq_empty_of_sum_eq_zero_in_perfectCover {ι G : Type*} [Fintype ι] [AddCommGroup G]
    [DecidableEq G] {s : ι → G} (hs : IsPerfectMCover 1 s) {T : Finset ι}
    (hT : ∑ i ∈ T, s i = 0) : T = ∅ := by
  have hcard : (Finset.univ.filter fun U : Finset ι => ∑ i ∈ U, s i = 0).card ≤ 1 := (hs 0).le
  exact (Finset.card_le_one_iff.mp hcard) (by simp [hT]) (by simp)

-- Make each nonzero coefficient a cover entry, and compare its support with the empty set.
private theorem oddCombination_ne_zero_of_nonzero_coeff {G : Type*}
    [AddCommGroup G] [DecidableEq G] {S A : Finset G} (hS : IsPerfectCover S) (hA : A ⊆ S)
    {c : G → ℤ} (hc : ∀ y ∈ A, c y = 0 ∨ Odd (c y)) {x : G} (hx : x ∈ A) (hcx : c x ≠ 0) :
    ∑ y ∈ A, c y • y ≠ 0 := by
  let B := A.filter fun y => c y ≠ 0
  let T := B.subtype (· ∈ S)
  have hscaled (U : Finset S) (hU : U ⊆ T) :
      IsPerfectMCover 1 (fun i : S => if i ∈ U then c i • (i : G) else (i : G)) := by
    induction U using Finset.induction_on with
    | empty => simpa [IsPerfectCover] using hS
    | @insert i U hi ih =>
      have hmem := Finset.mem_filter.mp (Finset.mem_subtype.mp (hU (Finset.mem_insert_self i U)))
      have hodd := (hc i hmem.1).resolve_left hmem.2
      have hprev := ih (Finset.Subset.trans (Finset.subset_insert i U) hU)
      have hnew := isPerfectMCover_one_update_zsmul_odd hprev i hodd
      convert hnew using 1
      funext j
      by_cases hji : j = i
      · subst j
        simp [hi]
      · simp [hji]
  intro hzero
  have hfilter : ∑ y ∈ B, c y • y = ∑ y ∈ A, c y • y := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro y hy hyB
    have : c y = 0 := by simpa [B, hy] using hyB
    simp [this]
  have hsum : ∑ i ∈ T, (if i ∈ T then c i • (i : G) else (i : G)) = 0 := by
    calc
      _ = ∑ i ∈ T, c i • (i : G) := Finset.sum_congr rfl fun i hi => by simp [hi]
      _ = ∑ y ∈ B, c y • y := by
        exact Finset.sum_subtype_of_mem (fun y => c y • y)
          (fun _ hy => hA (Finset.mem_filter.mp hy).1)
      _ = 0 := hfilter.trans hzero
  have hempty := eq_empty_of_sum_eq_zero_in_perfectCover (hscaled T (Finset.Subset.refl T)) hsum
  have hxT : (⟨x, hA hx⟩ : S) ∈ T := Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hx, hcx⟩)
  simp [hempty] at hxT

/-- **Elements of order two among odd combinations of part of a perfect cover.** Let $G$ be an
abelian group of order $2^n$, let $S$ be a perfect cover of $G$, and let $A \subseteq S$ contain
no element of order $2$. Let $\mathcal{T}(A)$ be the set of combinations $\sum_{x \in A} c_x x$ in
which every integer coefficient $c_x$ is $0$ or odd. Then $\mathcal{T}(A)$ does not contain
exactly one element of order $2$: it contains none or at least two.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Lemma 18
(`jis-2025-25.7.8-lem-18`). "No elements of order `2`, or at least two" is stated as "not
exactly one". -/
public theorem not_existsUnique_addOrderOf_two_mem_oddCombinations {G : Type*}
    [AddCommGroup G] [DecidableEq G] [Fintype G] {n : ℕ} (hG : Fintype.card G = 2 ^ n)
    {S A : Finset G} (hS : IsPerfectCover S) (hA : A ⊆ S) (hA2 : ∀ x ∈ A, addOrderOf x ≠ 2) :
    ¬ ∃! h : G, h ∈ oddCombinations A ∧ addOrderOf h = 2 := by
  rintro ⟨h, ⟨hh, ho⟩, hunique⟩
  obtain ⟨c, hc, hsum⟩ := hh
  have hhne : h ≠ 0 := by
    rintro rfl
    simp at ho
  obtain ⟨x, hx, hcx⟩ : ∃ x ∈ A, c x ≠ 0 := by
    by_contra! hz
    apply hhne
    rw [hsum]
    exact Finset.sum_eq_zero fun x hx => by simp [hz x hx]
  have hxne : x ≠ 0 := by
    intro hz
    have hempty := eq_empty_of_sum_eq_zero_in_perfectCover hS
      (T := {⟨x, hA hx⟩}) (by simpa using hz)
    simp at hempty
  have hdiv : addOrderOf x ∣ 2 ^ n := hG ▸ addOrderOf_dvd_card
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · exact hxne (AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hk))
    · exact hA2 x hx (by simpa using hk)
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 2 := ⟨k - 2, by omega⟩
  let d : ℕ := 2 ^ (j + 1)
  have hd : 2 * d = addOrderOf x := by rw [hk, pow_succ']
  have hdpos : 0 < d := pow_pos (by decide) _
  have hdne : d • x ≠ 0 := by
    intro hz
    apply Nat.not_dvd_of_pos_of_lt hdpos (show d < addOrderOf x by omega)
    exact addOrderOf_dvd_of_nsmul_eq_zero hz
  have hdeven : Even (d : ℤ) := by
    dsimp [d]
    rw [pow_succ']
    exact even_two.mul_right _
  let c' := Function.update c x (c x + (d : ℤ))
  have hc'x : Odd (c' x) := by
    simpa [c'] using ((hc x hx).resolve_left hcx).add_even hdeven
  have hc' (y : G) (hy : y ∈ A) : c' y = 0 ∨ Odd (c' y) := by
    by_cases hyx : y = x
    · subst y
      exact Or.inr hc'x
    · simpa [c', hyx] using hc y hy
  have hsum' : h + d • x = ∑ y ∈ A, c' y • y := by
    have herase : ∑ y ∈ A.erase x, c' y • y = ∑ y ∈ A.erase x, c y • y := by
      exact Finset.sum_congr rfl fun y hy => by simp [c', Finset.ne_of_mem_erase hy]
    rw [hsum, ← Finset.sum_erase_add A (fun y => c y • y) hx,
      ← Finset.sum_erase_add A (fun y => c' y • y) hx, herase]
    simp [c', add_zsmul, add_assoc]
  have hnew_ne : h + d • x ≠ 0 := by
    rw [hsum']
    apply oddCombination_ne_zero_of_nonzero_coeff hS hA hc' hx
    intro hz
    simp [hz] at hc'x
  have hnew_order : addOrderOf (h + d • x) = 2 := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply addOrderOf_eq_prime _ hnew_ne
    have hh2 : (2 : ℕ) • h = 0 := ho ▸ addOrderOf_nsmul_eq_zero h
    rw [nsmul_add, hh2, ← mul_smul, hd, addOrderOf_nsmul_eq_zero, add_zero]
  exact hdne (add_left_cancel ((hunique (h + d • x) ⟨⟨c', hc', hsum'⟩, hnew_order⟩).trans
    (add_zero h).symm))

end MetaMathlibExt
