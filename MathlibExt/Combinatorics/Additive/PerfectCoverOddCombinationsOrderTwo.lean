/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCover
public import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverOddMultiple
import Mathlib.Data.Nat.Find
import MathlibExt.Combinatorics.Additive.PerfectCoverOddCombinations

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
  The zero-sum step uses the odd replacements from the proof of Theorem 15(a) (p. 8), via
  `isPerfectMCover_one_zsmul` in
  `MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverOddMultiple`.
-/

namespace MetaMathlibExt

open PerfectSubsetSumCover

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
  let d (i : S) : ℤ := if i ∈ T then c i else 1
  have hd (i : S) : Odd (d i) := by
    by_cases hi : i ∈ T
    · obtain ⟨hiA, hic⟩ := Finset.mem_filter.mp (Finset.mem_subtype.mp hi)
      simpa only [d, ite_eq_left hi] using (hc i hiA).resolve_left hic
    · simp [d, hi]
  have hscaled := isPerfectMCover_one_zsmul hS d hd
  intro hzero
  have hfilter : ∑ y ∈ B, c y • y = ∑ y ∈ A, c y • y := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro y hy hyB
    have : c y = 0 := by simpa [B, hy] using hyB
    simp [this]
  have hsum : ∑ i ∈ T, d i • (i : G) = 0 := by
    calc
      _ = ∑ i ∈ T, c i • (i : G) := Finset.sum_congr rfl fun i hi => by simp [d, hi]
      _ = ∑ y ∈ B, c y • y := by
        exact Finset.sum_subtype_of_mem (fun y => c y • y)
          (fun _ hy => hA (Finset.mem_filter.mp hy).1)
      _ = 0 := hfilter.trans hzero
  have hempty := eq_empty_of_sum_eq_zero_in_perfectCover hscaled hsum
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


-- A subset sum is the odd combination with coefficients zero or one.
private theorem mem_oddCombinations_of_isPerfectCover {G : Type*}
    [AddCommGroup G] [DecidableEq G] {S : Finset G} (hS : IsPerfectCover S) (g : G) :
    g ∈ oddCombinations S := by
  classical
  let s : S → G := Subtype.val
  let C : Finset (Finset S) := Finset.univ.filter fun I => ∑ i ∈ I, s i = g
  have hcard : C.card = 1 := hS g
  obtain ⟨I, hI⟩ := Finset.card_eq_one.mp hcard
  have hmem : I ∈ C := by rw [hI]; simp
  have hsum := (Finset.mem_filter.mp hmem).2
  let e : S ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let B := I.map e
  have hBS : B ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact i.property
  let c (x : G) : ℤ := if x ∈ B then 1 else 0
  refine ⟨c, fun x _ => by by_cases hx : x ∈ B <;> simp [c, hx], ?_⟩
  have hs : (∑ x ∈ B, c x • x) = ∑ x ∈ S, c x • x := by
    apply Finset.sum_subset hBS
    intro x _ hx
    simp [c, hx]
  rw [← hs]
  calc
    g = ∑ i ∈ I, s i := hsum.symm
    _ = ∑ x ∈ B, x := by simp [B, s, e, Finset.sum_map]
    _ = ∑ x ∈ B, c x • x := Finset.sum_congr rfl fun x hx => by simp [c, hx]

-- Each cover entry whose order is not two has an even multiple of order two.
private theorem exists_even_halfOrder {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] {n : ℕ} (hG : Fintype.card G = 2 ^ n) {S : Finset G}
    (hS : IsPerfectCover S) {x : G} (hx : x ∈ S) (hno : addOrderOf x ≠ 2) :
    ∃ d : ℕ, Even (d : ℤ) ∧ addOrderOf (d • x) = 2 := by
  have hxne : x ≠ 0 := by
    intro hz
    have h := eq_empty_of_sum_eq_zero_in_perfectCover hS (T := {⟨x, hx⟩}) (by simpa using hz)
    simp at h
  have hdiv : addOrderOf x ∣ 2 ^ n := hG ▸ addOrderOf_dvd_card
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · exact hxne (AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hk))
    · exact hno (by simpa using hk)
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
  refine ⟨d, hdeven, ?_⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply addOrderOf_eq_prime _ hdne
  rw [← mul_smul, hd, addOrderOf_nsmul_eq_zero]

-- If an allowed combination is an even multiple of one entry, its coefficient
-- at that entry is zero. Otherwise subtracting the even multiple gives an odd
-- combination with nonempty support that equals zero, contradicting perfectness.
private theorem eq_zero_coeff_of_even_multiple {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S A : Finset G} (hS : IsPerfectCover S) (hA : A ⊆ S)
    {c : G → ℤ} (hc : ∀ x ∈ A, c x = 0 ∨ Odd (c x)) {x : G} (hx : x ∈ A) {d : ℕ}
    (hd : Even (d : ℤ)) (he : d • x = ∑ y ∈ A, c y • y) : c x = 0 := by
  by_contra hn
  let c' := Function.update c x (c x - (d : ℤ))
  have hcx : Odd (c' x) := by
    simpa [c'] using ((hc x hx).resolve_left hn).sub_even hd
  have hc' (y : G) (hy : y ∈ A) : c' y = 0 ∨ Odd (c' y) := by
    by_cases hyx : y = x
    · subst y
      exact Or.inr hcx
    · simpa [c', hyx] using hc y hy
  have hneq : c' x ≠ 0 := by
    intro hz
    simp [hz] at hcx
  apply (oddCombination_ne_zero_of_nonzero_coeff hS hA hc' hx hneq)
  have herase : ∑ y ∈ A.erase x, c' y • y = ∑ y ∈ A.erase x, c y • y := by
    exact Finset.sum_congr rfl fun y hy => by simp [c', Finset.ne_of_mem_erase hy]
  have hsum : ∑ y ∈ A, c' y • y = (∑ y ∈ A, c y • y) - d • x := by
    rw [← Finset.sum_erase_add A (fun y => c' y • y) hx,
      ← Finset.sum_erase_add A (fun y => c y • y) hx, herase]
    simp only [c', Function.update_self, sub_zsmul, add_sub_assoc]
    simp [sub_eq_add_neg]
  rw [hsum, ← he, sub_self]

open scoped Classical in
private theorem card_orderTwo_oddCombinations_ge_two {G : Type*}
    [AddCommGroup G] [DecidableEq G] [Fintype G] {n : ℕ} (hG : Fintype.card G = 2 ^ n)
    {S A : Finset G} (hS : IsPerfectCover S) (hA : A ⊆ S)
    (hno : ∀ x ∈ A, addOrderOf x ≠ 2) {g : G}
    (hg : g ∈ oddCombinations A) (ho : addOrderOf g = 2)
    (Q : Finset G) (hQ : ∀ x : G, x ∈ Q ↔ addOrderOf x = 2) :
    2 ≤ (Q.filter fun x => x ∈ oddCombinations A).card := by
  classical
  have hp : ∃ x : G, (x ∈ oddCombinations A ∧ addOrderOf x = 2) ∧ x ≠ g := by
    by_contra h
    refine not_existsUnique_addOrderOf_two_mem_oddCombinations hG hS hA hno
      ⟨g, ⟨hg, ho⟩, ?_⟩
    intro y hy
    by_contra hne
    exact h ⟨y, hy, hne⟩
  obtain ⟨x, ⟨hx, hxo⟩, hne⟩ := hp
  calc
    2 = ({x, g} : Finset G).card := by simp [hne]
    _ ≤ (Q.filter fun x => x ∈ oddCombinations A).card := by
      apply Finset.card_le_card
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hr
      · exact Finset.mem_filter.mpr ⟨(hQ _).2 hxo, hx⟩
      · obtain rfl := Finset.mem_singleton.mp hr
        exact Finset.mem_filter.mpr ⟨(hQ _).2 ho, hg⟩

-- At most three ambient involutions suffice. If the cover omitted all of them, a
-- minimal part carrying one involution and its complement would each carry two.
private theorem exists_orderTwo_of_isPerfectCover_of_card_le_three {G : Type*}
    [AddCommGroup G] [DecidableEq G] [Fintype G] {n : ℕ} (hG : Fintype.card G = 2 ^ n)
    {S : Finset G} (hS : IsPerfectCover S) (hex : ∃ g : G, addOrderOf g = 2)
    (hmax : (Finset.univ.filter fun x : G => addOrderOf x = 2).card ≤ 3) :
    ∃ x ∈ S, addOrderOf x = 2 := by
  classical
  by_contra! hno
  let Q : Finset G := Finset.univ.filter fun x => addOrderOf x = 2
  have hQ (x : G) : x ∈ Q ↔ addOrderOf x = 2 := by simp [Q]
  let Good (k : ℕ) : Prop :=
    ∃ A : Finset G, A ⊆ S ∧ A.card = k ∧ ∃ g ∈ oddCombinations A, addOrderOf g = 2
  obtain ⟨g₀, hg₀⟩ := hex
  have hexists : ∃ k, Good k :=
    ⟨S.card, S, Finset.Subset.refl S, rfl, g₀, mem_oddCombinations_of_isPerfectCover hS g₀, hg₀⟩
  obtain ⟨A, hA, hcardA, a, ha, hao⟩ := Nat.find_spec hexists
  have hmin {x : G} (hx : x ∈ A) {g : G} (hg : g ∈ oddCombinations (A.erase x))
      (hgo : addOrderOf g = 2) : False := by
    have hle := Nat.find_min' hexists
      ⟨A.erase x, (Finset.erase_subset _ _).trans hA, rfl, g, hg, hgo⟩
    exact (Finset.card_erase_lt_of_mem hx).not_ge (hcardA.trans_le hle)
  have hAne : A.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, oddCombinations_empty, Set.mem_singleton_iff]
      at ha
    simp [ha] at hao
  have hfresh {x : G} (hx : x ∈ A) {d : ℕ} (hd : Even (d : ℤ)) (hdo : addOrderOf (d • x) = 2) :
      d • x ∉ oddCombinations A := by
    rintro ⟨c, hc, he⟩
    have hzero := eq_zero_coeff_of_even_multiple hS hA hc hx hd he
    have he' : d • x = ∑ y ∈ A.erase x, c y • y := by
      rw [he, ← Finset.sum_erase_add A (fun y => c y • y) hx, hzero, zero_zsmul, add_zero]
    exact hmin hx ⟨c, fun y hy => hc y (Finset.mem_of_mem_erase hy), he'⟩ hdo
  let IQ := Q.filter fun x => x ∈ oddCombinations A
  let R := Q \ IQ
  have hiq : 2 ≤ IQ.card :=
    card_orderTwo_oddCombinations_ge_two hG hS hA (fun x hx => hno x (hA hx)) ha hao Q hQ
  have hR : R.card ≤ 1 := by
    change (Q \ IQ).card ≤ 1
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    change Q.card - IQ.card ≤ 1
    change Q.card ≤ 3 at hmax
    omega
  have hrmem {x : G} (hx : x ∈ A) {d : ℕ} (hd : Even (d : ℤ))
      (hdo : addOrderOf (d • x) = 2) : d • x ∈ R := by
    refine Finset.mem_sdiff.mpr ⟨(hQ _).2 hdo, ?_⟩
    exact fun h => hfresh hx hd hdo (Finset.mem_filter.mp h).2
  obtain ⟨x₀, hx₀⟩ := hAne
  obtain ⟨d₀, hd₀, hd₀o⟩ := exists_even_halfOrder hG hS (hA hx₀) (hno x₀ (hA hx₀))
  let y := d₀ • x₀
  have hy : y ∈ R := hrmem hx₀ hd₀ hd₀o
  obtain ⟨c, hc, hcSum⟩ := mem_oddCombinations_of_isPerfectCover hS y
  have hcA (x : G) (hx : x ∈ A) : c x = 0 := by
    obtain ⟨d, hd, hdo⟩ := exists_even_halfOrder hG hS (hA hx) (hno x (hA hx))
    have he : d • x = y := Finset.card_le_one_iff.mp hR (hrmem hx hd hdo) hy
    exact eq_zero_coeff_of_even_multiple hS (Finset.Subset.refl S) hc (hA hx) hd
      (he.trans hcSum)
  let B := S \ A
  have hB : B ⊆ S := Finset.sdiff_subset
  have hyB : y ∈ oddCombinations B := by
    refine ⟨c, fun x hx => hc x (hB hx), ?_⟩
    rw [hcSum]
    symm
    apply Finset.sum_subset hB
    intro x hxS hnot
    have hxA : x ∈ A := by
      by_contra hxA
      exact hnot (Finset.mem_sdiff.mpr ⟨hxS, hxA⟩)
    simp [hcA x hxA]
  let JQ := Q.filter fun x => x ∈ oddCombinations B
  have hjq : 2 ≤ JQ.card :=
    card_orderTwo_oddCombinations_ge_two hG hS hB (fun x hx => hno x (hB hx)) hyB hd₀o Q hQ
  have hAB : Disjoint A B := by
    exact Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  have hdisj : Disjoint IQ JQ := by
    apply Finset.disjoint_left.mpr
    intro x hx hy'
    have hxI := Finset.mem_filter.mp hx
    have hyJ := Finset.mem_filter.mp hy'
    have hpair : x ∈ oddCombinations A ∩ oddCombinations B := ⟨hxI.2, hyJ.2⟩
    rw [(oddCombinations_inter_of_isPerfectCover hG hS).1 A B hA hB hAB,
      Set.mem_singleton_iff] at hpair
    have ho := (hQ x).1 hxI.1
    simp [hpair] at ho
  have hbound : (IQ ∪ JQ).card ≤ Q.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint hdisj] at hbound
  change Q.card ≤ 3 at hmax
  omega

private def zmodHalf (k : ℕ) : ZMod (2 ^ k) := (2 ^ (k - 1) : ℕ)

private theorem two_nsmul_zmodHalf (k : ℕ) : (2 : ℕ) • zmodHalf k = 0 := by
  cases k with
  | zero => decide +kernel
  | succ k =>
    have h : ((2 * 2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
      apply (ZMod.natCast_eq_zero_iff _ _).2
      rw [pow_succ']
    simpa only [zmodHalf, Nat.succ_sub_one, two_mul, Nat.cast_add, two_nsmul] using h

private theorem zmodHalf_ne_zero {k : ℕ} (hk : 0 < k) : zmodHalf k ≠ 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  intro h
  have h' : ((2 ^ j : ℕ) : ZMod (2 ^ (j + 1))) = 0 := by simpa [zmodHalf] using h
  have hd := (ZMod.natCast_eq_zero_iff _ _).1 h'
  have hp : 0 < 2 ^ j := pow_pos (by decide) _
  apply Nat.not_dvd_of_pos_of_lt hp _ hd
  rw [pow_succ']
  omega

-- In a cyclic factor the only solutions to 2z = 0 are zero and the half-order residue.
private theorem eq_zero_or_eq_zmodHalf_of_two_nsmul {k : ℕ} {x : ZMod (2 ^ k)}
    (hx : (2 : ℕ) • x = 0) : x = 0 ∨ x = zmodHalf k := by
  let _ : NeZero (2 ^ k) := ⟨pow_ne_zero _ (by decide)⟩
  have hval := x.val_lt
  cases k with
  | zero =>
    have hv : x.val = 0 := by simpa using hval
    exact Or.inl (by rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_zero])
  | succ k =>
    have h : ((2 * x.val : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
      simpa only [two_mul, Nat.cast_add, ZMod.natCast_zmod_val, two_nsmul] using hx
    have hd : 2 * 2 ^ k ∣ 2 * x.val := by
      simpa only [pow_succ'] using (ZMod.natCast_eq_zero_iff _ _).1 h
    obtain ⟨q, hq⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    rw [hq, pow_succ'] at hval
    have hq2 : q < 2 := by
      by_contra hnot
      have hle : 2 ^ k * 2 ≤ 2 ^ k * q := Nat.mul_le_mul_left _ (by omega)
      exact (not_lt_of_ge hle) (by simpa only [Nat.mul_comm 2 (2 ^ k)] using hval)
    have he : q = 0 ∨ q = 1 := by omega
    rcases he with rfl | rfl
    · exact Or.inl (by rw [← ZMod.natCast_zmod_val x, hq, mul_zero, Nat.cast_zero])
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val x, hq, mul_one]; simp [zmodHalf])

private theorem card_orderTwo_zmod_prod_le_three (m n : ℕ) :
    (Finset.univ.filter fun x : ZMod (2 ^ m) × ZMod (2 ^ n) => addOrderOf x = 2).card ≤ 3 := by
  classical
  let G := ZMod (2 ^ m) × ZMod (2 ^ n)
  let a : ZMod (2 ^ m) := zmodHalf m
  let b : ZMod (2 ^ n) := zmodHalf n
  let D : Finset G := {(a, 0), (0, b), (a, b)}
  have hD : D.card ≤ 3 := by
    calc
      D.card ≤ ({(0, b), (a, b)} : Finset G).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by
        have h := Finset.card_insert_le ((0, b) : G) ({(a, b)} : Finset G)
        rw [Finset.card_singleton] at h
        omega
  refine (Finset.card_le_card ?_).trans hD
  rintro ⟨x, y⟩ hxy
  have ho : addOrderOf (x, y) = 2 := (Finset.mem_filter.mp hxy).2
  have hne : (x, y) ≠ (0 : G) := by intro h; simp [h] at ho
  have hz : (2 : ℕ) • (x, y) = (0 : G) := by
    simpa only [ho] using addOrderOf_nsmul_eq_zero (x, y)
  have hx : (2 : ℕ) • x = 0 := congrArg Prod.fst hz
  have hy : (2 : ℕ) • y = 0 := congrArg Prod.snd hz
  rcases eq_zero_or_eq_zmodHalf_of_two_nsmul hx with rfl | rfl <;>
    rcases eq_zero_or_eq_zmodHalf_of_two_nsmul hy with rfl | rfl
  · exact (hne rfl).elim
  · simp [D, b]
  · simp [D, a]
  · simp [D, a, b]

private theorem exists_orderTwo_zmod_prod {m n : ℕ} (hmn : 0 < m + n) :
    ∃ x : ZMod (2 ^ m) × ZMod (2 ^ n), addOrderOf x = 2 := by
  refine ⟨(zmodHalf m, zmodHalf n), ?_⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (zmodHalf m, zmodHalf n) ≠ (0 : ZMod (2 ^ m) × ZMod (2 ^ n)) := by
    intro h
    by_cases hm : 0 < m
    · exact zmodHalf_ne_zero hm (congrArg Prod.fst h)
    · exact zmodHalf_ne_zero (show 0 < n by omega) (congrArg Prod.snd h)
  apply addOrderOf_eq_prime _ hne
  exact Prod.ext (two_nsmul_zmodHalf m) (two_nsmul_zmodHalf n)

/-- **Elements of order $2$ in perfect covers of $\mathbb{Z}_{2^m} \oplus \mathbb{Z}_{2^n}$.**
Let $m, n$ be natural numbers with $m + n > 0$. Every perfect cover of
$\mathbb{Z}_{2^m} \oplus \mathbb{Z}_{2^n}$ contains an element of order $2$.

Source: John Greene and Clayton Higgins, *Maximal Subset Sums in a Group of Order a Power
of 2*, Journal of Integer Sequences 28 (2025), Article 25.7.8, Lemma 19
(`jis-2025-25.7.8-lem-19`). Hypothesis `0 < m + n` added: the trivial group's perfect
cover is empty. -/
public theorem exists_addOrderOf_eq_two_of_isPerfectCover {m n : ℕ} (hmn : 0 < m + n)
    {S : Finset (ZMod (2 ^ m) × ZMod (2 ^ n))} (hS : IsPerfectCover S) :
    ∃ x ∈ S, addOrderOf x = 2 := by
  have hG : Fintype.card (ZMod (2 ^ m) × ZMod (2 ^ n)) = 2 ^ (m + n) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, pow_add]
  exact exists_orderTwo_of_isPerfectCover_of_card_le_three hG hS
    (exists_orderTwo_zmod_prod hmn) (card_orderTwo_zmod_prod_le_three m n)

end MetaMathlibExt
