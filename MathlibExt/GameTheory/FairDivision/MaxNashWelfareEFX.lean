/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.FairDivision.Indivisible
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfare
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfareEF1

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Maximum Nash welfare and envy-freeness up to any good

For additive valuations, maximum Nash welfare allocations (`IsMaxNashWelfare`, which first
maximize the number of agents with positive value and then the product of their values) are
envy-free up to any good (`IsEFX`) when the values of single goods take only two values. With two
positive values `0 < a < b`, every maximum Nash welfare allocation is envy-free up to any good.
With values in `{0, 1}`, so is a maximum Nash welfare allocation of the goods that some agent
values positively, completed by giving every good that all agents value at `0` to an agent of
least value; giving these goods to an agent of larger value instead can break envy-freeness up
to any good.

## Main results

* `isEFX_of_isMaxNashWelfare_of_twoValued`: values in `{a, b}` with `0 < a < b`.
* `isEFX_of_binary_of_zeroGoods_to_least`: values in `{0, 1}`, with the goods valued `0` by all
  agents given to an agent of least value.
* `exists_not_isEFX_of_zeroGoods_to_larger`: a binary instance where giving them to an agent of
  larger value is not envy-free up to any good.

## Implementation notes

The proofs move one good, or swap two goods, between two agents and compare either the product
of the two agents' values (`exchange_le` and a swap version of it) or the number of agents with
positive value. If agent `i` violates envy-freeness up to any good towards `j`, envy-freeness up
to one good (`isEF1_of_isMaxNashWelfare`) gives a good of `j` that `i` values more than the good
whose removal fails. In the two-valued case, the case analysis of the source on the values of
`j`'s goods then gives a move or a swap that increases the product; an agent `i` of value `0` is
handled by moving a good of `j` to `i`, which adds an agent with positive value. In the binary
case, the goods that some agent values positively form a subtype, on which `B` is a maximum Nash
welfare allocation.

## References

* G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender and A. A. Voudouris, "Maximum Nash
  welfare and other stories about EFX", Theoretical Computer Science 863 (2021), 69–85; IJCAI
  2020; arXiv:2001.09838v2 (the version read): Section 3, pp. 6–9.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible

@[expose] public section

/-! ### Moving goods between two agents -/

section Moves

variable {ι γ : Type*}

private theorem mem_bundle_iff [Fintype γ] [DecidableEq ι] {A : γ → ι} {g : γ} {i : ι} :
    g ∈ bundle A i ↔ A g = i := by
  simp [bundle]

private theorem value_nonneg' [Fintype γ] [DecidableEq ι] {v : ι → γ → ℝ}
    (hv : ∀ i g, 0 ≤ v i g) (A : γ → ι) (i : ι) : 0 ≤ value v A i :=
  Finset.sum_nonneg fun g _ => hv i g

private theorem value_transfer_self [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) {A : γ → ι} {g : γ} {i : ι} (hgi : A g ≠ i) :
    value v (transfer A g i) i = value v A i + v i g := by
  have hgAi : g ∉ bundle A i := fun h => hgi (mem_bundle_iff.1 h)
  unfold value bundleValue
  rw [bundle_transfer_self A hgi, Finset.sum_insert hgAi, add_comm]

private theorem value_transfer_owner [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) {A : γ → ι} {g : γ} {i : ι} (hgi : A g ≠ i) :
    value v (transfer A g i) (A g) = value v A (A g) - v (A g) g := by
  unfold value bundleValue
  rw [bundle_transfer_owner A hgi, Finset.sum_erase_eq_sub (mem_bundle_iff.2 rfl)]

private theorem value_transfer_other [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) {A : γ → ι} {g : γ} {i k : ι} (hki : k ≠ i) (hkg : k ≠ A g) :
    value v (transfer A g i) k = value v A k := by
  have hb : bundle (transfer A g i) k = bundle A k := by
    ext x
    simp only [mem_bundle_iff, transfer, Function.update_apply]
    split_ifs with hx
    · subst hx
      exact ⟨fun h => (hki h.symm).elim, fun h => (hkg h.symm).elim⟩
    · rfl
  unfold value
  rw [hb]

variable [Fintype ι] [Fintype γ] [DecidableEq ι] {v : ι → γ → ℝ} {A : γ → ι}

/-- At a maximum Nash welfare allocation, a reallocation that changes the values of two agents
`i` and `j` only, both positive before and after, does not increase the product of their values. -/
private theorem mul_le_of_isMaxNashWelfare (hA : IsMaxNashWelfare v A) (B : γ → ι) {i j : ι}
    (hij : i ≠ j) (hother : ∀ k, k ≠ i → k ≠ j → value v B k = value v A k)
    (hAi : 0 < value v A i) (hAj : 0 < value v A j) (hBi : 0 < value v B i)
    (hBj : 0 < value v B j) :
    value v B i * value v B j ≤ value v A i * value v A j := by
  have hpos : positiveAgents v B = positiveAgents v A := by
    ext k
    simp only [mem_positiveAgents]
    by_cases hki : k = i
    · subst hki
      simp [hAi, hBi]
    by_cases hkj : k = j
    · subst hkj
      simp [hAj, hBj]
    rw [hother k hki hkj]
  have hW := (hA B).2 (by rw [hpos])
  unfold positiveWelfare at hW
  rw [hpos] at hW
  have hiS : i ∈ positiveAgents v A := (mem_positiveAgents v A i).2 hAi
  have hjS : j ∈ (positiveAgents v A).erase i :=
    Finset.mem_erase.2 ⟨Ne.symm hij, (mem_positiveAgents v A j).2 hAj⟩
  have hsplit : ∀ f : ι → ℝ, ∏ k ∈ positiveAgents v A, f k =
      f i * (f j * ∏ k ∈ ((positiveAgents v A).erase i).erase j, f k) := fun f => by
    rw [Finset.mul_prod_erase _ f hjS, Finset.mul_prod_erase _ f hiS]
  rw [hsplit, hsplit] at hW
  have hR : ∏ k ∈ ((positiveAgents v A).erase i).erase j, value v B k =
      ∏ k ∈ ((positiveAgents v A).erase i).erase j, value v A k :=
    Finset.prod_congr rfl fun k hk => by
      simp only [Finset.mem_erase] at hk
      exact hother k hk.2.1 hk.1
  have hRpos : 0 < ∏ k ∈ ((positiveAgents v A).erase i).erase j, value v A k :=
    Finset.prod_pos fun k hk => by
      simp only [Finset.mem_erase] at hk
      exact (mem_positiveAgents v A k).1 hk.2.2
  rw [hR, ← mul_assoc, ← mul_assoc] at hW
  exact le_of_mul_le_mul_right hW hRpos

/-- At a maximum Nash welfare allocation, no reallocation that changes the values of two agents
`i` and `j` only makes `i` positive while keeping `j` positive, if `i` was not positive. -/
private theorem false_of_isMaxNashWelfare (hA : IsMaxNashWelfare v A) (B : γ → ι) {i j : ι}
    (hother : ∀ k, k ≠ i → k ≠ j → value v B k = value v A k)
    (hAi : ¬ 0 < value v A i) (hBi : 0 < value v B i) (hAj : 0 < value v A j)
    (hBj : 0 < value v B j) : False := by
  have hsub : positiveAgents v A ⊂ positiveAgents v B := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, (mem_positiveAgents v B i).2 hBi, fun h => hAi ((mem_positiveAgents v A i).1 h)⟩
    · intro k hk
      rw [mem_positiveAgents] at hk ⊢
      by_cases hki : k = i
      · subst hki
        exact hBi
      by_cases hkj : k = j
      · subst hkj
        exact hBj
      rwa [hother k hki hkj]
  exact absurd (hA B).1 (not_le.2 (Finset.card_lt_card hsub))

/-- At a maximum Nash welfare allocation, a reallocation that changes the value of one agent `m`
only, positive before and after, does not increase it. -/
private theorem value_le_of_isMaxNashWelfare (hA : IsMaxNashWelfare v A) (B : γ → ι) {m : ι}
    (hother : ∀ k, k ≠ m → value v B k = value v A k) (hAm : 0 < value v A m)
    (hBm : 0 < value v B m) : value v B m ≤ value v A m := by
  have hpos : positiveAgents v B = positiveAgents v A := by
    ext k
    simp only [mem_positiveAgents]
    by_cases hkm : k = m
    · subst hkm
      simp [hAm, hBm]
    rw [hother k hkm]
  have hW := (hA B).2 (by rw [hpos])
  unfold positiveWelfare at hW
  rw [hpos] at hW
  have hmS : m ∈ positiveAgents v A := (mem_positiveAgents v A m).2 hAm
  rw [← Finset.mul_prod_erase _ _ hmS, ← Finset.mul_prod_erase _ (fun k => value v A k) hmS]
    at hW
  have hR : ∏ k ∈ (positiveAgents v A).erase m, value v B k =
      ∏ k ∈ (positiveAgents v A).erase m, value v A k :=
    Finset.prod_congr rfl fun k hk => hother k (Finset.mem_erase.1 hk).1
  have hRpos : 0 < ∏ k ∈ (positiveAgents v A).erase m, value v A k :=
    Finset.prod_pos fun k hk => (mem_positiveAgents v A k).1 (Finset.mem_erase.1 hk).2
  rw [hR] at hW
  exact le_of_mul_le_mul_right hW hRpos

/-- At a maximum Nash welfare allocation, no reallocation that changes the value of one agent `m`
only makes `m` positive, if `m` was not positive. -/
private theorem false_of_isMaxNashWelfare_one (hA : IsMaxNashWelfare v A) (B : γ → ι) {m : ι}
    (hother : ∀ k, k ≠ m → value v B k = value v A k) (hAm : ¬ 0 < value v A m)
    (hBm : 0 < value v B m) : False := by
  have hsub : positiveAgents v A ⊂ positiveAgents v B := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨m, (mem_positiveAgents v B m).2 hBm, fun h => hAm ((mem_positiveAgents v A m).1 h)⟩
    · intro k hk
      rw [mem_positiveAgents] at hk ⊢
      by_cases hkm : k = m
      · subst hkm
        exact hBm
      rwa [hother k hkm]
  exact absurd (hA B).1 (not_le.2 (Finset.card_lt_card hsub))

/-- Swapping a good `x` of agent `i` with a good `h` of agent `j` at a maximum Nash welfare
allocation does not increase the product of their values, when both stay positive. -/
private theorem swap_mul_le (hA : IsMaxNashWelfare v A) {i j : ι} (hij : i ≠ j)
    {x h : γ} (hx : x ∈ bundle A i) (hh : h ∈ bundle A j)
    (hAi : 0 < value v A i) (hAj : 0 < value v A j)
    (hBi : 0 < value v A i - v i x + v i h) (hBj : 0 < value v A j - v j h + v j x) :
    (value v A i - v i x + v i h) * (value v A j - v j h + v j x) ≤
      value v A i * value v A j := by
  classical
  have hAh : A h = j := mem_bundle_iff.1 hh
  have hAx : A x = i := mem_bundle_iff.1 hx
  have hxh : x ≠ h := fun e => hij (hAx.symm.trans (e ▸ hAh))
  have hhi : A h ≠ i := by rw [hAh]; exact Ne.symm hij
  have h1i : value v (transfer A h i) i = value v A i + v i h := value_transfer_self v hhi
  have h1j : value v (transfer A h i) j = value v A j - v j h := by
    have e := value_transfer_owner v hhi
    rwa [hAh] at e
  have h1k : ∀ k, k ≠ i → k ≠ j → value v (transfer A h i) k = value v A k :=
    fun k hki hkj => value_transfer_other v hki (by rw [hAh]; exact hkj)
  have hA'x : transfer A h i x = i := by
    simp [transfer, hxh, hAx]
  have hxj : transfer A h i x ≠ j := by rw [hA'x]; exact hij
  have h2j : value v (transfer (transfer A h i) x j) j = value v (transfer A h i) j + v j x :=
    value_transfer_self v hxj
  have h2i : value v (transfer (transfer A h i) x j) i = value v (transfer A h i) i - v i x := by
    have e := value_transfer_owner v hxj
    rwa [hA'x] at e
  have h2k : ∀ k, k ≠ i → k ≠ j →
      value v (transfer (transfer A h i) x j) k = value v (transfer A h i) k :=
    fun k hki hkj => value_transfer_other v hkj (by rw [hA'x]; exact hki)
  have hBi' : value v (transfer (transfer A h i) x j) i = value v A i - v i x + v i h := by
    rw [h2i, h1i]
    ring
  have hBj' : value v (transfer (transfer A h i) x j) j = value v A j - v j h + v j x := by
    rw [h2j, h1j]
  have hle := mul_le_of_isMaxNashWelfare hA (transfer (transfer A h i) x j) hij
    (fun k hki hkj => by rw [h2k k hki hkj, h1k k hki hkj]) hAi hAj (hBi' ▸ hBi) (hBj' ▸ hBj)
  rwa [hBi', hBj'] at hle

end Moves

/-! ### Two-valued instances -/

section TwoValued

variable {ι γ : Type*}

private theorem bundleValue_erase' (v : ι → γ → ℝ) (i : ι) {S : Finset γ} {g : γ}
    [DecidableEq γ] (hg : g ∈ S) :
    bundleValue v i (S.erase g) = bundleValue v i S - v i g := by
  unfold bundleValue
  rw [Finset.sum_erase_eq_sub hg]

private theorem bundleValue_le_card_mul {v : ι → γ → ℝ} {i : ι} {S : Finset γ} {c : ℝ}
    (h : ∀ g ∈ S, v i g ≤ c) : bundleValue v i S ≤ S.card * c := by
  unfold bundleValue
  have := Finset.sum_le_sum h
  simpa [Finset.sum_const, nsmul_eq_mul] using this

private theorem card_mul_le_bundleValue {v : ι → γ → ℝ} {i : ι} {S : Finset γ} {c : ℝ}
    (h : ∀ g ∈ S, c ≤ v i g) : S.card * c ≤ bundleValue v i S := by
  unfold bundleValue
  have := Finset.sum_le_sum h
  simpa [Finset.sum_const, nsmul_eq_mul] using this

private theorem bundleValue_eq_card_mul {v : ι → γ → ℝ} {i : ι} {S : Finset γ} {c : ℝ}
    (h : ∀ g ∈ S, v i g = c) : bundleValue v i S = S.card * c := by
  unfold bundleValue
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

/-- **Maximum Nash welfare is EFX for two-valued instances.** Let agents have additive valuations
`v i` whose values for single goods take two positive values: there are real numbers `0 < a < b`
with `v i g = a` or `v i g = b` for every agent `i` and good `g`. Then every maximum Nash welfare
allocation `A`, one that first maximizes the number of agents with positive value and, among
those, the product of their values, is envy-free up to any good: `v i (A j \ {g}) ≤ v i (A i)`
for all agents `i` and `j` and every good `g` in `A j`.

Source: G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender and A. A. Voudouris, Maximum Nash
welfare and other stories about EFX, Theoretical Computer Science 863 (2021), 69–85; numbering of
arXiv:2001.09838v2 (the version read): Theorem 3.2, p. 8. -/
theorem isEFX_of_isMaxNashWelfare_of_twoValued [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] {v : ι → γ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hv : ∀ i g, v i g = a ∨ v i g = b) {A : γ → ι} (hA : IsMaxNashWelfare v A) :
    IsEFX v A := by
  have hb : 0 < b := ha.trans hab
  have hva : ∀ i g, a ≤ v i g := fun i g => by
    rcases hv i g with h | h <;> rw [h]
    exact hab.le
  have hvb : ∀ i g, v i g ≤ b := fun i g => by
    rcases hv i g with h | h <;> rw [h]
    exact hab.le
  have hv0 : ∀ i g, 0 ≤ v i g := fun i g => ha.le.trans (hva i g)
  intro i j g hg
  by_cases hij : i = j
  · subst hij
    rw [bundleValue_erase' v i hg]
    unfold value
    linarith [hv0 i g]
  by_contra hcon
  push Not at hcon
  rw [bundleValue_erase' v i hg] at hcon
  -- EF1 gives a good `g'` whose removal kills the envy, so `v i g < v i g'`
  obtain ⟨g', hg', hef1⟩ := isEF1_of_isMaxNashWelfare hv0 hA i j ⟨g, hg⟩
  rw [bundleValue_erase' v i hg'] at hef1
  have hlt : v i g < v i g' := by linarith
  have hga : v i g = a := (hv i g).resolve_right fun h => by linarith [hvb i g']
  have hgb : v i g' = b := (hv i g').resolve_left fun h => by linarith [hva i g]
  have hne : g ≠ g' := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  have hAg' : A g' = j := mem_bundle_iff.1 hg'
  -- `j` keeps positive value after losing any single good
  have hrest : ∀ h ∈ bundle A j, 0 < value v A j - v j h := by
    intro h hh
    obtain ⟨h', hh', hne'⟩ : ∃ h' ∈ bundle A j, h' ≠ h := by
      by_cases e : h = g
      · exact ⟨g', hg', by rw [e]; exact hne.symm⟩
      · exact ⟨g, hg, Ne.symm e⟩
    have e : value v A j - v j h = bundleValue v j ((bundle A j).erase h) :=
      (bundleValue_erase' v j hh).symm
    rw [e]
    exact lt_of_lt_of_le (lt_of_lt_of_le ha (hva j h'))
      (Finset.single_le_sum (fun x _ => hv0 j x) (Finset.mem_erase.2 ⟨hne', hh'⟩))
  have hVj : 0 < value v A j := lt_of_lt_of_le (hrest g hg) (by linarith [hv0 j g])
  -- `i` has positive value, or moving `g'` to `i` would add a positive agent
  have hgi : A g' ≠ i := by rw [hAg']; exact Ne.symm hij
  have hVi : 0 < value v A i := by
    by_contra hi
    refine false_of_isMaxNashWelfare hA (transfer A g' i) (j := j)
      (fun k hki hkj => value_transfer_other v hki (by rw [hAg']; exact hkj)) hi ?_ hVj ?_
    · rw [value_transfer_self v hgi]
      linarith [value_nonneg' hv0 A i, hva i g']
    · have e := value_transfer_owner v hgi
      rw [hAg'] at e
      rw [e]
      exact hrest g' hg'
  -- moving one good from `j` to `i` does not increase their product
  have hT : ∀ h ∈ bundle A j, (value v A i + v i h) * (value v A j - v j h) ≤
      value v A i * value v A j := fun h hh => exchange_le hA hv0 hh hij hVi (hrest h hh)
  -- `i`'s value for `j`'s bundle is at most `a + (|A j| - 1) b`
  have hcard : ((bundle A j).card : ℝ) = ((bundle A j).erase g).card + 1 := by
    rw [← Finset.card_erase_add_one hg]
    push_cast
    ring
  have hviS : bundleValue v i (bundle A j) ≤ a + ((bundle A j).erase g).card * b := by
    have e := bundleValue_erase' v i hg
    have hle := bundleValue_le_card_mul (v := v) (i := i) (S := (bundle A j).erase g) (c := b)
      fun x _ => hvb i x
    linarith
  by_cases hA1 : ∃ g1 ∈ bundle A j, v i g1 = b ∧ v j g1 = a
  · -- `j` holds a good that `i` values at `b` and `j` at `a`
    obtain ⟨g1, hg1, hg1i, hg1j⟩ := hA1
    -- then `i` values every good of its own bundle at `b`
    have hAi : ∀ x ∈ bundle A i, v i x = b := by
      intro x hx
      by_contra hxb
      have hxa : v i x = a := (hv i x).resolve_right hxb
      have hW := swap_mul_le hA hij hx hg1 hVi hVj (by rw [hxa, hg1i]; linarith)
        (by rw [hg1j]; linarith [hva j x])
      rw [hxa, hg1i, hg1j] at hW
      have h1 : value v A i < value v A i - a + b := by linarith
      have h2 : value v A j ≤ value v A j - a + v j x := by linarith [hva j x]
      have := mul_lt_mul_of_pos_of_nonneg' h1 h2 hVj (by linarith)
      linarith
    have hViEq : value v A i = (bundle A i).card * b := bundleValue_eq_card_mul hAi
    have hVjge : ((bundle A j).card : ℝ) * a ≤ value v A j :=
      card_mul_le_bundleValue fun x _ => hva j x
    have hTg1 := hT g1 hg1
    rw [hg1i, hg1j] at hTg1
    have hcA : ((bundle A i).card : ℝ) < ((bundle A j).erase g).card := by
      have : (bundle A i).card * b < ((bundle A j).erase g).card * b := by
        rw [← hViEq]
        linarith
      exact lt_of_mul_lt_mul_right this hb.le
    rw [hcard] at hVjge
    nlinarith [mul_pos ha hb]
  · push Not at hA1
    by_cases hB1 : ∃ h0 ∈ bundle A j, v i h0 = a ∧ v j h0 = a
    · -- every good of `j` is worth at least as much to `j` as to `i`
      obtain ⟨h0, hh0, hh0i, hh0j⟩ := hB1
      have hle : bundleValue v i (bundle A j) ≤ value v A j := by
        unfold value bundleValue
        refine Finset.sum_le_sum fun h hh => ?_
        rcases hv i h with hi | hi
        · rw [hi]
          exact hva j h
        · rw [hi]
          exact ((hv j h).resolve_left (hA1 h hh hi)).ge
      have hT0 := hT h0 hh0
      rw [hh0i, hh0j] at hT0
      nlinarith
    · -- `j` values every good of its bundle at `b`
      push Not at hB1
      have hjb : ∀ h ∈ bundle A j, v j h = b := fun h hh => by
        rcases hv i h with hi | hi
        · exact (hv j h).resolve_left (hB1 h hh hi)
        · exact (hv j h).resolve_left (hA1 h hh hi)
      have hVjEq : value v A j = (bundle A j).card * b := bundleValue_eq_card_mul hjb
      have hTg' := hT g' hg'
      rw [hgb, hjb g' hg'] at hTg'
      rw [hcard] at hVjEq
      nlinarith

end TwoValued

/-! ### Binary instances -/

section Binary

variable {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]

/-- In a maximum Nash welfare allocation of goods that some agent values positively, with
values in `{0, 1}`, every agent values each good of its own bundle at `1`, and the allocation is
envy-free up to any good. -/
private theorem binary_bundle_and_isEFX {v : ι → γ → ℝ} (hv : ∀ i g, v i g = 0 ∨ v i g = 1)
    (hpos : ∀ g, ∃ i, 0 < v i g) {B : γ → ι} (hB : IsMaxNashWelfare v B) :
    (∀ l, ∀ p ∈ bundle B l, v l p = 1) ∧ IsEFX v B := by
  have hv0 : ∀ i g, 0 ≤ v i g := fun i g => by
    rcases hv i g with h | h <;> rw [h]
    exact zero_le_one
  have hv1 : ∀ i g, v i g ≤ 1 := fun i g => by
    rcases hv i g with h | h <;> rw [h]
    exact zero_le_one
  -- each agent values every good of its bundle at `1`
  have hown : ∀ l, ∀ p ∈ bundle B l, v l p = 1 := by
    intro l p hp
    by_contra hp1
    have hp0 : v l p = 0 := (hv l p).resolve_right hp1
    obtain ⟨m, hm⟩ := hpos p
    have hm1 : v m p = 1 := (hv m p).resolve_left hm.ne'
    have hBp : B p = l := mem_bundle_iff.1 hp
    have hml : m ≠ l := fun e => by rw [e, hp0] at hm; exact lt_irrefl 0 hm
    have hpm : B p ≠ m := by rw [hBp]; exact Ne.symm hml
    have hother : ∀ k, k ≠ m → value v (transfer B p m) k = value v B k := by
      intro k hkm
      by_cases hkl : k = l
      · subst hkl
        have e := value_transfer_owner v hpm
        rw [hBp] at e
        rw [e, hp0, sub_zero]
      · exact value_transfer_other v hkm (by rw [hBp]; exact hkl)
    have hnew : value v (transfer B p m) m = value v B m + 1 := by
      rw [value_transfer_self v hpm, hm1]
    by_cases hBm : 0 < value v B m
    · have := value_le_of_isMaxNashWelfare hB (transfer B p m) hother hBm (by linarith)
      linarith
    · exact false_of_isMaxNashWelfare_one hB (transfer B p m) hother hBm
        (by linarith [value_nonneg' hv0 B m])
  refine ⟨hown, ?_⟩
  have hcardval : ∀ l, value v B l = (bundle B l).card := fun l => by
    rw [value, bundleValue_eq_card_mul (hown l), mul_one]
  intro i j p hp
  by_cases hij : i = j
  · subst hij
    rw [bundleValue_erase' v i hp]
    unfold value
    linarith [hv0 i p]
  by_contra hcon
  push Not at hcon
  rw [bundleValue_erase' v i hp] at hcon
  obtain ⟨p', hp', hef1⟩ := isEF1_of_isMaxNashWelfare hv0 hB i j ⟨p, hp⟩
  rw [bundleValue_erase' v i hp'] at hef1
  have hlt : v i p < v i p' := by linarith
  have hp0 : v i p = 0 := (hv i p).resolve_right fun h => by linarith [hv1 i p']
  have hp'1 : v i p' = 1 := (hv i p').resolve_left fun h => by linarith [hv0 i p]
  -- `i` values `j`'s bundle at most `|B j| - 1`, so `|B i| + 1 < |B j|`
  have hle : bundleValue v i (bundle B j) ≤ ((bundle B j).erase p).card := by
    have e := bundleValue_erase' v i hp
    have := bundleValue_le_card_mul (v := v) (i := i) (S := (bundle B j).erase p) (c := 1)
      fun x _ => hv1 i x
    linarith
  have hcard : ((bundle B j).card : ℝ) = ((bundle B j).erase p).card + 1 := by
    rw [← Finset.card_erase_add_one hp]
    push_cast
    ring
  have hVj : value v B j = ((bundle B j).erase p).card + 1 := by rw [hcardval, hcard]
  have hgap : value v B i + 1 < value v B j := by linarith
  have hBp' : B p' = j := mem_bundle_iff.1 hp'
  have hp'i : B p' ≠ i := by rw [hBp']; exact Ne.symm hij
  have hjp' : v j p' = 1 := hown j p' hp'
  have hrest : 0 < value v B j - v j p' := by
    rw [hjp']
    linarith [value_nonneg' hv0 B i]
  by_cases hVi : 0 < value v B i
  · have hT := exchange_le hB hv0 hp' hij hVi hrest
    rw [hp'1, hjp'] at hT
    nlinarith
  · refine false_of_isMaxNashWelfare hB (transfer B p' i) (j := j)
      (fun k hki hkj => value_transfer_other v hki (by rw [hBp']; exact hkj)) hVi ?_ ?_ ?_
    · rw [value_transfer_self v hp'i, hp'1]
      linarith [value_nonneg' hv0 B i]
    · linarith [value_nonneg' hv0 B i]
    · have e := value_transfer_owner v hp'i
      rw [hBp'] at e
      rw [e]
      exact hrest

open Classical in
/-- **Maximum Nash welfare is EFX for binary instances.** Let agents have additive valuations with
values `v i g ∈ {0, 1}` for single goods. Let `B` be a maximum Nash welfare allocation, one that
first maximizes the number of agents with positive value and, among those, the product of their
values, of the goods that some agent values positively, and let `k` be an agent of least value
under `B`. Then the allocation that gives each such good `g` to `B g`, and every good valued `0`
by all agents to `k`, is envy-free up to any good.

Source: G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender and A. A. Voudouris, Maximum Nash
welfare and other stories about EFX, Theoretical Computer Science 863 (2021), 69–85; numbering of
arXiv:2001.09838v2 (the version read): Theorem 3.1, p. 7, for the maximum Nash welfare allocations
of Section 3, which give the goods valued `0` by all agents to an agent of least value (p. 7). -/
theorem isEFX_of_binary_of_zeroGoods_to_least {v : ι → γ → ℝ}
    (hv : ∀ i g, v i g = 0 ∨ v i g = 1) {B : {g : γ // ∃ i, 0 < v i g} → ι}
    (hB : IsMaxNashWelfare (fun i (g : {g : γ // ∃ i, 0 < v i g}) => v i g) B) {k : ι}
    (hk : ∀ i, value (fun i (g : {g : γ // ∃ i, 0 < v i g}) => v i g) B k ≤
      value (fun i (g : {g : γ // ∃ i, 0 < v i g}) => v i g) B i) :
    IsEFX v (fun g => if h : ∃ i, 0 < v i g then B ⟨g, h⟩ else k) := by
  set w : ι → {g : γ // ∃ i, 0 < v i g} → ℝ := fun i g => v i g with hw
  set A : γ → ι := fun g => if h : ∃ i, 0 < v i g then B ⟨g, h⟩ else k with hA
  have hwv : ∀ i g, w i g = 0 ∨ w i g = 1 := fun i g => hv i g
  have hwpos : ∀ g, ∃ i, 0 < w i g := fun g => g.2
  obtain ⟨hown, hefx⟩ := binary_bundle_and_isEFX hwv hwpos hB
  have hzero : ∀ m g, ¬ (∃ i, 0 < v i g) → v m g = 0 := fun m g hg =>
    (hv m g).resolve_right fun h => hg ⟨m, by rw [h]; exact zero_lt_one⟩
  have hApos : ∀ g (h : ∃ i, 0 < v i g), A g = B ⟨g, h⟩ := fun g h => by simp [hA, h]
  -- an agent's value for a bundle of `A` is its value for the matching bundle of `B`
  have hval : ∀ m j, bundleValue v m (bundle A j) = bundleValue w m (bundle B j) := by
    intro m j
    unfold bundleValue bundle
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Fintype.sum_subtype_add_sum_subtype (fun g => ∃ i, 0 < v i g)]
    have h2 : ∑ g : {g : γ // ¬ ∃ i, 0 < v i g}, (if A g = j then v m g else 0) = 0 :=
      Finset.sum_eq_zero fun g _ => by simp [hzero m g g.2]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hApos g g.2]
  have hvalA : ∀ m, value v A m = value w B m := fun m => hval m m
  intro i j g hg
  rw [mem_bundle_iff] at hg
  rw [bundleValue_erase' v i (mem_bundle_iff.2 hg), hval, hvalA]
  by_cases hgp : ∃ i, 0 < v i g
  · -- a good valued positively by some agent
    have hpB : (⟨g, hgp⟩ : {g : γ // ∃ i, 0 < v i g}) ∈ bundle B j := by
      rw [mem_bundle_iff, ← hApos g hgp]
      exact hg
    have h := hefx i j ⟨g, hgp⟩ hpB
    rw [bundleValue_erase' w i hpB] at h
    exact h
  · -- a good valued `0` by everyone, which went to `k`
    have hjk : j = k := by
      rw [← hg]
      simp [hA, hgp]
    subst hjk
    rw [hzero i g hgp, sub_zero]
    have h1 : bundleValue w i (bundle B j) ≤ (bundle B j).card :=
      (bundleValue_le_card_mul (c := 1) fun x _ => by
        rcases hwv i x with h | h <;> rw [h]
        exact zero_le_one).trans (by rw [mul_one])
    have h2 : value w B j = (bundle B j).card := by
      rw [value, bundleValue_eq_card_mul (hown j), mul_one]
    linarith [hk i]

end Binary

/-! ### A binary instance where giving the all-zero goods to a richer agent breaks EFX -/

section Counterexample

/-- Values of three agents for four goods: agents `0` and `1` value only good `0`, agent `2`
values goods `1` and `2`, and nobody values good `3`. -/
private noncomputable def exValues : Fin 3 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 1, 0]]

private theorem exValues_binary : ∀ i g, exValues i g = 0 ∨ exValues i g = 1 := by
  intro i g
  fin_cases i <;> fin_cases g <;> simp [exValues]

private theorem exValues_nonneg : ∀ i g, 0 ≤ exValues i g := fun i g => by
  rcases exValues_binary i g with h | h <;> rw [h]
  norm_num

private theorem exValues_pos_iff (g : Fin 4) : (∃ i, 0 < exValues i g) ↔ g ≠ 3 := by
  fin_cases g <;> simp [exValues, Fin.exists_fin_succ]

/-- An agent's value for a bundle is at most its value for all the goods. -/
private theorem value_le_sum {ι γ : Type*} [Fintype γ] [DecidableEq ι] {v : ι → γ → ℝ}
    (hv : ∀ i g, 0 ≤ v i g) (A : γ → ι) (i : ι) : value v A i ≤ ∑ g, v i g :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ => hv i g

/-- An agent with positive value holds a good it values positively. -/
private theorem exists_pos_of_value_pos {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} {A : γ → ι} {i : ι} (h : 0 < value v A i) :
    ∃ g ∈ bundle A i, 0 < v i g := by
  have h' : ∑ _g ∈ bundle A i, (0 : ℝ) < ∑ g ∈ bundle A i, v i g := by
    simpa [value, bundleValue] using h
  exact Finset.exists_lt_of_sum_lt h'

open Classical in
/-- **Giving the all-zero goods to an agent of larger value can break EFX.** There are three
agents and four goods with values in `{0, 1}`, a maximum Nash welfare allocation `B` of the goods
that some agent values positively, and an agent `k` whose value under `B` exceeds another agent's,
such that the allocation that gives each such good `g` to `B g`, and every good valued `0` by all
agents to `k`, is not envy-free up to any good.

Source: G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender and A. A. Voudouris, Maximum Nash
welfare and other stories about EFX, Theoretical Computer Science 863 (2021), 69–85; numbering of
arXiv:2001.09838v2 (the version read): the example of Section 3 with a good valued `0` by all
agents, p. 7. -/
theorem exists_not_isEFX_of_zeroGoods_to_larger :
    ∃ (v : Fin 3 → Fin 4 → ℝ) (B : {g : Fin 4 // ∃ i, 0 < v i g} → Fin 3) (k : Fin 3),
      (∀ i g, v i g = 0 ∨ v i g = 1) ∧
      IsMaxNashWelfare (fun i (g : {g : Fin 4 // ∃ i, 0 < v i g}) => v i g) B ∧
      (∃ i, value (fun i (g : {g : Fin 4 // ∃ i, 0 < v i g}) => v i g) B i <
        value (fun i (g : {g : Fin 4 // ∃ i, 0 < v i g}) => v i g) B k) ∧
      ¬ IsEFX v (fun g => if h : ∃ i, 0 < v i g then B ⟨g, h⟩ else k) := by
  have h0 : ∃ i, 0 < exValues i 0 := (exValues_pos_iff 0).2 (by decide)
  have h1 : ∃ i, 0 < exValues i 1 := (exValues_pos_iff 1).2 (by decide)
  have h2 : ∃ i, 0 < exValues i 2 := (exValues_pos_iff 2).2 (by decide)
  have h3 : ¬ ∃ i, 0 < exValues i 3 := fun h => (exValues_pos_iff 3).1 h rfl
  set P := {g : Fin 4 // ∃ i, 0 < exValues i g}
  set w : Fin 3 → P → ℝ := fun i g => exValues i g with hw
  have hw0 : ∀ i g, 0 ≤ w i g := fun i g => exValues_nonneg i g
  let B : P → Fin 3 := fun g => if g.1 = 0 then 0 else 2
  -- totals: each agent's value for all the positively valued goods
  have htot : ∀ i, ∑ g : P, w i g ≤ ∑ g : Fin 4, exValues i g := by
    intro i
    rw [← Finset.sum_subtype (Finset.univ.filter fun g => ∃ i, 0 < exValues i g)
      (by simp) (exValues i)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun g _ _ => exValues_nonneg i g
  have ht0 : ∑ g : Fin 4, exValues 0 g = 1 := by simp [Fin.sum_univ_four, exValues]
  have ht1 : ∑ g : Fin 4, exValues 1 g = 1 := by simp [Fin.sum_univ_four, exValues]
  have ht2 : ∑ g : Fin 4, exValues 2 g = 2 := by
    simp [Fin.sum_univ_four, exValues]
    norm_num
  -- agents `0` and `1` value only good `0`, so they are never both positive
  have honly : ∀ (i : Fin 3) (g : P), i ≠ 2 → 0 < w i g → g = ⟨0, h0⟩ := by
    intro i g hi hg
    apply Subtype.ext
    obtain ⟨g, hgp⟩ := g
    fin_cases i
    · fin_cases g <;> simp_all [exValues]
    · fin_cases g <;> simp_all [exValues]
    · exact absurd rfl hi
  have hnot01 : ∀ B' : P → Fin 3, ¬ (0 < value w B' 0 ∧ 0 < value w B' 1) := by
    rintro B' ⟨hp0, hp1⟩
    obtain ⟨g, hg, hgpos⟩ := exists_pos_of_value_pos hp0
    obtain ⟨g', hg', hgpos'⟩ := exists_pos_of_value_pos hp1
    have e : g = g' := (honly 0 g (by decide) hgpos).trans (honly 1 g' (by decide) hgpos').symm
    rw [mem_bundle_iff] at hg hg'
    rw [e] at hg
    exact absurd (hg.symm.trans hg') (by decide)
  -- the values under `B`
  have hB1 : value w B 1 = 0 := by
    have hb : bundle B 1 = ∅ := by
      ext g
      simp only [mem_bundle_iff, Finset.notMem_empty, iff_false, B]
      split_ifs <;> decide
    simp [value, hb, bundleValue]
  have hB0 : 1 ≤ value w B 0 := by
    have hmem : (⟨0, h0⟩ : P) ∈ bundle B 0 := mem_bundle_iff.2 (by simp [B])
    have := Finset.single_le_sum (fun g _ => hw0 0 g) hmem
    simpa [value, bundleValue, hw, exValues] using this
  have hB2 : 2 ≤ value w B 2 := by
    have hsub : ({⟨1, h1⟩, ⟨2, h2⟩} : Finset P) ⊆ bundle B 2 := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> exact mem_bundle_iff.2 (by simp [B])
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => hw0 2 g
    have hne : (⟨1, h1⟩ : P) ≠ ⟨2, h2⟩ := fun h => by simpa using congrArg Subtype.val h
    have hpair : w 2 ⟨1, h1⟩ + w 2 ⟨2, h2⟩ = 2 := by
      simp [hw, exValues]
      norm_num
    rw [Finset.sum_pair hne, hpair] at hle
    exact hle
  have m0 : (0 : Fin 3) ∈ positiveAgents w B := (mem_positiveAgents w B 0).2 (by linarith)
  have m2 : (2 : Fin 3) ∈ positiveAgents w B := (mem_positiveAgents w B 2).2 (by linarith)
  have n1 : (1 : Fin 3) ∉ positiveAgents w B := by
    rw [mem_positiveAgents, hB1]
    exact lt_irrefl 0
  have hPB : positiveAgents w B = {0, 2} := by
    ext k
    fin_cases k <;> simp [m0, m2, n1]
  have hcardB : (positiveAgents w B).card = 2 := by rw [hPB]; decide
  have hWB : 2 ≤ positiveWelfare w B := by
    unfold positiveWelfare
    rw [hPB, Finset.prod_pair (by decide)]
    nlinarith
  refine ⟨exValues, B, 0, exValues_binary, ?_, ⟨1, by rw [hB1]; linarith⟩, ?_⟩
  · -- `B` is a maximum Nash welfare allocation
    intro B'
    have hsub : positiveAgents w B' ⊆ {1, 2} ∨ positiveAgents w B' ⊆ {0, 2} := by
      by_cases hz : (0 : Fin 3) ∈ positiveAgents w B'
      · right
        have hn1 : (1 : Fin 3) ∉ positiveAgents w B' := fun h1' =>
          hnot01 B' ⟨(mem_positiveAgents w B' 0).1 hz, (mem_positiveAgents w B' 1).1 h1'⟩
        intro k hk
        fin_cases k
        · simp
        · exact absurd hk hn1
        · simp
      · left
        intro k hk
        fin_cases k
        · exact absurd hk hz
        · simp
        · simp
    have hcard_le : (positiveAgents w B').card ≤ 2 := by
      rcases hsub with h | h
      · exact (Finset.card_le_card h).trans (by decide)
      · exact (Finset.card_le_card h).trans (by decide)
    refine ⟨hcardB ▸ hcard_le, fun hc => ?_⟩
    rw [hcardB] at hc
    have hfac : ∀ k ∈ positiveAgents w B', value w B' k ≤ ∑ g : Fin 4, exValues k g :=
      fun k _ => (value_le_sum hw0 B' k).trans (htot k)
    have hprod : positiveWelfare w B' ≤ ∏ k ∈ positiveAgents w B', ∑ g : Fin 4, exValues k g :=
      Finset.prod_le_prod₀ (fun k _ => value_nonneg' hw0 B' k) hfac
    refine hprod.trans (le_trans ?_ hWB)
    rcases hsub with h | h
    · have he : positiveAgents w B' = {1, 2} :=
        Finset.eq_of_subset_of_card_le h (by rw [hc]; decide)
      rw [he, Finset.prod_pair (by decide), ht1, ht2]
      norm_num
    · have he : positiveAgents w B' = {0, 2} :=
        Finset.eq_of_subset_of_card_le h (by rw [hc]; decide)
      rw [he, Finset.prod_pair (by decide), ht0, ht2]
      norm_num
  · -- the completion that gives good `3` to agent `0` is not EFX
    intro hefx
    set A : Fin 4 → Fin 3 := fun g => if h : ∃ i, 0 < exValues i g then B ⟨g, h⟩ else 0
      with hA
    have hA0 : A 0 = 0 := by simp [hA, h0, B]
    have hA3 : A 3 = 0 := by simp [hA, h3]
    have hA1 : bundle A 1 = ∅ := by
      ext g
      simp only [mem_bundle_iff, Finset.notMem_empty, iff_false, hA, B]
      split_ifs <;> decide
    have h3mem : (3 : Fin 4) ∈ bundle A 0 := mem_bundle_iff.2 hA3
    have hle := hefx 1 0 3 h3mem
    have hval : value exValues A 1 = 0 := by simp [value, hA1, bundleValue]
    have h0mem : (0 : Fin 4) ∈ (bundle A 0).erase 3 :=
      Finset.mem_erase.2 ⟨by decide, mem_bundle_iff.2 hA0⟩
    have hge : exValues 1 0 ≤ bundleValue exValues 1 ((bundle A 0).erase 3) :=
      Finset.single_le_sum (fun g _ => exValues_nonneg 1 g) h0mem
    have h10 : exValues 1 0 = 1 := by simp [exValues]
    linarith

end Counterexample

end

end MathlibExt.GameTheory.FairDivision.Indivisible
