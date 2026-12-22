/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Lean.Elab.Tactic.Grind
import Lean.Elab.Tactic.Omega

/-!
# Intersection of Hamming spheres

Count the words at prescribed Hamming distances from two fixed words by partitioning their
coordinates according to how the three letters agree.
-/

open Finset
open scoped BigOperators

namespace Hamming

variable {ι F : Type*} [Fintype ι] [DecidableEq F]

private abbrev Pattern (ι : Type*) := Finset ι × Finset ι × Finset ι

private def mismatches (a c : ι → F) : Finset ι := univ.filter fun i => a i ≠ c i

-- The three sets record positions where the word changes from `a` to `c`, changes to a
-- third letter on a mismatch, or changes away from the common letter on a match.
private def pattern (a c b : ι → F) : Pattern ι :=
  (univ.filter fun i => a i ≠ c i ∧ c i = b i,
   univ.filter fun i => a i ≠ c i ∧ a i ≠ b i ∧ c i ≠ b i,
   univ.filter fun i => a i = c i ∧ a i ≠ b i)

private def profile (p : Pattern ι) : ℕ × ℕ × ℕ := (p.1.card, p.2.1.card, p.2.2.card)

variable [DecidableEq ι] in
private theorem pattern_valid (a c b : ι → F) :
    (pattern a c b).1 ⊆ mismatches a c ∧
    (pattern a c b).2.1 ⊆ mismatches a c \ (pattern a c b).1 ∧
    (pattern a c b).2.2 ⊆ univ \ mismatches a c := by
  simp only [Finset.subset_iff, pattern, mismatches, mem_filter, mem_univ, true_and, mem_sdiff]
  grind

private theorem distances_of_profile (a c b : ι → F) :
    hammingDist a b = (profile (pattern a c b)).1 + (profile (pattern a c b)).2.1 +
      (profile (pattern a c b)).2.2 ∧
    hammingDist c b + (profile (pattern a c b)).1 =
      hammingDist a c + (profile (pattern a c b)).2.2 := by
  classical
  let p := pattern a c b
  change hammingDist a b = p.1.card + p.2.1.card + p.2.2.card ∧
    hammingDist c b + p.1.card = hammingDist a c + p.2.2.card
  have h₁ : mismatches a b = (p.1 ∪ p.2.1) ∪ p.2.2 := by
    ext i
    simp only [p, pattern, mismatches, mem_union, mem_filter, mem_univ, true_and]
    grind
  have h₂ : mismatches c b = (mismatches a c \ p.1) ∪ p.2.2 := by
    ext i
    simp only [p, pattern, mismatches, mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
    grind
  have hd₁ : Disjoint p.1 p.2.1 := by
    simp only [Finset.disjoint_left, p, pattern, mem_filter, mem_univ, true_and]
    grind
  have hd₂ : Disjoint (p.1 ∪ p.2.1) p.2.2 := by
    simp only [Finset.disjoint_left, p, pattern, mem_union, mem_filter, mem_univ, true_and]
    grind
  have hd₃ : Disjoint (mismatches a c \ p.1) p.2.2 := by
    simp only [Finset.disjoint_left, p, pattern, mismatches, mem_sdiff, mem_filter, mem_univ,
      true_and]
    grind
  change (mismatches a b).card = _ ∧ (mismatches c b).card + _ = (mismatches a c).card + _
  rw [h₁, h₂, card_union_of_disjoint hd₂, card_union_of_disjoint hd₁,
    card_union_of_disjoint hd₃]
  have h := card_sdiff_add_card_eq_card (pattern_valid a c b).1
  change (mismatches a c \ p.1).card + p.1.card = (mismatches a c).card at h
  omega

variable [DecidableEq ι] [Fintype F]

private def letters (a c : ι → F) (p : Pattern ι) (i : ι) : Finset F :=
  if i ∈ p.1 then {c i}
  else if i ∈ p.2.1 then (univ.erase (a i)).erase (c i)
  else if i ∈ p.2.2 then univ.erase (a i)
  else {a i}

private theorem mem_patternFiber (a c b : ι → F) (p : Pattern ι)
    (hu : p.1 ⊆ mismatches a c) (hw : p.2.1 ⊆ mismatches a c \ p.1)
    (hv : p.2.2 ⊆ univ \ mismatches a c) :
    b ∈ Fintype.piFinset (letters a c p) ↔ pattern a c b = p := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro hb
    have h (i : ι) :
        (i ∈ (pattern a c b).1 ↔ i ∈ p.1) ∧
        (i ∈ (pattern a c b).2.1 ↔ i ∈ p.2.1) ∧
        (i ∈ (pattern a c b).2.2 ↔ i ∈ p.2.2) := by
      have h₁ : i ∈ p.1 → a i ≠ c i := fun hi => (mem_filter.mp (hu hi)).2
      have h₂ : i ∈ p.2.1 → a i ≠ c i ∧ i ∉ p.1 := fun hi =>
        ⟨(mem_filter.mp (mem_sdiff.mp (hw hi)).1).2, (mem_sdiff.mp (hw hi)).2⟩
      have h₃ : i ∈ p.2.2 → a i = c i := fun hi => by
        simpa [mismatches] using (mem_sdiff.mp (hv hi)).2
      have hi := hb i
      simp only [pattern, mem_filter, mem_univ, true_and]
      by_cases hp : i ∈ p.1 <;> by_cases hn : i ∈ p.2.1 <;> by_cases hm : i ∈ p.2.2 <;>
        simp only [letters, hp, hn, hm, ite_true, ite_false, mem_singleton, mem_erase,
          mem_univ, and_true] at hi <;> grind
    exact Prod.ext (Finset.ext fun i => (h i).1)
      (Prod.ext (Finset.ext fun i => (h i).2.1) (Finset.ext fun i => (h i).2.2))
  · rintro rfl i
    simp only [letters, pattern, mem_filter, mem_univ, true_and]
    split_ifs <;> simp only [mem_singleton, mem_erase, mem_univ, and_true] <;> grind

private theorem card_patternFiber (a c : ι → F) (p : Pattern ι)
    (hu : p.1 ⊆ mismatches a c) (hw : p.2.1 ⊆ mismatches a c \ p.1)
    (hv : p.2.2 ⊆ univ \ mismatches a c) :
    (Fintype.piFinset (letters a c p)).card =
      (Fintype.card F - 2) ^ p.2.1.card * (Fintype.card F - 1) ^ p.2.2.card := by
  rw [Fintype.card_piFinset]
  calc
    _ = ∏ i, (if i ∈ p.2.1 then Fintype.card F - 2 else 1) *
          (if i ∈ p.2.2 then Fintype.card F - 1 else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hn : i ∈ p.2.1
      · have hi := mem_sdiff.mp (hw hn)
        have hne := (mem_filter.mp hi.1).2
        have hm : i ∉ p.2.2 := fun hm => (mem_sdiff.mp (hv hm)).2 hi.1
        have hc : c i ∈ (univ : Finset F).erase (a i) := by simp [hne.symm]
        simp [letters, hn, hm, hi.2, card_erase_of_mem hc, card_erase_of_mem (mem_univ _),
          Nat.sub_sub]
      · by_cases hm : i ∈ p.2.2
        · have hp : i ∉ p.1 := fun hp => (mem_sdiff.mp (hv hm)).2 (hu hp)
          simp [letters, hp, hn, hm, card_erase_of_mem (mem_univ _)]
        · by_cases hp : i ∈ p.1 <;> simp [letters, hp, hn, hm]
    _ = _ := by rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Fintype.prod_ite_mem]; simp

private def patterns (s : Finset ι) (u w v : ℕ) : Finset (Pattern ι) :=
  ((s.powersetCard u).sigma fun U => (s \ U).powersetCard w ×ˢ
      (univ \ s).powersetCard v).map (Equiv.sigmaEquivProd _ _).toEmbedding

private theorem mem_patterns {s : Finset ι} {u w v : ℕ} {p : Pattern ι} :
    p ∈ patterns s u w v ↔
      p.1 ⊆ s ∧ p.2.1 ⊆ s \ p.1 ∧ p.2.2 ⊆ univ \ s ∧ profile p = (u, w, v) := by
  rcases p with ⟨U, W, V⟩
  simp [patterns, mem_sigma, mem_product, profile, and_assoc, and_left_comm,
    and_comm]

private theorem card_patterns (s : Finset ι) (u w v : ℕ) :
    (patterns s u w v).card = s.card.choose u * (s.card - u).choose w *
      (Fintype.card ι - s.card).choose v := by
  rw [patterns, card_map, card_sigma]
  calc
    _ = ∑ _U ∈ s.powersetCard u, (s.card - u).choose w * (Fintype.card ι - s.card).choose v := by
      apply Finset.sum_congr rfl
      intro U hU
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hU
      simp [card_sdiff_of_subset hsub, card_sdiff_of_subset (subset_univ s), hcard]
    _ = _ := by simp [mul_assoc]

private theorem card_profile (a c : ι → F) (u w v : ℕ) :
    (univ.filter fun b => profile (pattern a c b) = (u, w, v)).card =
      (hammingDist a c).choose u * (hammingDist a c - u).choose w *
        (Fintype.card F - 2) ^ w * (Fintype.card ι - hammingDist a c).choose v *
        (Fintype.card F - 1) ^ v := by
  let s := mismatches a c
  let S := univ.filter fun b => profile (pattern a c b) = (u, w, v)
  have hs : (S : Set (ι → F)).MapsTo (pattern a c) (patterns s u w v) := by
    intro b hb
    obtain ⟨hu, hw, hv⟩ := pattern_valid a c b
    exact mem_patterns.mpr ⟨hu, hw, hv, (mem_filter.mp (mem_coe.mp hb)).2⟩
  change S.card = _
  -- Group the words with these counts by their actual coordinate sets.
  rw [card_eq_sum_card_fiberwise hs]
  calc
    _ = ∑ _p ∈ patterns s u w v, (Fintype.card F - 2) ^ w * (Fintype.card F - 1) ^ v := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hu, hw, hv, hprof⟩ := mem_patterns.mp hp
      have hf : S.filter (fun b => pattern a c b = p) = Fintype.piFinset (letters a c p) := by
        ext b
        simp only [S, mem_filter, mem_univ, true_and, mem_patternFiber a c b p hu hw hv]
        exact ⟨And.right, fun h => ⟨h ▸ hprof, h⟩⟩
      have hw' : p.2.1.card = w := congrArg (fun k : ℕ × ℕ × ℕ => k.2.1) hprof
      have hv' : p.2.2.card = v := congrArg (fun k : ℕ × ℕ × ℕ => k.2.2) hprof
      rw [hf, card_patternFiber a c p hu hw hv, hw', hv']
    _ = _ := by
      simp only [sum_const, smul_eq_mul, card_patterns]
      change (hammingDist a c).choose u * (hammingDist a c - u).choose w * _ * (_ * _) = _
      ac_rfl

/-- **Intersection of Hamming spheres.** For two words `a`, `c` at Hamming distance `n` on
`l` coordinates over a `q`-letter alphabet, count the words at distances `r` from `a` and `m`
from `c`. Sum over triples `(u, w, v)` of nonnegative integers satisfying `u + w + v = r`
and `n + v = m + u`. The contribution is
$\binom{n}{u}\binom{n-u}{w}(q-2)^w\binom{l-n}{v}(q-1)^v$.
Binomial coefficients discard infeasible coordinate choices. The differences in the summand
are natural-number subtractions, and `0 ^ 0 = 1` in particular for `q = 2`. No order on the
radii is required. This is the counting identity in Belavkin et al., *Journal of Mathematical
Biology* (2016), Appendix 1, Proposition 1, equation (9). -/
public theorem card_sphere_intersection (a c : ι → F) (r m : ℕ) :
    let n := hammingDist a c
    let l := Fintype.card ι
    let q := Fintype.card F
    (univ.filter fun b => hammingDist a b = r ∧ hammingDist c b = m).card =
      ∑ k ∈ (range (r + 1) ×ˢ range (r + 1) ×ˢ range (r + 1)).filter
        (fun k => k.1 + k.2.1 + k.2.2 = r ∧ n + k.2.2 = m + k.1),
        n.choose k.1 * (n - k.1).choose k.2.1 * (q - 2) ^ k.2.1 *
          (l - n).choose k.2.2 * (q - 1) ^ k.2.2 := by
  let n := hammingDist a c
  let S := univ.filter fun b => hammingDist a b = r ∧ hammingDist c b = m
  let I := (range (r + 1) ×ˢ range (r + 1) ×ˢ range (r + 1)).filter
    fun k => k.1 + k.2.1 + k.2.2 = r ∧ n + k.2.2 = m + k.1
  have hs : (S : Set (ι → F)).MapsTo (fun b => profile (pattern a c b)) I := by
    intro b hb
    obtain ⟨hr, hm⟩ := (mem_filter.mp (mem_coe.mp hb)).2
    obtain ⟨hd₁, hd₂⟩ := distances_of_profile a c b
    simp only [I, n, mem_coe, mem_filter, mem_product, mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  change S.card = ∑ k ∈ I, _
  rw [card_eq_sum_card_fiberwise hs]
  apply Finset.sum_congr rfl
  rintro ⟨u, w, v⟩ hk
  obtain ⟨h₁, h₂⟩ := (mem_filter.mp hk).2
  change u + w + v = r at h₁
  change hammingDist a c + v = m + u at h₂
  have hf : S.filter (fun b => profile (pattern a c b) = (u, w, v)) =
      univ.filter (fun b => profile (pattern a c b) = (u, w, v)) := by
    ext b
    simp only [S, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hb
    obtain ⟨hd₁, hd₂⟩ := distances_of_profile a c b
    rw [hb] at hd₁ hd₂
    change hammingDist a b = u + w + v at hd₁
    change hammingDist c b + u = hammingDist a c + v at hd₂
    exact ⟨hd₁.trans h₁, Nat.add_right_cancel (hd₂.trans h₂)⟩
  rw [hf, card_profile]

end Hamming
