/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
import CSLibExt.Bioinformatics.Haplotyping.FuzzyConflictGraph
import Mathlib.Data.Rat.BigOperators


/-!
# Inter-fragment distance and the fuzzy conflict graph

The site score, coverage, rational fragment distance, and cut and total weights use the
variant-matrix interface. For fragments that each cover a SNP, the theorem gives the distance
range, the disjoint-coverage pivot, the uniform cut sum, and the upper bound for every cut.
The proof uses the public real-valued fuzzy-graph results after identifying coverage sets,
casting distances, converting Boolean cuts to vertex subsets, and pairing symmetric edges.
Two uncovered sites score `1/2` rather than Eq. (1)'s `0`, but that pair never enters `Δ`,
which sums only over SNPs covered by either fragment.

Sources: S. Mazrouee and W. Wang, "FastHap: fast and accurate single individual
haplotype reconstruction using fuzzy conflict graphs", Bioinformatics 30(17)
(2014) i371–i378, https://doi.org/10.1093/bioinformatics/btu442, PMCID PMC4147895,
Sections 2.2–2.4, Eq. (1)–(3) and Definitions 1–3.
-/

@[expose] public section

namespace WantedExt.Biology.FuzzyConflictGraphWanted

/-- The site score `x ⊗ y` of two sites, each an observed allele `0` or `1` or uncovered: `0` for
equal observed alleles, `1` for a mismatch, and `1/2` when at least one side is uncovered.

Source: S. Mazrouee and W. Wang, "FastHap", Bioinformatics 30(17) (2014),
Section 2.2, Eq. (1). -/
def otimes : Option Bool → Option Bool → ℚ
  | some a, some b => if a = b then 0 else 1
  | _, _ => 1 / 2

/-- The SNPs covered by fragment `i`: those with an observed allele. -/
def covered {m n : ℕ} (X : Fin m → Fin n → Option Bool) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun j => X i j ≠ none)

/-- The inter-fragment distance `Δ`: the average site score over the SNPs covered
by either fragment, and `0` when neither fragment covers any SNP.

Source: S. Mazrouee and W. Wang, "FastHap", Bioinformatics 30(17) (2014),
Section 2.2, Definition 1. -/
def fragDist {m n : ℕ} (X : Fin m → Fin n → Option Bool) (i k : Fin m) : ℚ :=
  (∑ j ∈ covered X i ∪ covered X k, otimes (X i j) (X k j)) /
    ((covered X i ∪ covered X k).card : ℚ)

/-- The weight of the cut `c`, which assigns each fragment to one of two sides, in the fuzzy
conflict graph: the sum of `Δ` over the fragment pairs separated by `c`. The graph is complete,
so every unordered pair `i < k` is an edge.

Source: S. Mazrouee and W. Wang, "FastHap", Bioinformatics 30(17) (2014),
Section 2.4, Eq. (3). -/
def cutWeight {m n : ℕ} (X : Fin m → Fin n → Option Bool) (c : Fin m → Bool) : ℚ :=
  ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k => i < k),
    if c i = c k then 0 else fragDist X i k

/-- The total edge weight of the fuzzy conflict graph: the sum of `Δ` over all
unordered fragment pairs. -/
def totalWeight {m n : ℕ} (X : Fin m → Fin n → Option Bool) : ℚ :=
  ∑ i : Fin m, ∑ k ∈ Finset.univ.filter (fun k => i < k), fragDist X i k

open Finset Cslib.Bioinformatics.Haplotyping.FuzzyConflictGraph

private theorem fragDist_cast {m n : ℕ} (X : Fin m → Fin n → Option Bool)
    (hcov : ∀ i, ∃ j, (X i j).isSome) (i k : Fin m) :
    (fragDist X i k : ℝ) = interFragmentDist (X i) (X k) := by
  have hu : covered X i ∪ covered X k = coveredUnion (X i) (X k) := by
    ext j
    simp [covered, coveredUnion, Option.isSome_iff_ne_none]
  obtain ⟨j, hj⟩ := hcov i
  have hp : 0 < (covered X i ∪ covered X k).card := by
    apply card_pos.mpr
    exact ⟨j, mem_union_left _ (by simpa [covered, Option.isSome_iff_ne_none] using hj)⟩
  rw [interFragmentDist, ← hu, ite_eq_right hp.ne', fragDist]
  push_cast
  congr 1
  apply sum_congr rfl
  intro j hj
  cases hi : X i j with
  | none => cases hk : X k j <;> simp_all [covered, coveredUnion, otimes, alleleDissim]
  | some a =>
    cases hk : X k j with
    | none => norm_num [otimes, alleleDissim]
    | some b => by_cases hab : a = b <;> simp [otimes, alleleDissim, hab]

private theorem sum_triangle {m : ℕ} (w : Fin m → Fin m → ℝ)
    (hs : ∀ i k, w i k = w k i) (hd : ∀ i, w i i = 0) :
    1 / 2 * (∑ i, ∑ k, w i k) =
      ∑ i, ∑ k ∈ univ.filter (fun k => i < k), w i k := by
  have pair (i k : Fin m) : w i k =
      (if i < k then w i k else 0) + (if k < i then w i k else 0) := by
    rcases lt_trichotomy i k with h | h | h
    · simp [h, not_lt_of_gt h]
    · subst k
      simp [hd]
    · simp [h, not_lt_of_gt h]
  have rev : (∑ i, ∑ k, if k < i then w i k else 0) =
      ∑ i, ∑ k, if i < k then w i k else 0 := by
    rw [sum_comm]
    simp_rw [hs]
  have hsum := sum_congr (s₁ := univ) rfl (fun i _ =>
    sum_congr (s₁ := univ) rfl (fun k _ => pair i k))
  simp only [sum_add_distrib, rev] at hsum
  simp only [sum_filter]
  linarith only [hsum]

private theorem totalWeight_cast {m n : ℕ} (X : Fin m → Fin n → Option Bool)
    (hcov : ∀ i, ∃ j, (X i j).isSome) :
    (totalWeight X : ℝ) = fuzzyTotalEdgeWeight X := by
  rw [fuzzyTotalEdgeWeight, sum_triangle _ (fuzzyWeight_comm X) (fuzzyWeight_self X)]
  simp only [totalWeight, Rat.cast_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  rw [fuzzyWeight, ite_eq_right (ne_of_lt (mem_filter.mp hk).2), fragDist_cast X hcov]

private noncomputable def cutEquiv (m : ℕ) : (Fin m → Bool) ≃ Finset (Fin m) := by
  classical
  let e : (Fin m → Prop) ≃ Set (Fin m) :=
    ⟨Set.ofPred, fun S i => i ∈ S, fun _ => rfl, fun _ => rfl⟩
  exact ((Equiv.piCongrRight fun _ => Equiv.propEquivBool.symm).trans e).trans
    Fintype.finsetEquivSet.symm

private theorem cutWeight_cast {m n : ℕ} (X : Fin m → Fin n → Option Bool)
    (hcov : ∀ i, ∃ j, (X i j).isSome) (c : Fin m → Bool) :
    (cutWeight X c : ℝ) = fuzzyCutWeight X (cutEquiv m c) := by
  classical
  have hm (i : Fin m) : i ∈ cutEquiv m c ↔ c i = true := by
    simp [cutEquiv, Equiv.propEquivBool]
  have he (i k : Fin m) : (i ∈ cutEquiv m c ↔ k ∈ cutEquiv m c) ↔ c i = c k := by
    rw [hm, hm]
    cases c i <;> cases c k <;> simp
  rw [fuzzyCutWeight, sum_triangle
    (fun i k => if (i ∈ cutEquiv m c ↔ k ∈ cutEquiv m c) then 0 else fuzzyWeight X i k)
    (fun i k => by simp [iff_comm, fuzzyWeight_comm]) (fun i => by simp)]
  simp only [cutWeight, Rat.cast_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  simp only [he]
  by_cases hc : c i = c k
  · simp [hc]
  · simp [hc, fuzzyWeight, ne_of_lt (mem_filter.mp hk).2, fragDist_cast X hcov]

/-- **Range, pivot and random-cut bounds of the inter-fragment distance.** The
inter-fragment distance lies in `[0, 1]`; two fragments sharing no covered
SNP are at the pivot distance `λ = 1/2`; and on the fuzzy conflict graph (the
complete graph on the fragments with edge weights `Δ`), a uniformly random cut
has expected weight half the total edge weight, hence at least half the max-cut
optimum: the average over all `2 ^ m` cuts is `totalWeight / 2`, and every cut
weighs at most `totalWeight`.

Each fragment is assumed to cover at least one SNP, so every union coverage count
is positive.

Sources: S. Mazrouee and W. Wang, "FastHap: fast and accurate single individual
haplotype reconstruction using fuzzy conflict graphs", Bioinformatics 30(17)
(2014) i371–i378, https://doi.org/10.1093/bioinformatics/btu442, Sections 2.2–2.4,
Eq. (1)–(3) and Definitions 1–3. -/
public theorem fragDist_range_pivot_randomCut {m n : ℕ}
    (X : Fin m → Fin n → Option Bool)
    (hcov : ∀ i, ∃ j, (X i j).isSome) :
    (∀ i k, 0 ≤ fragDist X i k ∧ fragDist X i k ≤ 1)
    ∧ (∀ i k, Disjoint (covered X i) (covered X k) → fragDist X i k = 1 / 2)
    ∧ (2 * (∑ c : Fin m → Bool, cutWeight X c) = (2 ^ m : ℚ) * totalWeight X)
    ∧ (∀ c : Fin m → Bool, cutWeight X c ≤ totalWeight X)
    := by
  have hr (i k : Fin m) : 0 ≤ fragDist X i k ∧ fragDist X i k ≤ 1 := by
    have h := interFragmentDist_bounds (X i) (X k)
    rw [← fragDist_cast X hcov] at h
    exact_mod_cast h
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro i k hd
    have h := interFragmentDist_of_disjoint (X i) (X k) (fun j hj =>
      (disjoint_left.mp hd)
        (by simpa [covered, Option.isSome_iff_ne_none] using hj.1)
        (by simpa [covered, Option.isSome_iff_ne_none] using hj.2))
    rw [← fragDist_cast X hcov] at h
    apply Rat.cast_injective (α := ℝ)
    simpa using h
  · classical
    have h := average_fuzzyCutWeight X
    have hsum : (∑ S : Finset (Fin m), fuzzyCutWeight X S) =
        ∑ c : Fin m → Bool, (cutWeight X c : ℝ) := by
      rw [← Equiv.sum_comp (cutEquiv m) (fuzzyCutWeight X)]
      exact sum_congr rfl (fun c _ => (cutWeight_cast X hcov c).symm)
    rw [hsum, ← totalWeight_cast X hcov, Fintype.card_fin] at h
    have hp : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have he := (div_eq_iff hp).mp h
    have hh : 2 * (∑ c : Fin m → Bool, (cutWeight X c : ℝ)) =
        (2 : ℝ) ^ m * (totalWeight X : ℝ) := by linarith only [he]
    exact_mod_cast hh
  · intro c
    have h := half_fuzzyCutWeight_le_average X (cutEquiv m c)
    rw [average_fuzzyCutWeight, ← cutWeight_cast X hcov c, ← totalWeight_cast X hcov] at h
    have hh : (cutWeight X c : ℝ) ≤ (totalWeight X : ℝ) := by linarith only [h]
    exact_mod_cast hh

end WantedExt.Biology.FuzzyConflictGraphWanted
