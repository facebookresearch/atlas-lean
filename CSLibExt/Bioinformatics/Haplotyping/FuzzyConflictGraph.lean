/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Inter-fragment distance and fuzzy conflict graphs

S. Mazrouee and W. Wang, *FastHap: fast and accurate single individual haplotype reconstruction
using fuzzy conflict graphs*, Bioinformatics 30 (2014),
<https://doi.org/10.1093/bioinformatics/btu442>.
Section 2.1 describes the variant matrix. Section 2.2 gives the distance (equations (1)–(2))
and its pivot. Section 2.3 defines the graph; section 2.4 gives the random-cut bound (equation (3)).

A matrix is a family of rows `ι → Fin n → Option Bool`, with the same allele encoding as
`ReadData.allele`. Neither sequencing-error probabilities nor a nonempty-row assumption are needed.
The sum excludes sites missing in both rows, as specified in the prose following equation (2).
The paper gives no quotient for an empty covered union; we extend the distance there by its neutral
pivot, one half. The graph objective and the MEC score are distinct: the cut bound is not an
approximation guarantee for MEC.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.FuzzyConflictGraph

open Finset

variable {n : ℕ}

/-- For two observed Boolean alleles, return zero for equality and one for inequality.
If either call is missing, return one half. Two missing calls never enter the fragment sum. -/
noncomputable def alleleDissim : Option Bool → Option Bool → ℝ
  | some a, some b => if a = b then 0 else 1
  | _, _ => 1 / 2

/-- For any two calls, including missing calls, their dissimilarity lies in `[0,1]`. -/
theorem alleleDissim_bounds (x y : Option Bool) : 0 ≤ alleleDissim x y ∧ alleleDissim x y ≤ 1 := by
  cases x with
  | none => norm_num [alleleDissim]
  | some a => cases y with
    | none => norm_num [alleleDissim]
    | some b => by_cases h : a = b <;> simp [alleleDissim, h]

/-- For any two calls, exchanging their order preserves allele dissimilarity. -/
theorem alleleDissim_comm (x y : Option Bool) : alleleDissim x y = alleleDissim y x := by
  cases x <;> cases y <;> simp [alleleDissim, eq_comm]

/-- For every Boolean allele `a`, two observations of `a` have dissimilarity zero. -/
@[simp] theorem alleleDissim_self (a : Bool) : alleleDissim (some a) (some a) = 0 := by
  simp [alleleDissim]

/-- For every Boolean allele `a`, observing `a` and its complement gives dissimilarity one. -/
@[simp] theorem alleleDissim_not (a : Bool) : alleleDissim (some a) (some (!a)) = 1 := by
  cases a <;> rfl

/-- If the first call is missing, its dissimilarity to any second call is one half. -/
@[simp] theorem alleleDissim_none (y : Option Bool) : alleleDissim none y = 1 / 2 := by
  cases y <;> rfl

variable (f g : Fin n → Option Bool)

/-- For any two rows on `n` SNPs, the union consists of exactly the sites observed by either row.
Its cardinality is the normalization factor `T` in section 2.2, equation (2). -/
def coveredUnion : Finset (Fin n) := univ.filter fun j => (f j).isSome ∨ (g j).isSome

/-- Exchanging any two rows preserves their union of observed sites. -/
theorem coveredUnion_comm : coveredUnion f g = coveredUnion g f := by
  simp only [coveredUnion, or_comm]

/-- If the covered union is nonempty, the distance is the sum of allele dissimilarities on
that union divided by its size (section 2.2, equation (2)). If `T = 0`, return one half by
convention here: the paper gives no value for the zero-denominator case. -/
noncomputable def interFragmentDist : ℝ :=
  if (coveredUnion f g).card = 0 then 1 / 2
  else (∑ j ∈ coveredUnion f g, alleleDissim (f j) (g j)) / (coveredUnion f g).card

/-- For any two rows, including rows of length zero, the distance is between zero and one. -/
theorem interFragmentDist_bounds : 0 ≤ interFragmentDist f g ∧ interFragmentDist f g ≤ 1 := by
  unfold interFragmentDist
  split_ifs with h
  · norm_num
  have hpos : (0 : ℝ) < (coveredUnion f g).card := by exact_mod_cast Nat.pos_of_ne_zero h
  refine ⟨div_nonneg (sum_nonneg fun j _ => (alleleDissim_bounds (f j) (g j)).1) hpos.le, ?_⟩
  apply (div_le_one hpos).2
  simpa using sum_le_card_nsmul (coveredUnion f g) _ (1 : ℝ)
    (fun j _ => (alleleDissim_bounds (f j) (g j)).2)

/-- For any two rows, their normalized distance is unchanged when the rows are exchanged. -/
theorem interFragmentDist_comm : interFragmentDist f g = interFragmentDist g f := by
  simp only [interFragmentDist, coveredUnion_comm f g, alleleDissim_comm (f _) (g _)]

private theorem dist_eq_const (c : ℝ) (h : 0 < (coveredUnion f g).card)
    (hs : ∀ j ∈ coveredUnion f g, alleleDissim (f j) (g j) = c) : interFragmentDist f g = c := by
  rw [interFragmentDist, ite_eq_right h.ne', sum_eq_card_nsmul hs, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr h.ne')

/-- If `f` has at least one observed allele, its normalized distance to itself is zero. -/
theorem interFragmentDist_self (hf : ∃ j, (f j).isSome) : interFragmentDist f f = 0 := by
  obtain ⟨j, hj⟩ := hf
  apply dist_eq_const f f 0 (card_pos.mpr ⟨j, by simp [coveredUnion, hj]⟩)
  intro k hk
  cases h : f k with
  | none => simp [coveredUnion, h] at hk
  | some _ => simp

/-- If the two rows never both observe the same site, their distance is one half, including
when neither row observes any site. -/
theorem interFragmentDist_of_disjoint (hd : ∀ j, ¬ ((f j).isSome ∧ (g j).isSome)) :
    interFragmentDist f g = 1 / 2 := by
  by_cases h : (coveredUnion f g).card = 0
  · simp [interFragmentDist, h]
  apply dist_eq_const f g _ (Nat.pos_of_ne_zero h)
  intro j _
  have hj := hd j
  cases hf : f j <;> cases hg : g j <;> simp_all [alleleDissim]

/-- If the covered union is nonempty, coverage agrees at every site, and the calls differ
wherever `f` is observed, then the distance of `f` and `g` is one. -/
theorem interFragmentDist_of_opposite (h : 0 < (coveredUnion f g).card)
    (hc : ∀ j, (f j).isSome ↔ (g j).isSome) (hd : ∀ j, (f j).isSome → f j ≠ g j) :
    interFragmentDist f g = 1 := by
  apply dist_eq_const f g 1 h
  intro j hj
  have he := hc j
  have hn := hd j
  cases hf : f j <;> cases hg : g j <;> simp_all [coveredUnion, alleleDissim]

/-- For any two rows, count the jointly observed sites at which the alleles differ. -/
def sharedMismatches : ℕ :=
  ((coveredUnion f g).filter fun j => (f j).isSome ∧ (g j).isSome ∧ f j ≠ g j).card

/-- For any two rows, count equal calls within their covered union: these are precisely the
jointly observed sites at which the alleles agree. -/
def sharedMatches : ℕ := ((coveredUnion f g).filter fun j => f j = g j).card

/-- For any two rows, count the sites covered by exactly one of them. -/
def oneSidedSites : ℕ := ((coveredUnion f g).filter fun j => (f j).isSome ≠ (g j).isSome).card

/-- For any two rows, the size of their covered union equals the number of shared mismatches
plus the number of shared matches plus the number of sites covered on just one side. -/
theorem coveredUnion_card_eq :
    (coveredUnion f g).card = sharedMismatches f g + sharedMatches f g + oneSidedSites f g := by
  simp only [sharedMismatches, sharedMatches, oneSidedSites, card_filter, ← sum_add_distrib]
  conv_lhs => rw [card_eq_sum_ones]
  apply sum_congr rfl
  intro j hj
  cases hf : f j <;> cases hg : g j <;> simp_all [coveredUnion]
  split_ifs <;> simp_all

/-- For rows whose covered union has positive size `T`, twice `T` times their distance is
twice the number of shared mismatches plus the number of one-sided sites. Matches add zero. -/
theorem interFragmentDist_decomposition (h : 0 < (coveredUnion f g).card) :
    2 * (interFragmentDist f g * (coveredUnion f g).card) =
      2 * (sharedMismatches f g : ℝ) + oneSidedSites f g := by
  rw [interFragmentDist, ite_eq_right h.ne', div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h.ne')]
  simp only [sharedMismatches, oneSidedSites, ← sum_boole, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  cases hf : f j <;> cases hg : g j <;> simp_all [coveredUnion, alleleDissim]

private theorem centered_weight (h : 0 < (coveredUnion f g).card) :
    2 * (interFragmentDist f g * (coveredUnion f g).card) - (coveredUnion f g).card =
      (sharedMismatches f g : ℝ) - sharedMatches f g := by
  have hc : ((coveredUnion f g).card : ℝ) = sharedMismatches f g + (sharedMatches f g : ℝ) +
      oneSidedSites f g := by exact_mod_cast coveredUnion_card_eq f g
  linarith only [hc, interFragmentDist_decomposition f g h]

/-- If the covered union has positive size, the distance is below one half exactly when
shared mismatches are fewer than shared matches. -/
theorem interFragmentDist_lt_half_iff (h : 0 < (coveredUnion f g).card) :
    interFragmentDist f g < 1 / 2 ↔ sharedMismatches f g < sharedMatches f g := by
  have ht : (0 : ℝ) < (coveredUnion f g).card := by exact_mod_cast h
  rw [← mul_lt_mul_iff_of_pos_right ht, ← Nat.cast_lt (α := ℝ)]
  constructor <;> intro he <;> linarith only [centered_weight f g h, he]

/-- If the covered union has positive size, the distance exceeds one half exactly when
shared matches are fewer than shared mismatches. -/
theorem half_lt_interFragmentDist_iff (h : 0 < (coveredUnion f g).card) :
    1 / 2 < interFragmentDist f g ↔ sharedMatches f g < sharedMismatches f g := by
  have ht : (0 : ℝ) < (coveredUnion f g).card := by exact_mod_cast h
  rw [← mul_lt_mul_iff_of_pos_right ht, ← Nat.cast_lt (α := ℝ)]
  constructor <;> intro he <;> linarith only [centered_weight f g h, he]

/-- If the covered union has positive size, the distance equals one half exactly when the
numbers of shared matches and shared mismatches agree. -/
theorem interFragmentDist_eq_half_iff (h : 0 < (coveredUnion f g).card) :
    interFragmentDist f g = 1 / 2 ↔ sharedMatches f g = sharedMismatches f g := by
  rw [eq_iff_le_not_lt, ← not_lt, interFragmentDist_lt_half_iff f g h,
    half_lt_interFragmentDist_iff f g h]
  omega

/-- For a row `f` and a fully specified haplotype `h`, count observed sites disagreeing with
`h`. Missing calls are not errors. This is the covered-site count used by `ReadData.rowFlips`. -/
def coveredHamming (h : Fin n → Bool) : ℕ :=
  ((univ.filter fun j => f j ≠ none).filter fun j => f j ≠ some (h j)).card

variable {ι : Type*}

/-- For a finite family of rows and any two candidate haplotypes, the MEC objective is the
sum of the smaller covered Hamming distance in each row. No complementarity is required. -/
def mecScore [Fintype ι] (X : ι → Fin n → Option Bool) (h₁ h₂ : Fin n → Bool) : ℕ :=
  ∑ i, min (coveredHamming (X i) h₁) (coveredHamming (X i) h₂)

/-- For any real matrix on a finite vertex type, take half the sum over all ordered pairs.
For symmetric weights with zero diagonal, this counts each undirected edge's weight once. -/
noncomputable def totalEdgeWeight [Fintype ι] (W : ι → ι → ℝ) : ℝ :=
  1 / 2 * ∑ i, ∑ k, W i k

/-- For any real matrix on a finite vertex type with decidable equality, take half the sum
of ordered weights with exactly one endpoint in `S`. For symmetric weights this counts each
crossing edge once. Neither sign nor diagonal assumptions are needed for the definition. -/
noncomputable def cutWeight [Fintype ι] [DecidableEq ι] (W : ι → ι → ℝ) (S : Finset ι) : ℝ :=
  1 / 2 * ∑ i, ∑ k, if (i ∈ S ↔ k ∈ S) then 0 else W i k

open scoped symmDiff

private theorem sum_crossing_term [Fintype ι] [DecidableEq ι] {i k : ι} (hik : i ≠ k) (w : ℝ) :
    (∑ S : Finset ι, if (i ∈ S ↔ k ∈ S) then 0 else w) = 2 ^ Fintype.card ι / 2 * w := by
  let F (S : Finset ι) : ℝ := if (i ∈ S ↔ k ∈ S) then 0 else w
  let flip : Equiv.Perm (Finset ι) :=
    Function.Involutive.toPerm (fun S => S ∆ {i}) (fun S => symmDiff_symmDiff_cancel_right _ S)
  have pair (S : Finset ι) : F S + F (flip S) = w := by
    change F S + F (S ∆ {i}) = w
    by_cases hi : i ∈ S <;> by_cases hk : k ∈ S <;> simp [F, mem_symmDiff, hi, hk, hik.symm]
  have hs := sum_congr (s₁ := univ) rfl (fun S _ => pair S)
  rw [sum_add_distrib, Equiv.sum_comp flip F] at hs
  simp only [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at hs
  change (∑ S, F S) = _
  linarith only [hs]

/-- On a finite vertex type with decidable equality, if every diagonal weight is zero,
the average over all vertex subsets is exactly half the total edge weight (section 2.4,
equation (3)). With the half-ordered-sum convention neither symmetry nor nonnegativity
is needed for this identity; in particular it holds for a nonnegative undirected graph. -/
theorem average_cutWeight [Fintype ι] [DecidableEq ι] (W : ι → ι → ℝ) (hd : ∀ i, W i i = 0) :
    (∑ S : Finset ι, cutWeight W S) / 2 ^ Fintype.card ι = 1 / 2 * totalEdgeWeight W := by
  have edge (i k : ι) : (∑ S : Finset ι, if (i ∈ S ↔ k ∈ S) then 0 else W i k) =
      2 ^ Fintype.card ι / 2 * W i k := by
    by_cases h : i = k
    · subst k
      simp [hd]
    · exact sum_crossing_term h _
  apply (div_eq_iff (by positivity)).2
  simp only [cutWeight, totalEdgeWeight, ← mul_sum]
  rw [sum_comm (f := fun S i => ∑ k, if (i ∈ S ↔ k ∈ S) then 0 else W i k)]
  simp_rw [sum_comm (f := fun S k => if (_ ∈ S ↔ k ∈ S) then 0 else W _ k), edge]
  simp only [← mul_sum]
  linarith

/-- For any real matrix on a finite vertex type with decidable equality and zero diagonal,
some cut has weight at least half the total. Symmetry and nonnegativity are not needed. -/
theorem exists_cut_ge_half_total [Fintype ι] [DecidableEq ι] (W : ι → ι → ℝ)
    (hd : ∀ i, W i i = 0) : ∃ S : Finset ι, 1 / 2 * totalEdgeWeight W ≤ cutWeight W S := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty univ_nonempty (fun S _ => h S)
  rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_comm] at hs
  exact (average_cutWeight W hd).not_lt ((div_lt_iff₀ (by positivity)).2 hs)

/-- If all entries of a real matrix on finitely many vertices with decidable equality are
nonnegative, every cut weighs at most the total. No diagonal or symmetry assumption is needed. -/
theorem cutWeight_le_total [Fintype ι] [DecidableEq ι] (W : ι → ι → ℝ)
    (hn : ∀ i k, 0 ≤ W i k) (S : Finset ι) : cutWeight W S ≤ totalEdgeWeight W := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact sum_le_sum fun i _ => sum_le_sum fun k _ => by split_ifs <;> simp [hn]

/-- For a nonnegative zero-diagonal matrix on a finite vertex type with decidable equality,
one cut weighs at least half of *every* cut (hence half the optimum). The same witness works
for all comparisons; in the symmetric case these are the ordinary undirected cut weights. -/
theorem exists_cut_ge_half_all [Fintype ι] [DecidableEq ι] (W : ι → ι → ℝ)
    (hd : ∀ i, W i i = 0) (hn : ∀ i k, 0 ≤ W i k) :
    ∃ S : Finset ι, ∀ T : Finset ι, 1 / 2 * cutWeight W T ≤ cutWeight W S := by
  obtain ⟨S, hs⟩ := exists_cut_ge_half_total W hd
  exact ⟨S, fun T => (mul_le_mul_of_nonneg_left (cutWeight_le_total W hn T) (by norm_num)).trans hs⟩

/-- For any family of rows indexed by a type with decidable equality, the fuzzy graph has
weight zero on the diagonal and the normalized fragment distance on every distinct pair
(section 2.3, definition 3). Pivot-weight edges are included. -/
noncomputable def fuzzyWeight [DecidableEq ι] (X : ι → Fin n → Option Bool) (i k : ι) : ℝ :=
  if i = k then 0 else interFragmentDist (X i) (X k)

/-- For any row family with decidable index equality, every fuzzy diagonal weight is zero. -/
@[simp] theorem fuzzyWeight_self [DecidableEq ι] (X : ι → Fin n → Option Bool) (i : ι) :
    fuzzyWeight X i i = 0 := by simp [fuzzyWeight]

/-- For any row family with decidable index equality, exchanging the two vertices preserves
their fuzzy edge weight. -/
theorem fuzzyWeight_comm [DecidableEq ι] (X : ι → Fin n → Option Bool) (i k : ι) :
    fuzzyWeight X i k = fuzzyWeight X k i := by
  by_cases h : i = k
  · subst k
    rfl
  · simp [fuzzyWeight, h, Ne.symm h, interFragmentDist_comm (X i) (X k)]

/-- For any row family with decidable index equality, all fuzzy edge weights are nonnegative. -/
theorem fuzzyWeight_nonneg [DecidableEq ι] (X : ι → Fin n → Option Bool) (i k : ι) :
    0 ≤ fuzzyWeight X i k := by
  unfold fuzzyWeight
  split_ifs
  · exact le_rfl
  · exact (interFragmentDist_bounds _ _).1

/-- For any finite row family with decidable index equality, averaging fuzzy cut weights over
all vertex subsets gives exactly half the total fuzzy edge weight. -/
theorem average_fuzzy_cutWeight [Fintype ι] [DecidableEq ι] (X : ι → Fin n → Option Bool) :
    (∑ S : Finset ι, cutWeight (fuzzyWeight X) S) / 2 ^ Fintype.card ι =
      1 / 2 * totalEdgeWeight (fuzzyWeight X) :=
  average_cutWeight _ (fuzzyWeight_self X)

/-- For any finite row family with decidable index equality, there is a single cut of its
fuzzy graph weighing at least half the total and at least half of every competing cut. -/
theorem exists_fuzzy_cut [Fintype ι] [DecidableEq ι] (X : ι → Fin n → Option Bool) :
    ∃ S : Finset ι, 1 / 2 * totalEdgeWeight (fuzzyWeight X) ≤ cutWeight (fuzzyWeight X) S ∧
      ∀ T : Finset ι, 1 / 2 * cutWeight (fuzzyWeight X) T ≤ cutWeight (fuzzyWeight X) S := by
  obtain ⟨S, hs⟩ := exists_cut_ge_half_total _ (fuzzyWeight_self X)
  refine ⟨S, hs, fun T => ?_⟩
  exact (mul_le_mul_of_nonneg_left (cutWeight_le_total _ (fuzzyWeight_nonneg X) T)
    (by norm_num)).trans hs

end Cslib.Bioinformatics.Haplotyping.FuzzyConflictGraph
