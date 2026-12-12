/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FiberPacking
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Dist

/-! # Weighted stars in the path-difference and quadratic-assignment reductions

In the two trees of Figure 1 each leaf has a pendant edge of length `10` or `10.5`,
respectively. The other edges, from the root to the centers of the stars, have length `1`.
Consequently the two leaf paths have integral lengths even when the pendant length is `10.5`.
The pair set is explicit: a sum over all ordered distinct pairs and a sum over two-element
subsets have different numerical thresholds. The diagonal contributes zero to both distances.
-/

@[expose] public section

namespace Phylogenetics.WeightedStar

/-- Given a leaf type `L` and a map `block : L → I` to star centers, both with decidable
 equality, the path in the two-level tree has length zero on the diagonal, `span` between
 distinct leaves of one star, and `span + 2` otherwise. Here `span` is twice the common
 pendant length and each center has a unit edge to the common root.

Sources: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, arXiv:1803.05866v1,
Figure 1 and the proof of Lemma 3.1. -/
def pathLength {L I : Type*} [DecidableEq L] [DecidableEq I]
    (span : ℕ) (block : L → I) (x y : L) : ℕ :=
  if x = y then 0 else if block x = block y then span else span + 2

/-- For two leaf sets and two sets of star centers, all with decidable equality, sum the `q`th
 powers of the absolute path-length differences over a specified finite set of leaf pairs `s`.
 `a, b` assign leaves to centers; `e` bijects the two leaf sets. The source and target pendant
 spans are `20` and `21`, respectively. Exponents one and two give the absolute and squared
 objectives; at exponent zero the natural-power convention is `0 ^ 0 = 1`.

Sources: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, arXiv:1803.05866v1,
Lemma 3.1 and the proof of Theorem 4.1; other exponents are a common generalization. -/
def pairCost {L K I J : Type*} [DecidableEq L] [DecidableEq K] [DecidableEq I] [DecidableEq J]
    (a : L → I) (b : K → J) (e : L ≃ K) (s : Finset (L × L)) (q : ℕ) : ℕ :=
  ∑ p ∈ s, (Nat.dist (pathLength 20 a p.1 p.2) (pathLength 21 b (e p.1) (e p.2))) ^ q

/-- For any two leaf-to-center maps `a, b` on types with decidable equality, a leaf bijection `e`,
 any finite set `s` of ordered representatives of distinct leaf pairs, and natural exponent `q`,
 the cost is `|s| + (3^q - 1) times the number of split pairs`. A split pair lies in one source
 star but in different target stars. Thus the excess per split pair is two for absolute error
 and eight for squared error. The same formula counts both orientations when both belong to `s`.

Sources: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, arXiv:1803.05866v1,
Lemma 3.1 and Theorem 4.1 (proofs); arbitrary pair sets and exponents are derived here. -/
theorem pairCost_eq {L K I J : Type*} [DecidableEq L] [DecidableEq K]
    [DecidableEq I] [DecidableEq J] (a : L → I) (b : K → J) (e : L ≃ K)
    (s : Finset (L × L)) (hs : ∀ p ∈ s, p.1 ≠ p.2) (q : ℕ) :
    pairCost a b e s q = s.card + (3 ^ q - 1) *
      (s.filter fun p => a p.1 = a p.2 ∧ b (e p.1) ≠ b (e p.2)).card := by
  let split := fun p : L × L => a p.1 = a p.2 ∧ b (e p.1) ≠ b (e p.2)
  have hpos : 0 < (3 : ℕ) ^ q := Nat.pow_pos (by decide)
  calc
    pairCost a b e s q = ∑ p ∈ s, (1 + (3 ^ q - 1) * (if split p then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      have h := hs p hp
      have h' := e.injective.ne h
      by_cases ha : a p.1 = a p.2 <;> by_cases hb : b (e p.1) = b (e p.2) <;>
        simp [pathLength, h, h', ha, hb, split, Nat.dist]
      omega
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [split]

private theorem pairCost_le_card_iff {L K I J : Type*} [DecidableEq L] [DecidableEq K]
    [DecidableEq I] [DecidableEq J] (a : L → I) (b : K → J) (e : L ≃ K) (q : ℕ)
    (s : Finset (L × L)) (hs : ∀ p ∈ s, p.1 ≠ p.2)
    (cover : ∀ x y : L, x ≠ y → (x, y) ∈ s ∨ (y, x) ∈ s) :
    pairCost a b e s (q + 1) ≤ s.card ↔ (b ∘ e).FactorsThrough a := by
  let split := fun p : L × L => a p.1 = a p.2 ∧ b (e p.1) ≠ b (e p.2)
  rw [pairCost_eq a b e s hs]
  change s.card + (3 ^ (q + 1) - 1) * (s.filter split).card ≤ s.card ↔ _
  have hpow : 0 < 3 ^ (q + 1) - 1 := by
    have h : 0 < (3 : ℕ) ^ q := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega
  constructor
  · intro h x y hxy
    by_contra hn
    have hne : x ≠ y := fun h => hn (congrArg (b ∘ e) h)
    have hm : (s.filter split).Nonempty := by
      rcases cover x y hne with hmem | hmem
      · exact ⟨(x, y), Finset.mem_filter.mpr ⟨hmem, hxy, hn⟩⟩
      · exact ⟨(y, x), Finset.mem_filter.mpr ⟨hmem, hxy.symm, Ne.symm hn⟩⟩
    have := Nat.mul_pos hpow (Finset.card_pos.mpr hm)
    omega
  · intro h
    have hz : (s.filter split).card = 0 := Finset.card_filter_eq_zero_iff.mpr
      fun _ _ hp => hp.2 (h hp.1)
    simp [hz]

/-- Let `a` and `b` assign leaves to centers, with a finite source leaf set `L` and decidable
 equality on both leaf and center types. For any leaf bijection `e` and positive exponent `q+1`,
 the ordered-pair cost is at most `|L|² - |L|` exactly when no source star is split by `e`.
 The threshold is the number of ordered distinct leaf pairs, including zero for at most one leaf.

Sources: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, arXiv:1803.05866v1,
Lemma 3.1 and Theorem 4.1 (proofs); stated here with both orientations counted. -/
theorem orderedCost_le_iff {L K I J : Type*} [Fintype L] [DecidableEq L] [DecidableEq K]
    [DecidableEq I] [DecidableEq J] (a : L → I) (b : K → J) (e : L ≃ K) (q : ℕ) :
    pairCost a b e Finset.univ.offDiag (q + 1) ≤ Fintype.card L * Fintype.card L - Fintype.card L ↔
      (b ∘ e).FactorsThrough a := by
  simpa only [Finset.offDiag_card, Finset.card_univ] using
    pairCost_le_card_iff a b e q Finset.univ.offDiag
      (fun _ hp => (Finset.mem_offDiag.mp hp).2.2)
      (fun _ _ h => Or.inl (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩))

/-- For finite leaf sets `L, K`, nonempty target center type `J`, decidable equality on both
 leaf and center types, maps `a : L → I`, `b : K → J` and positive exponent `q+1`, some leaf
 bijection attains ordered-pair cost at most `|L|² - |L|` iff source stars can be assigned intact
 to target centers with exactly the prescribed leaf count at every target center. Taking the
 target fibers all of size `S` gives equal-sum packing of the source star sizes into those bins.

Sources: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, arXiv:1803.05866v1,
Lemma 3.1 and Theorem 4.1 (proofs); the arbitrary capacities and ordered normalization are
 derived here. -/
theorem exists_orderedCost_le_iff_packing {L K I J : Type*} [Fintype L] [Fintype K]
    [DecidableEq L] [DecidableEq K] [DecidableEq I] [DecidableEq J] [Nonempty J]
    (a : L → I) (b : K → J) (q : ℕ) :
    (∃ e : L ≃ K, pairCost a b e Finset.univ.offDiag (q + 1) ≤
      Fintype.card L * Fintype.card L - Fintype.card L) ↔
      ∃ f : I → J, ∀ j, Fintype.card {x // f (a x) = j} = Fintype.card {y // b y = j} := by
  exact (exists_congr fun e => orderedCost_le_iff a b e q).trans
    (Function.exists_equiv_factorsThrough_iff_fiber_card a b)

/-- For finite leaf sets `L, K` with `L` linearly ordered, a nonempty target center type and
 decidable equality on `K` and the center types, fix the star assignments `a, b` and an exponent
 `q+1 > 0`. Counting each pair of distinct leaves just once, some bijection has cost at most
 `choose (card L) 2` iff the source stars can be packed whole into the target star capacities.
 The linear order serves only to select one orientation of each unordered pair.

Sources: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, arXiv:1803.05866v1,
Lemma 3.1 and Theorem 4.1 (proofs); extended to arbitrary capacities and positive exponents. -/
theorem exists_unorderedCost_le_iff_packing {L K I J : Type*} [Fintype L] [Fintype K]
    [LinearOrder L] [DecidableEq K] [DecidableEq I] [DecidableEq J] [Nonempty J]
    (a : L → I) (b : K → J) (q : ℕ) :
    (∃ e : L ≃ K, pairCost a b e (((Finset.univ : Finset L) ×ˢ Finset.univ).filter
      fun p => p.1 < p.2) (q + 1) ≤ (Fintype.card L).choose 2) ↔
      ∃ f : I → J, ∀ j, Fintype.card {x // f (a x) = j} = Fintype.card {y // b y = j} := by
  let s := ((Finset.univ : Finset L) ×ˢ Finset.univ).filter fun p => p.1 < p.2
  have hc : s.card = (Fintype.card L).choose 2 := Finset.card_product_filter_lt (s := Finset.univ)
  refine (exists_congr fun e => ?_).trans (Function.exists_equiv_factorsThrough_iff_fiber_card a b)
  rw [← hc]
  apply pairCost_le_card_iff a b e q s (fun _ hp => (Finset.mem_filter.mp hp).2.ne)
  intro x y h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact Or.inl (Finset.mem_filter.mpr ⟨by simp, hlt⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨by simp, hgt⟩)

/-- For finite leaf sets `L, K`, leaf-to-center maps `a, b`, decidable equality on leaf and
 center types, and a leaf bijection `e`, the ordered squared path error is the sum of the
 squared entries of the two path matrices plus twice the signed assignment objective. The
 latter multiplies the *negative* source length by the target length at the assigned leaves.
 All sums omit the zero diagonal; the first two are independent of `e`.

Sources: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, arXiv:1803.05866v1,
Section 4, equation (1) and the equivalence preceding Theorem 4.1. -/
theorem orderedSquaredCost_eq_assignment {L K I J : Type*} [Fintype L] [Fintype K]
    [DecidableEq L] [DecidableEq K] [DecidableEq I] [DecidableEq J]
    (a : L → I) (b : K → J) (e : L ≃ K) :
    (pairCost a b e Finset.univ.offDiag 2 : ℤ) =
      (∑ p ∈ Finset.univ.offDiag, (pathLength 20 a p.1 p.2 : ℤ) ^ 2) +
      (∑ p ∈ Finset.univ.offDiag, (pathLength 21 b p.1 p.2 : ℤ) ^ 2) +
      2 * ∑ p ∈ Finset.univ.offDiag, -(pathLength 20 a p.1 p.2 : ℤ) *
        (pathLength 21 b (e p.1) (e p.2) : ℤ) := by
  have reindex : (∑ p ∈ (Finset.univ : Finset L).offDiag,
        (pathLength 21 b (e p.1) (e p.2) : ℤ) ^ 2) =
      ∑ p ∈ (Finset.univ : Finset K).offDiag, (pathLength 21 b p.1 p.2 : ℤ) ^ 2 := by
    apply Finset.sum_equiv (e.prodCongr e)
    · intro p
      simp [Finset.mem_offDiag]
    · exact fun _ _ => rfl
  rw [← reindex, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    pairCost, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have h := (Finset.mem_offDiag.mp hp).2.2
  have h' := e.injective.ne h
  by_cases ha : a p.1 = a p.2 <;> by_cases hb : b (e p.1) = b (e p.2) <;>
    simp only [pathLength, ite_eq_right h, ite_eq_right h', ha, hb, ↓reduceIte] <;> decide

end Phylogenetics.WeightedStar
