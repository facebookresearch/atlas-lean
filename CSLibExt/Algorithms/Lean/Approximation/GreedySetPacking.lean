/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order

/-!
# Greedy weighted set packing and its `√m` guarantee

There are `n` bids, indexed by `Fin n`. Bid `i` asks for the bundle `S i`, a finite set of goods,
and has value `v i` in a linearly ordered field `K`. A *packing* is a set of bids whose bundles
are pairwise disjoint (`IsPacking`), and its value is the sum of the values of its bids.

`greedyBy S key` is the greedy algorithm for a ranking `key` of the bids: it sorts the bids so
that `key` is nonincreasing (`greedyOrder`, a stable sort of `0, …, n - 1`, so bids with equal
keys keep their index order) and scans them in that order, accepting a bid when its bundle is
disjoint from the bundles of all bids accepted before it (`acceptStep`). Its output is always a
packing (`isPacking_greedyBy`), for every ranking. Every bid with a nonempty bundle is *charged*
to an accepted bid whose bundle meets its own and whose key is at least its own: either itself,
or an accepted bid that comes before it in the scan (`exists_charge_greedyBy`).

`greedyPacking S v` ranks the bids by `v i ^ 2 / |S i|` (`sqrtDensityKey`). For nonnegative
real values and nonempty bundles, this gives the same comparisons as `v i / √|S i|`
(`sqrtDensityKey_le_iff_div_sqrt`), the ranking of Lehmann, O'Callaghan and Shoham. If every
bundle is nonempty and every value is nonnegative, then every packing `T` satisfies
`(∑ j ∈ T, v j) ^ 2 ≤ (∑ j ∈ T, |S j|) * (∑ w ∈ greedyPacking S v, v w) ^ 2`
(`sq_sum_le_sum_card_mul_sq_sum_greedyPacking`), so over a finite set of `m` goods
`∑ j ∈ T, v j ≤ √m * ∑ w ∈ greedyPacking S v, v w` (`sum_le_sqrt_card_mul_sum_greedyPacking`;
`sum_le_sqrt_card_mul_sum_greedyPacking_rat` for rational values). Nothing is assumed about an
optimal packing or a charging map: the charges come from the run of the algorithm.

The proof is the charging argument of Lemma 11.10 in the reference below. Charge each bid `j`
of `T` to an accepted bid `w` as above. The bids charged to `w` have pairwise disjoint bundles
that all meet `S w`, so there are at most `|S w|` of them. By the Cauchy–Schwarz inequality and
`v j ^ 2 * |S w| ≤ v w ^ 2 * |S j|`, their total value `A w` satisfies `A w ^ 2 ≤ N * v w ^ 2`
for `N = ∑ j ∈ T, |S j|`; summing `A w * A u ≤ N * v w * v u` over pairs gives the bound.
Disjointness bounds `N` by the number of goods.

Incentives, payments and the truthfulness of the mechanism built on this allocation rule
(Theorem 11.8 of the reference) are not part of this file.

## References

* L. Blumrosen and N. Nisan, *Combinatorial Auctions*, Chapter 11 of N. Nisan, T. Roughgarden,
  É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press,
  2007, pp. 273–275: the greedy allocation of Figure 11.1 and Lemma 11.10.
* D. Lehmann, L. I. O'Callaghan and Y. Shoham, *Truth revelation in approximately efficient
  combinatorial auctions*, Journal of the ACM 49(5), 2002, 577–602.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.GreedySetPacking

open Finset

variable {α K : Type*} {n : ℕ}

/-- A set `T` of bids is a **packing** for the bundles `S` when the bundles of distinct bids
of `T` are disjoint. -/
def IsPacking (S : Fin n → Finset α) (T : Finset (Fin n)) : Prop :=
  (T : Set (Fin n)).PairwiseDisjoint S

/-- A bid set is a packing if and only if every two distinct members request disjoint bundles. -/
theorem isPacking_iff {S : Fin n → Finset α} {T : Finset (Fin n)} :
    IsPacking S T ↔ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i) (S j) :=
  Iff.rfl

/-- Decide packing by checking disjointness between distinct bids in the finite set. -/
instance [DecidableEq α] (S : Fin n → Finset α) (T : Finset (Fin n)) :
    Decidable (IsPacking S T) :=
  decidable_of_iff _ isPacking_iff.symm

section Algorithm

variable [DecidableEq α] [LinearOrder K]

/-- The list of bid indices `0, …, n - 1`, insertion-sorted by nonincreasing `key`. -/
def greedyOrder (key : Fin n → K) : List (Fin n) :=
  (List.finRange n).insertionSort fun i j => key j ≤ key i

/-- One step of the greedy scan: bid `i` is appended to the accepted bids `acc` when its bundle
is disjoint from the bundle of every accepted bid, and rejected otherwise. -/
def acceptStep (S : Fin n → Finset α) (acc : List (Fin n)) (i : Fin n) : List (Fin n) :=
  if acc.all fun w => decide (Disjoint (S w) (S i)) then acc ++ [i] else acc

/-- The accepted bids of the greedy scan, in the order in which they were accepted. -/
def greedyByList (S : Fin n → Finset α) (key : Fin n → K) : List (Fin n) :=
  (greedyOrder key).foldl (acceptStep S) []

/-- The **greedy allocation** for the ranking `key`: scan the bids in `greedyOrder key` and
accept each bid whose bundle is disjoint from those already accepted. -/
def greedyBy (S : Fin n → Finset α) (key : Fin n → K) : Finset (Fin n) :=
  (greedyByList S key).toFinset

/-- Every bid index occurs in the scan order for any ranking key. -/
theorem mem_greedyOrder (key : Fin n → K) (i : Fin n) : i ∈ greedyOrder key := by
  simp [greedyOrder]

/-- In the scan order, each earlier bid has key at least that of each later bid. -/
theorem pairwise_greedyOrder (key : Fin n → K) :
    (greedyOrder key).Pairwise fun i j => key j ≤ key i :=
  List.pairwise_insertionSort _ _

/-- Suppose the remaining list `L` is in nonincreasing key order, the accepted bids `acc` belong
to the prefix `P` and have pairwise disjoint bundles, and every key in `acc` is at least every
key in `L`. Scanning `L` preserves pairwise disjointness and retains every bid in `acc`. For each
`j` in `L`, either `j` is retained or some final winner `w` intersects its bundle, has key at
least that of `j`, and precedes `j` in `P ++ L`. -/
theorem foldl_acceptStep (S : Fin n → Finset α) (key : Fin n → K) :
    ∀ (P L acc : List (Fin n)), L.Pairwise (fun a b => key b ≤ key a) →
      (∀ a ∈ acc, a ∈ P) → (∀ a ∈ acc, ∀ b ∈ L, key b ≤ key a) →
      acc.Pairwise (fun a b => Disjoint (S a) (S b)) →
      (L.foldl (acceptStep S) acc).Pairwise (fun a b => Disjoint (S a) (S b)) ∧
      (∀ a ∈ acc, a ∈ L.foldl (acceptStep S) acc) ∧
      ∀ j ∈ L, j ∈ L.foldl (acceptStep S) acc ∨
        ∃ w ∈ L.foldl (acceptStep S) acc, ¬Disjoint (S w) (S j) ∧ key j ≤ key w ∧
          [w, j].Sublist (P ++ L)
  | _, [], _, _, _, _, hd => ⟨hd, fun _ h => h, by simp⟩
  | P, i :: L, acc, hL, hP, hacc, hd => by
    rw [List.pairwise_cons] at hL
    have hsub : ∀ a ∈ acc, a ∈ acceptStep S acc i := by
      intro a ha
      unfold acceptStep
      split_ifs <;> simp [ha]
    have hP' : ∀ a ∈ acceptStep S acc i, a ∈ P ++ [i] := by
      intro a ha
      unfold acceptStep at ha
      split_ifs at ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact List.mem_append_left _ (hP a ha)
        · exact List.mem_append_right _ ha
      · exact List.mem_append_left _ (hP a ha)
    have hacc' : ∀ a ∈ acceptStep S acc i, ∀ b ∈ L, key b ≤ key a := by
      intro a ha b hb
      unfold acceptStep at ha
      split_ifs at ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact hacc a ha b (List.mem_cons_of_mem _ hb)
        · rw [List.mem_singleton] at ha
          subst ha
          exact hL.1 b hb
      · exact hacc a ha b (List.mem_cons_of_mem _ hb)
    have hd' : (acceptStep S acc i).Pairwise (fun a b => Disjoint (S a) (S b)) := by
      unfold acceptStep
      split_ifs with h
      · refine List.pairwise_append.2 ⟨hd, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        simpa using List.all_eq_true.1 h a ha
      · exact hd
    obtain ⟨h1, h2, h3⟩ := foldl_acceptStep S key (P ++ [i]) L _ hL.2 hP' hacc' hd'
    rw [List.append_assoc] at h3
    refine ⟨h1, fun a ha => h2 a (hsub a ha), ?_⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · by_cases h : acc.all fun w => decide (Disjoint (S w) (S j))
      · left
        apply h2
        simp [acceptStep, h]
      · right
        obtain ⟨w, hw, hwj⟩ : ∃ w ∈ acc, ¬Disjoint (S w) (S j) := by simpa using h
        refine ⟨w, h2 w (hsub w hw), hwj, hacc w hw j List.mem_cons_self, ?_⟩
        exact (List.singleton_sublist.2 (hP w hw)).append
          (List.cons_sublist_cons.2 (List.nil_sublist L))
    · exact h3 j hj

/-- A bid belongs to the greedy allocation exactly when it occurs in the accepted list. -/
theorem mem_greedyBy {S : Fin n → Finset α} {key : Fin n → K} {i : Fin n} :
    i ∈ greedyBy S key ↔ i ∈ greedyByList S key := List.mem_toFinset

/-- The greedy allocation is a packing, for every ranking of the bids. -/
theorem isPacking_greedyBy (S : Fin n → Finset α) (key : Fin n → K) :
    IsPacking S (greedyBy S key) := by
  have hd := (foldl_acceptStep S key [] (greedyOrder key) [] (pairwise_greedyOrder key)
    (by simp) (by simp) List.Pairwise.nil).1
  intro a ha b hb hab
  exact hd.forall (mem_greedyBy.1 ha) (mem_greedyBy.1 hb) hab

/-- **Charging.** Every bid `j` is accepted by the greedy algorithm, or some accepted bid `w`
comes before `j` in the scan, has a bundle that meets the bundle of `j`, and has a key at least
that of `j`. -/
theorem greedyBy_charge (S : Fin n → Finset α) (key : Fin n → K) (j : Fin n) :
    j ∈ greedyBy S key ∨ ∃ w ∈ greedyBy S key, ¬Disjoint (S w) (S j) ∧ key j ≤ key w ∧
      [w, j].Sublist (greedyOrder key) := by
  have h3 := (foldl_acceptStep S key [] (greedyOrder key) [] (pairwise_greedyOrder key)
    (by simp) (by simp) List.Pairwise.nil).2.2 j (mem_greedyOrder key j)
  simpa [mem_greedyBy, greedyByList] using h3

/-- Every bid `j` with a nonempty bundle has an accepted bid `w` whose bundle intersects `S j`
and whose key is at least that of `j`. Either `w = j` or `w` precedes `j` in the scan. -/
theorem exists_charge_greedyBy (S : Fin n → Finset α) (key : Fin n → K) {j : Fin n}
    (hj : (S j).Nonempty) :
    ∃ w ∈ greedyBy S key, ¬Disjoint (S w) (S j) ∧ key j ≤ key w ∧
      (w = j ∨ [w, j].Sublist (greedyOrder key)) := by
  rcases greedyBy_charge S key j with h | ⟨w, hw, hwj, hkey, hsub⟩
  · exact ⟨j, h, by simpa using hj.ne_empty, le_rfl, Or.inl rfl⟩
  · exact ⟨w, hw, hwj, hkey, Or.inr hsub⟩

end Algorithm

section SqrtDensity

variable [Field K] [LinearOrder K]

/-- The ranking key of bid `i`: its squared value divided by the size of its bundle. -/
def sqrtDensityKey (S : Fin n → Finset α) (v : Fin n → K) (i : Fin n) : K :=
  v i ^ 2 / (S i).card

variable [DecidableEq α]

/-- The bids accepted by the greedy scan with ranking key `sqrtDensityKey S v`. -/
def greedyPacking (S : Fin n → Finset α) (v : Fin n → K) : Finset (Fin n) :=
  greedyBy S (sqrtDensityKey S v)

/-- The bids accepted by `greedyPacking` have pairwise disjoint bundles. -/
theorem isPacking_greedyPacking (S : Fin n → Finset α) (v : Fin n → K) :
    IsPacking S (greedyPacking S v) :=
  isPacking_greedyBy S _

variable [IsStrictOrderedRing K]

omit [DecidableEq α] in
/-- If both bundles are nonempty, the squared-density key of `j` is at most that of `i` exactly
when the squared value of `j` times the size of `i`'s bundle is at most the squared value of `i`
times the size of `j`'s bundle. -/
theorem sqrtDensityKey_le_iff {S : Fin n → Finset α} {v : Fin n → K} {i j : Fin n}
    (hi : (S i).Nonempty) (hj : (S j).Nonempty) :
    sqrtDensityKey S v j ≤ sqrtDensityKey S v i ↔
      v j ^ 2 * (S i).card ≤ v i ^ 2 * (S j).card :=
  div_le_div_iff₀ (by exact_mod_cast hj.card_pos) (by exact_mod_cast hi.card_pos)

/-- **Charging for the square-root ranking.** If every bundle is nonempty, every bid `j` is
charged to a bid `w` accepted by `greedyPacking` whose bundle meets `S j`, with
`v j ^ 2 * |S w| ≤ v w ^ 2 * |S j|`. -/
theorem exists_charge_greedyPacking (S : Fin n → Finset α) (v : Fin n → K)
    (hS : ∀ i, (S i).Nonempty) (j : Fin n) :
    ∃ w ∈ greedyPacking S v, ¬Disjoint (S w) (S j) ∧
      v j ^ 2 * (S w).card ≤ v w ^ 2 * (S j).card := by
  obtain ⟨w, hw, hwj, hkey, -⟩ := exists_charge_greedyBy S (sqrtDensityKey S v) (hS j)
  exact ⟨w, hw, hwj, (sqrtDensityKey_le_iff (hS w) (hS j)).1 hkey⟩

/-- **The greedy set-packing guarantee, exact form.** If every bundle is nonempty and every
value is nonnegative, the square of the value of any packing `T` is at most the total size of
its bundles times the square of the value of `greedyPacking S v`. -/
theorem sq_sum_le_sum_card_mul_sq_sum_greedyPacking (S : Fin n → Finset α) (v : Fin n → K)
    (hS : ∀ i, (S i).Nonempty) (hv : ∀ i, 0 ≤ v i) {T : Finset (Fin n)}
    (hT : IsPacking S T) :
    (∑ j ∈ T, v j) ^ 2 ≤
      (∑ j ∈ T, ((S j).card : K)) * (∑ w ∈ greedyPacking S v, v w) ^ 2 := by
  choose ch hchW hchI hchK using exists_charge_greedyPacking S v hS
  set N : K := ∑ j ∈ T, ((S j).card : K) with hN_def
  have hN : 0 ≤ N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hper : ∀ w ∈ greedyPacking S v, (∑ j ∈ T with ch j = w, v j) ^ 2 ≤ N * v w ^ 2 := by
    intro w _
    have hne : ∀ j ∈ {j ∈ T | ch j = w}, (S w ∩ S j).Nonempty := fun j hj => by
      have h := hchI j
      rw [(mem_filter.1 hj).2] at h
      exact not_disjoint_iff_nonempty_inter.1 h
    have : Nonempty α := ⟨(hS w).choose⟩
    choose! f hf using hne
    have hcard : #{j ∈ T | ch j = w} ≤ #(S w) := by
      refine card_le_card_of_injOn f (fun j hj => (mem_inter.1 (hf j hj)).1) ?_
      intro j hj k hk hjk
      by_contra hne'
      have hdis : Disjoint (S j) (S k) :=
        hT (mem_coe.2 (mem_filter.1 hj).1) (mem_coe.2 (mem_filter.1 hk).1) hne'
      exact disjoint_left.1 hdis (mem_inter.1 (hf j hj)).2
        (hjk ▸ (mem_inter.1 (hf k (mem_coe.1 hk))).2)
    have hkey : ∀ j ∈ {j ∈ T | ch j = w}, v j ^ 2 * #(S w) ≤ v w ^ 2 * #(S j) := fun j hj => by
      have h := hchK j
      rwa [(mem_filter.1 hj).2] at h
    have hsum : ∑ j ∈ T with ch j = w, ((S j).card : K) ≤ N :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have hSw : (0 : K) < #(S w) := by exact_mod_cast (hS w).card_pos
    refine le_of_mul_le_mul_right ?_ hSw
    calc (∑ j ∈ T with ch j = w, v j) ^ 2 * #(S w)
        ≤ (#{j ∈ T | ch j = w} * ∑ j ∈ T with ch j = w, v j ^ 2) * #(S w) := by
          gcongr
          exact sq_sum_le_card_mul_sum_sq
      _ = #{j ∈ T | ch j = w} * ∑ j ∈ T with ch j = w, v j ^ 2 * #(S w) := by
          rw [mul_assoc, sum_mul]
      _ ≤ #{j ∈ T | ch j = w} * ∑ j ∈ T with ch j = w, v w ^ 2 * #(S j) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hkey) (Nat.cast_nonneg _)
      _ = #{j ∈ T | ch j = w} * (v w ^ 2 * ∑ j ∈ T with ch j = w, ((S j).card : K)) := by
          congr 1
          rw [mul_sum]
      _ ≤ #(S w) * (v w ^ 2 * N) :=
          mul_le_mul (by exact_mod_cast hcard) (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
      _ = N * v w ^ 2 * #(S w) := by ring
  rw [← sum_fiberwise_of_maps_to (fun j _ => hchW j) v, sq, sq, sum_mul_sum, sum_mul_sum,
    mul_sum]
  refine sum_le_sum fun w hw => ?_
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hA : ∀ x, 0 ≤ ∑ j ∈ T with ch j = x, v j := fun _ => sum_nonneg fun j _ => hv j
  have hsq : ((∑ j ∈ T with ch j = w, v j) * ∑ j ∈ T with ch j = u, v j) ^ 2 ≤
      (N * (v w * v u)) ^ 2 :=
    calc ((∑ j ∈ T with ch j = w, v j) * ∑ j ∈ T with ch j = u, v j) ^ 2
        = (∑ j ∈ T with ch j = w, v j) ^ 2 * (∑ j ∈ T with ch j = u, v j) ^ 2 := by ring
      _ ≤ (N * v w ^ 2) * (N * v u ^ 2) :=
          mul_le_mul (hper w hw) (hper u hu) (sq_nonneg _) (mul_nonneg hN (sq_nonneg _))
      _ = (N * (v w * v u)) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (mul_nonneg (hA w) (hA u))
    (mul_nonneg hN (mul_nonneg (hv w) (hv u))) two_ne_zero).1 hsq

omit [DecidableEq α] in
/-- The bundles of a packing of a finite set of goods have total size at most the number of
goods. -/
theorem sum_card_le_card_of_isPacking [Fintype α] {S : Fin n → Finset α} {T : Finset (Fin n)}
    (hT : IsPacking S T) : ∑ j ∈ T, (S j).card ≤ Fintype.card α := by
  classical
  rw [← card_biUnion hT]
  exact card_le_univ _

/-- **The greedy set-packing guarantee over `m` goods, squared form.** With `m` goods, nonempty
bundles and nonnegative values, every packing `T` satisfies
`(∑ j ∈ T, v j) ^ 2 ≤ m * (∑ w ∈ greedyPacking S v, v w) ^ 2`. -/
theorem sq_sum_le_card_mul_sq_sum_greedyPacking [Fintype α] (S : Fin n → Finset α)
    (v : Fin n → K) (hS : ∀ i, (S i).Nonempty) (hv : ∀ i, 0 ≤ v i) {T : Finset (Fin n)}
    (hT : IsPacking S T) :
    (∑ j ∈ T, v j) ^ 2 ≤ Fintype.card α * (∑ w ∈ greedyPacking S v, v w) ^ 2 := by
  refine (sq_sum_le_sum_card_mul_sq_sum_greedyPacking S v hS hv hT).trans ?_
  gcongr
  exact_mod_cast sum_card_le_card_of_isPacking hT

end SqrtDensity

/-- On positive bundle sizes and nonnegative real values, comparison by the executable squared
key is equivalent to comparison by the square-root density of Figure 11.1 (including ties). -/
theorem sqrtDensityKey_le_iff_div_sqrt {S : Fin n → Finset α} {v : Fin n → ℝ} {i j : Fin n}
    (hi : (S i).Nonempty) (hj : (S j).Nonempty) (hvi : 0 ≤ v i) (hvj : 0 ≤ v j) :
    sqrtDensityKey S v j ≤ sqrtDensityKey S v i ↔
      v j / √((S j).card : ℝ) ≤ v i / √((S i).card : ℝ) := by
  have hi0 : 0 < ((S i).card : ℝ) := by exact_mod_cast hi.card_pos
  have hj0 : 0 < ((S j).card : ℝ) := by exact_mod_cast hj.card_pos
  rw [sqrtDensityKey_le_iff hi hj, div_le_div_iff₀ (Real.sqrt_pos.2 hj0) (Real.sqrt_pos.2 hi0)]
  have hs := pow_le_pow_iff_left₀ (mul_nonneg hvj (Real.sqrt_nonneg ((S i).card : ℝ)))
    (mul_nonneg hvi (Real.sqrt_nonneg ((S j).card : ℝ))) (by decide : 2 ≠ 0)
  simpa only [mul_pow, Real.sq_sqrt hi0.le, Real.sq_sqrt hj0.le] using hs

private theorem le_sqrt_mul_of_sq_le {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (h : x ^ 2 ≤ c * y ^ 2) : x ≤ √c * y := by
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq hy, ← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt h

variable [DecidableEq α] [Fintype α]

/-- **The `√m` guarantee of greedy set packing** (Lemma 11.10 of Blumrosen and Nisan). With `m`
goods, nonempty bundles and nonnegative real values, every packing has value at most `√m` times
the value of `greedyPacking S v`. -/
theorem sum_le_sqrt_card_mul_sum_greedyPacking (S : Fin n → Finset α) (v : Fin n → ℝ)
    (hS : ∀ i, (S i).Nonempty) (hv : ∀ i, 0 ≤ v i) {T : Finset (Fin n)}
    (hT : IsPacking S T) :
    ∑ j ∈ T, v j ≤ √(Fintype.card α) * ∑ w ∈ greedyPacking S v, v w :=
  le_sqrt_mul_of_sq_le (sum_nonneg fun j _ => hv j) (sum_nonneg fun j _ => hv j)
    (Nat.cast_nonneg _) (sq_sum_le_card_mul_sq_sum_greedyPacking S v hS hv hT)

/-- If every bundle is nonempty and every rational value is nonnegative, then on a finite set of
`m` goods every packing is worth at most `√m` times the greedy allocation's value, with both sums
of values viewed in `ℝ`. -/
theorem sum_le_sqrt_card_mul_sum_greedyPacking_rat (S : Fin n → Finset α) (v : Fin n → ℚ)
    (hS : ∀ i, (S i).Nonempty) (hv : ∀ i, 0 ≤ v i) {T : Finset (Fin n)}
    (hT : IsPacking S T) :
    ∑ j ∈ T, (v j : ℝ) ≤ √(Fintype.card α) * ∑ w ∈ greedyPacking S v, (v w : ℝ) := by
  have h := sq_sum_le_card_mul_sq_sum_greedyPacking S v hS hv hT
  refine le_sqrt_mul_of_sq_le (sum_nonneg fun j _ => by exact_mod_cast hv j)
    (sum_nonneg fun j _ => by exact_mod_cast hv j) (Nat.cast_nonneg _) ?_
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  exact h'

end Cslib.Algorithms.Lean.Approximation.GreedySetPacking
