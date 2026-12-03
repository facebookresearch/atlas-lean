/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dense module enumeration by reverse search

A module of an interaction network with nodes `V` and weights `W : V → V → ℝ` is a finite set
`U` of nodes. The weighted degree of `u` in `U` is `weightedDegree W U u = ∑_{v ∈ U \ {u}} W u v`,
and the density `density W U` is the average of the weights `W i j` over the pairs of nodes
`i < j` of `U`, with `density W U = 1` when `U` has one node. The parent `parent W U` of a nonempty
module deletes, among its nodes of minimum weighted degree, the least one in the order of `V`.
Georgii, Dietmann, Uno, Pagel and Tsuda enumerate the modules of density at least `θ` by reverse
search (Avis and Fukuda) along this parent map: from each module it reaches, the depth-first
traversal tests every one-node extension for being a child of density at least `θ`, and recurses
into those that are. `denseModuleSearch W θ U` lists the steps of this traversal from `U`: the
modules it outputs and the candidates it rejects.

For symmetric weights with values in `[0, 1]`, `reverse_search_tree_monotone_density` proves that
deleting a node of minimum weighted degree from a module of at least three nodes does not lower the
density; characterizes the children of a module; shows that the parent map makes the modules a
tree rooted at `∅`, along which density does not increase away from the root from size two on; and
shows that the traversal from `∅` outputs every module of density at least `θ > 0` exactly once,
and nothing else, rejecting at most `|V|^2` candidates in a row.

The lemma uses only the symmetry of the weights, the description of the parent map and of the
children no hypothesis on the weights, and the enumeration also the bound `W i j ≤ 1`, which makes
the density of two nodes at most `1`, the density of one node.

## Main definitions

* `weightedDegree W U u`: the weighted degree of the node `u` in the module `U`.
* `density W U`: the density of the module `U`.
* `parent W U`: the parent of the module `U` in the search tree.
* `denseModuleSearch W θ U`: the steps of the traversal from `U`, `some C` for each module `C` it
  outputs and `none` for each candidate it rejects.

## Main statements

* `reverse_search_tree_monotone_density`: the lemma, the parent map and the children, the rooted
  tree, the monotone density, and the correctness of the enumeration with its bound on rejected
  candidates.

## Implementation notes

The pair sum of `density` runs over the pairs `i < j` in the order of `V`, as the source's
`∑_{i, j ∈ U, i < j} w_ij` does; for symmetric weights it does not depend on the order. For
`U = ∅` the density is `0 / 0 = 0`. The time a candidate test takes, computing weighted degrees
and a density, is not modelled: the bound between consecutive outputs counts candidates.

## References

* E. Georgii, S. Dietmann, T. Uno, P. Pagel and K. Tsuda, "Enumeration of condition-dependent
  dense modules in protein interaction networks", *Bioinformatics* 25 (2009), 933–940.
* D. Avis and K. Fukuda, "Reverse search for enumeration", *Discrete Applied Mathematics* 65
  (1996), 21–46.
-/

@[expose] public section

namespace Cslib.Bioinformatics.InteractionNetworks.DenseModuleEnumeration

open Finset

variable {V : Type*} [LinearOrder V]

/-- **Weighted degree in a module of an interaction network.** For weights `W : V → V → ℝ` on the
nodes `V`, a module `U : Finset V` and a node `u`, `weightedDegree W U u = ∑_{v ∈ U \ {u}} W u v`,
the sum of the weights from `u` to the other nodes of `U`.

Source: E. Georgii, S. Dietmann, T. Uno, P. Pagel and K. Tsuda, "Enumeration of
condition-dependent dense modules in protein interaction networks", Bioinformatics 25 (2009),
933–940, Definition 2, for `u ∈ U`. -/
def weightedDegree (W : V → V → ℝ) (U : Finset V) (u : V) : ℝ :=
  ∑ v ∈ U.erase u, W u v

/-- **Density of a module of an interaction network.** For weights `W : V → V → ℝ` on the
linearly ordered nodes `V` and a module `U : Finset V`, `density W U = 1` if `U` has one node, and
otherwise `density W U = (∑_{i, j ∈ U, i < j} W i j) / C(|U|, 2)`: the sum of `W i j` over the
pairs of nodes `i < j` of `U`, one for each 2-element subset of `U`, divided by the number
`C(|U|, 2)` of these subsets. For `U = ∅` this is `0 / 0 = 0`, by the convention `x / 0 = 0`.

Source: E. Georgii, S. Dietmann, T. Uno, P. Pagel and K. Tsuda, Bioinformatics 25 (2009),
933–940, Section 2.1, Eq. (1) and the convention `ρ_W(U) = 1` for `|U| = 1`. -/
noncomputable def density (W : V → V → ℝ) (U : Finset V) : ℝ :=
  if #U = 1 then 1 else (∑ i ∈ U, ∑ j ∈ U with i < j, W i j) / (#U).choose 2

/-- **Parent of a module in the dense-module search tree.** For weights `W : V → V → ℝ` on the
linearly ordered nodes `V` and a nonempty module `U : Finset V`, `parent W U` is `U` with one node
deleted: the least node, in the order of `V`, among the nodes `u ∈ U` of minimum weighted degree
`weightedDegree W U u`. For `U = ∅` it is `∅`.

Source: E. Georgii, S. Dietmann, T. Uno, P. Pagel and K. Tsuda, Bioinformatics 25 (2009),
933–940, Section 2.1, the remark after Definition 3. -/
noncomputable def parent (W : V → V → ℝ) (U : Finset V) : Finset V :=
  if h : (U.filter fun u => ∀ x ∈ U, weightedDegree W U u ≤ weightedDegree W U x).Nonempty then
    U.erase ((U.filter fun u => ∀ x ∈ U, weightedDegree W U u ≤ weightedDegree W U x).min' h)
  else ∅

section Density

variable {W : V → V → ℝ}

/-- For symmetric weights, the weighted degrees in `U` add up to twice the pair sum. -/
private theorem sum_weightedDegree (hW : ∀ i j, W i j = W j i) (U : Finset V) :
    ∑ u ∈ U, weightedDegree W U u = 2 * ∑ i ∈ U, ∑ j ∈ U with i < j, W i j := by
  have hsplit : ∀ i ∈ U, weightedDegree W U i =
      (∑ j ∈ U, if i < j then W i j else 0) + ∑ j ∈ U, if j < i then W i j else 0 := by
    intro i hi
    rw [weightedDegree, ← Finset.sum_add_distrib, ← Finset.add_sum_erase U _ hi]
    simp only [lt_irrefl, ite_false, add_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.1 hj).1 with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]
  have hswap : (∑ i ∈ U, ∑ j ∈ U, if j < i then W i j else 0) =
      ∑ i ∈ U, ∑ j ∈ U, if i < j then W i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hW]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hswap, two_mul]
  simp only [Finset.sum_filter]

/-- For symmetric weights and `#U ≠ 1`, the density is the sum of the weighted degrees divided by
`#U (#U - 1)`. -/
private theorem density_eq_sum_weightedDegree (hW : ∀ i j, W i j = W j i) {U : Finset V}
    (hU : #U ≠ 1) :
    density W U = (∑ u ∈ U, weightedDegree W U u) / (#U * (#U - 1)) := by
  simp only [density, hU, ↓reduceIte]
  rw [sum_weightedDegree hW, Nat.cast_choose_two, div_div_eq_mul_div]
  ring

/-- Deleting `v` from `U` lowers the weighted degree of every other node of `U` by `W u v`. -/
private theorem weightedDegree_erase {U : Finset V} {u v : V} (hv : v ∈ U) (huv : u ≠ v) :
    weightedDegree W (U.erase v) u = weightedDegree W U u - W u v := by
  rw [weightedDegree, weightedDegree, Finset.erase_right_comm,
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨huv.symm, hv⟩)]
  ring

/-- For symmetric weights, deleting `v ∈ U` lowers the sum of the weighted degrees by twice the
weighted degree of `v`. -/
private theorem sum_weightedDegree_erase (hW : ∀ i j, W i j = W j i) {U : Finset V} {v : V}
    (hv : v ∈ U) :
    ∑ u ∈ U.erase v, weightedDegree W (U.erase v) u =
      ∑ u ∈ U, weightedDegree W U u - 2 * weightedDegree W U v := by
  have h : ∀ u ∈ U.erase v, weightedDegree W (U.erase v) u = weightedDegree W U u - W v u :=
    fun u hu => by rw [weightedDegree_erase hv (Finset.mem_erase.1 hu).1, hW]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.add_sum_erase U _ hv]
  simp only [weightedDegree]
  ring

/-- The lemma: deleting a node of minimum weighted degree from a module of at least three nodes
does not lower the density. -/
private theorem density_le_density_erase (hW : ∀ i j, W i j = W j i) {U : Finset V} {v : V}
    (hv : v ∈ U) (hU : 3 ≤ #U) (hmin : ∀ u ∈ U, weightedDegree W U v ≤ weightedDegree W U u) :
    density W U ≤ density W (U.erase v) := by
  have hcard : #(U.erase v) = #U - 1 := Finset.card_erase_of_mem hv
  rw [density_eq_sum_weightedDegree hW (by omega), density_eq_sum_weightedDegree hW (by omega),
    sum_weightedDegree_erase hW hv, hcard]
  set T := ∑ u ∈ U, weightedDegree W U u
  set d := weightedDegree W U v
  have hk : (3 : ℝ) ≤ #U := by exact_mod_cast hU
  have hcast : ((#U - 1 : ℕ) : ℝ) = #U - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  rw [hcast]
  have hdT : (#U : ℝ) * d ≤ T := by
    have := Finset.card_nsmul_le_sum U (weightedDegree W U) d hmin
    simpa [nsmul_eq_mul] using this
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left hdT (by linarith : (0 : ℝ) ≤ #U - 1)]

/-- With symmetric weights at most `1`, every density is at most `1`. -/
private theorem density_le_one (hW : ∀ i j, W i j = W j i) (hW1 : ∀ i j, W i j ≤ 1)
    (U : Finset V) : density W U ≤ 1 := by
  by_cases hU : #U = 1
  · simp [density, hU]
  rw [density_eq_sum_weightedDegree hW hU]
  apply div_le_one_of_le₀
  · have h : ∀ u ∈ U, weightedDegree W U u ≤ (#U : ℝ) - 1 := by
      intro u hu
      have := Finset.sum_le_card_nsmul (U.erase u) (W u) 1 fun v _ => hW1 u v
      rw [Finset.card_erase_of_mem hu, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Finset.card_pos.2 ⟨u, hu⟩)] at this
      simpa [weightedDegree] using this
    have := Finset.sum_le_card_nsmul U (weightedDegree W U) ((#U : ℝ) - 1) h
    simpa [nsmul_eq_mul] using this
  · rcases Nat.eq_zero_or_pos #U with h0 | hpos
    · simp [h0]
    · have : (1 : ℝ) ≤ #U := by exact_mod_cast hpos
      nlinarith

end Density

section Parent

variable {W : V → V → ℝ}

/-- The nodes of `U` of minimum weighted degree in `U`. -/
private noncomputable def minDegreeNodes (W : V → V → ℝ) (U : Finset V) : Finset V :=
  U.filter fun u => ∀ x ∈ U, weightedDegree W U u ≤ weightedDegree W U x

private theorem minDegreeNodes_nonempty {U : Finset V} (hU : U.Nonempty) :
    (minDegreeNodes W U).Nonempty := by
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image U (weightedDegree W U) hU
  exact ⟨u, Finset.mem_filter.2 ⟨hu, hmin⟩⟩

/-- The parent of a nonempty module deletes its least node of minimum weighted degree. -/
private theorem exists_parent_eq_erase {U : Finset V} (hU : U.Nonempty) :
    ∃ u ∈ U, parent W U = U.erase u ∧ (∀ x ∈ U, weightedDegree W U u ≤ weightedDegree W U x) ∧
      ∀ x ∈ U, weightedDegree W U x = weightedDegree W U u → u ≤ x := by
  have hne := minDegreeNodes_nonempty (W := W) hU
  have hmem := Finset.mem_filter.1 (Finset.min'_mem _ hne)
  refine ⟨_, hmem.1, dite_eq_left hne, hmem.2, fun x hx hxu => Finset.min'_le _ x ?_⟩
  exact Finset.mem_filter.2 ⟨hx, fun y hy => hxu.le.trans (hmem.2 y hy)⟩

private theorem parent_empty : parent W (∅ : Finset V) = ∅ := by
  simp [parent]

private theorem card_parent (U : Finset V) : #(parent W U) = #U - 1 := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp [parent_empty]
  · obtain ⟨u, hu, h, -⟩ := exists_parent_eq_erase (W := W) hU
    rw [h, Finset.card_erase_of_mem hu]

private theorem card_iterate_parent (U : Finset V) (k : ℕ) :
    #((parent W)^[k] U) = #U - k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', card_parent, ih, Nat.sub_sub]

private theorem iterate_parent_card (U : Finset V) : (parent W)^[#U] U = ∅ := by
  rw [← Finset.card_eq_zero, card_iterate_parent, Nat.sub_self]

/-- The children of `U`: for `v ∉ U`, `insert v U` has parent `U` iff `v` has smaller weighted
degree in `insert v U` than every `u ∈ U`, or equal weighted degree and `v < u`. -/
private theorem parent_insert_eq_iff {U : Finset V} {v : V} (hv : v ∉ U) :
    parent W (insert v U) = U ↔ ∀ u ∈ U,
      weightedDegree W (insert v U) v < weightedDegree W (insert v U) u ∨
        weightedDegree W (insert v U) v = weightedDegree W (insert v U) u ∧ v < u := by
  obtain ⟨u₀, hu₀, hpar, hmin, hleast⟩ :=
    exists_parent_eq_erase (W := W) (Finset.insert_nonempty v U)
  rw [hpar]
  constructor
  · intro h
    have hvu₀ : v = u₀ := by
      by_contra hne
      exact hv (h ▸ Finset.mem_erase.2 ⟨hne, Finset.mem_insert_self v U⟩)
    rw [← hvu₀] at hmin hleast
    intro u hu
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    rcases (hmin u (Finset.mem_insert_of_mem hu)).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, lt_of_le_of_ne (hleast u (Finset.mem_insert_of_mem hu) heq.symm) huv.symm⟩
  · intro h
    have hu₀v : u₀ = v := by
      by_contra hne
      have hu₀U : u₀ ∈ U := (Finset.mem_insert.1 hu₀).resolve_left hne
      rcases h u₀ hu₀U with hlt | ⟨heq, hlt⟩
      · exact (hmin v (Finset.mem_insert_self v U)).not_gt hlt
      · exact (hleast v (Finset.mem_insert_self v U) heq).not_gt hlt
    rw [hu₀v, Finset.erase_insert hv]

/-- With symmetric weights at most `1`, density does not decrease from a module of at least two
nodes to its parent. -/
private theorem density_le_density_parent (hW : ∀ i j, W i j = W j i) (hW1 : ∀ i j, W i j ≤ 1)
    {U : Finset V} (hU : 2 ≤ #U) : density W U ≤ density W (parent W U) := by
  obtain ⟨u, hu, hpar, hmin, -⟩ :=
    exists_parent_eq_erase (W := W) (Finset.card_pos.1 (by omega : 0 < #U))
  rw [hpar]
  rcases hU.lt_or_eq with h3 | h2
  · exact density_le_density_erase hW hu h3 hmin
  · have hone : #(U.erase u) = 1 := by rw [Finset.card_erase_of_mem hu, ← h2]
    rw [show density W (U.erase u) = 1 by simp [density, hone]]
    exact density_le_one hW hW1 U

/-- A module that meets a positive threshold and has parent `U` is `insert u U` for some `u ∉ U`. -/
private theorem exists_insert_eq_of_parent_eq {θ : ℝ} (hθ : 0 < θ) {U C : Finset V}
    (hC : parent W C = U) (hCθ : θ ≤ density W C) : ∃ u ∉ U, insert u U = C := by
  have hCne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [density] at hCθ
    linarith
  obtain ⟨u, hu, hpar, -⟩ := exists_parent_eq_erase (W := W) hCne
  rw [hpar] at hC
  subst hC
  exact ⟨u, Finset.notMem_erase u C, Finset.insert_erase hu⟩

end Parent

section Steps

/-- Every stretch of `none` entries at the start of a concatenation of blocks, each `[none]` or
starting with a `some` entry, has at most as many entries as there are blocks. -/
private theorem length_le_of_prefix_flatten {α : Type*} :
    ∀ blocks : List (List (Option α)), (∀ B ∈ blocks, B = [none] ∨ ∃ c R, B = some c :: R) →
      ∀ l, l <+: blocks.flatten → (∀ x ∈ l, x = none) → l.length ≤ blocks.length
  | [], _, l, hl, _ => by simp_all
  | B :: Bs, hB, l, hl, hnone => by
    rw [List.flatten_cons] at hl
    rcases hB B List.mem_cons_self with rfl | ⟨c, R, rfl⟩
    · rcases List.prefix_cons_iff.1 hl with rfl | ⟨t, rfl, ht⟩
      · simp
      · have := length_le_of_prefix_flatten Bs (fun B' hB' => hB B' (List.mem_cons_of_mem _ hB'))
          t ht fun x hx => hnone x (List.mem_cons_of_mem _ hx)
        simpa using this
    · rcases List.prefix_cons_iff.1 hl with rfl | ⟨t, rfl, -⟩
      · simp
      · exact absurd (hnone _ List.mem_cons_self) (by simp)

/-- Every stretch of `none` entries in a concatenation of blocks, each `[none]` or `some c :: R`
with at most `b` entries in every stretch of `none` entries of `R`, has at most `b` plus the
number of blocks entries. -/
private theorem length_le_of_infix_flatten {α : Type*} {b : ℕ} :
    ∀ blocks : List (List (Option α)), (∀ B ∈ blocks, B = [none] ∨ ∃ c R, B = some c :: R ∧
      ∀ l, l <:+: R → (∀ x ∈ l, x = none) → l.length ≤ b) →
      ∀ l, l <:+: blocks.flatten → (∀ x ∈ l, x = none) → l.length ≤ b + blocks.length
  | [], _, l, hl, _ => by simp_all
  | B :: Bs, hB, l, hl, hnone => by
    have hBs : ∀ B' ∈ Bs, B' = [none] ∨ ∃ c R, B' = some c :: R ∧
        ∀ l, l <:+: R → (∀ x ∈ l, x = none) → l.length ≤ b :=
      fun B' hB' => hB B' (List.mem_cons_of_mem _ hB')
    have hshape : ∀ B' ∈ Bs, B' = [none] ∨ ∃ c R, B' = some c :: R := by
      intro B' hB'
      rcases hBs B' hB' with h | ⟨c, R, h, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨c, R, h⟩
    have ih := length_le_of_infix_flatten Bs hBs
    rw [List.flatten_cons] at hl
    simp only [List.length_cons]
    rcases hB B List.mem_cons_self with rfl | ⟨c, R, rfl, hR⟩
    · rcases List.infix_cons_iff.1 hl with hl | hl
      · rcases List.prefix_cons_iff.1 hl with rfl | ⟨t, rfl, ht⟩
        · simp
        · have := length_le_of_prefix_flatten Bs hshape t ht
            fun x hx => hnone x (List.mem_cons_of_mem _ hx)
          simp only [List.length_cons]
          omega
      · have := ih l hl hnone
        omega
    · rcases List.infix_cons_iff.1 hl with hl | hl
      · rcases List.prefix_cons_iff.1 hl with rfl | ⟨t, rfl, -⟩
        · simp
        · exact absurd (hnone _ List.mem_cons_self) (by simp)
      · rcases List.infix_append_iff.1 hl with hl | hl | ⟨l₁, l₂, rfl, hl₁, hl₂⟩
        · have := hR l hl hnone
          omega
        · have := ih l hl hnone
          omega
        · have h₁ := hR l₁ hl₁.isInfix fun x hx => hnone x (List.mem_append_left _ hx)
          have h₂ := length_le_of_prefix_flatten Bs hshape l₂ hl₂
            fun x hx => hnone x (List.mem_append_right _ hx)
          rw [List.length_append]
          omega

end Steps

section Traversal

variable [Fintype V]

private theorem card_sdiff_insert_lt {U : Finset V} {v : V} (hv : v ∉ U) :
    #(univ \ insert v U) < #(univ \ U) := by
  rw [Finset.sdiff_insert]
  exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩)

/-- **Steps of the reverse search for dense modules.** For weights `W : V → V → ℝ` on the finite
linearly ordered nodes `V`, a threshold `θ` and a module `U : Finset V`, `denseModuleSearch W θ U`
lists the steps of the depth-first traversal from `U`. For each node `v ∉ U`, in increasing order,
it tests the candidate `insert v U`. If `insert v U` is a child of `U`, that is
`parent W (insert v U) = U`, and `θ ≤ density W (insert v U)`, the step is `some (insert v U)`:
the traversal outputs `insert v U`, and the steps of `denseModuleSearch W θ (insert v U)` follow.
Otherwise the step is `none`: the candidate is rejected.

Source: E. Georgii, S. Dietmann, T. Uno, P. Pagel and K. Tsuda, Bioinformatics 25 (2009),
933–940, Algorithm 1, the traversal, whose output is restricted there to the locally maximal
modules. -/
noncomputable def denseModuleSearch (W : V → V → ℝ) (θ : ℝ) (U : Finset V) :
    List (Option (Finset V)) :=
  ((univ \ U).sort (· ≤ ·)).attach.flatMap fun v =>
    if parent W (insert v.1 U) = U ∧ θ ≤ density W (insert v.1 U) then
      some (insert v.1 U) :: denseModuleSearch W θ (insert v.1 U)
    else [none]
termination_by #(univ \ U)
decreasing_by exact card_sdiff_insert_lt (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 v.2)).2

variable {W : V → V → ℝ} {θ : ℝ}

/-- The modules the traversal outputs from `U`: one branch for each candidate. -/
private theorem reduceOption_denseModuleSearch (U : Finset V) :
    (denseModuleSearch W θ U).reduceOption = ((univ \ U).sort (· ≤ ·)).attach.flatMap fun v =>
      if parent W (insert v.1 U) = U ∧ θ ≤ density W (insert v.1 U) then
        insert v.1 U :: (denseModuleSearch W θ (insert v.1 U)).reduceOption
      else [] := by
  conv_lhs => rw [denseModuleSearch]
  rw [List.reduceOption, List.filterMap_flatMap]
  congr 1
  funext v
  split_ifs <;> simp

private theorem mem_reduceOption_denseModuleSearch {U D : Finset V} :
    D ∈ (denseModuleSearch W θ U).reduceOption ↔ ∃ v ∉ U, parent W (insert v U) = U ∧
      θ ≤ density W (insert v U) ∧
        (D = insert v U ∨ D ∈ (denseModuleSearch W θ (insert v U)).reduceOption) := by
  rw [reduceOption_denseModuleSearch, List.mem_flatMap]
  constructor
  · rintro ⟨⟨v, hv⟩, -, hD⟩
    have hvU := (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 hv)).2
    split_ifs at hD with hc
    · exact ⟨v, hvU, hc.1, hc.2, List.mem_cons.1 hD⟩
    · simp at hD
  · rintro ⟨v, hvU, hpar, hθ, hD⟩
    refine ⟨⟨v, (Finset.mem_sort _).2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvU⟩)⟩,
      List.mem_attach _ _, ?_⟩
    simp only [hpar, hθ, and_self, ite_true]
    exact List.mem_cons.2 hD

/-- Every module the traversal outputs from `U` reaches `U` through the parent map, along modules
that all meet the threshold. -/
private theorem exists_iterate_of_mem {U D : Finset V}
    (hD : D ∈ (denseModuleSearch W θ U).reduceOption) :
    ∃ k, (parent W)^[k + 1] D = U ∧ ∀ i ≤ k, θ ≤ density W ((parent W)^[i] D) := by
  obtain ⟨v, hvU, hpar, hθ, hD | hD⟩ := mem_reduceOption_denseModuleSearch.1 hD
  · subst hD
    exact ⟨0, hpar, fun i hi => by rw [Nat.le_zero.1 hi]; exact hθ⟩
  · obtain ⟨k, hk, hdense⟩ := exists_iterate_of_mem hD
    refine ⟨k + 1, ?_, fun i hi => ?_⟩
    · rw [Function.iterate_succ_apply', hk, hpar]
    · rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · exact hdense i (Nat.lt_succ_iff.1 hi)
      · rw [hk]
        exact hθ
termination_by #(univ \ U)
decreasing_by exact card_sdiff_insert_lt hvU

/-- Conversely, for a positive threshold, a module that reaches `U` through the parent map along
modules that all meet the threshold is output by the traversal from `U`. -/
private theorem mem_of_iterate (hθ : 0 < θ) {D : Finset V} :
    ∀ (k : ℕ) {U : Finset V}, (parent W)^[k + 1] D = U →
      (∀ i ≤ k, θ ≤ density W ((parent W)^[i] D)) → D ∈ (denseModuleSearch W θ U).reduceOption
  | 0, U, hk, hdense => by
    have hk0 : parent W D = U := hk
    have hD : θ ≤ density W D := hdense 0 le_rfl
    obtain ⟨u, huU, hins⟩ := exists_insert_eq_of_parent_eq hθ hk0 hD
    refine mem_reduceOption_denseModuleSearch.2 ⟨u, huU, ?_, ?_, Or.inl hins.symm⟩
    · rw [hins]
      exact hk0
    · rw [hins]
      exact hD
  | k + 1, U, hk, hdense => by
    have hk' : parent W ((parent W)^[k + 1] D) = U := by
      rw [← Function.iterate_succ_apply' (parent W)]
      exact hk
    have hC : θ ≤ density W ((parent W)^[k + 1] D) := hdense (k + 1) le_rfl
    obtain ⟨u, huU, hins⟩ := exists_insert_eq_of_parent_eq hθ hk' hC
    refine mem_reduceOption_denseModuleSearch.2 ⟨u, huU, ?_, ?_, Or.inr ?_⟩
    · rw [hins]
      exact hk'
    · rw [hins]
      exact hC
    · rw [hins]
      exact mem_of_iterate hθ k rfl fun i hi => hdense i (by omega)

/-- Every module the branch of `v` outputs reaches `insert v U` through the parent map. -/
private theorem exists_iterate_eq_insert {U D : Finset V} {v : V}
    (hD : D ∈ (if parent W (insert v U) = U ∧ θ ≤ density W (insert v U) then
      insert v U :: (denseModuleSearch W θ (insert v U)).reduceOption else [])) :
    ∃ k, (parent W)^[k] D = insert v U := by
  split_ifs at hD
  · rcases List.mem_cons.1 hD with rfl | hD
    · exact ⟨0, rfl⟩
    · obtain ⟨k, hk, -⟩ := exists_iterate_of_mem hD
      exact ⟨k + 1, hk⟩
  · simp at hD

/-- The traversal outputs no module twice. -/
private theorem nodup_reduceOption (U : Finset V) :
    (denseModuleSearch W θ U).reduceOption.Nodup := by
  rw [reduceOption_denseModuleSearch, List.nodup_flatMap]
  refine ⟨fun v _ => ?_, ?_⟩
  · split_ifs
    · refine List.nodup_cons.2 ⟨fun hmem => ?_, nodup_reduceOption _⟩
      obtain ⟨k, hk, -⟩ := exists_iterate_of_mem hmem
      have hcard := congrArg Finset.card hk
      rw [card_iterate_parent] at hcard
      have : 0 < #(insert v.1 U) := Finset.card_pos.2 (Finset.insert_nonempty _ _)
      omega
    · exact List.nodup_nil
  · refine (List.nodup_attach.2 (Finset.sort_nodup _ _)).pairwise_of_forall_ne
      fun v _ w _ hvw D hDv hDw => ?_
    have hv := (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 v.2)).2
    have hw := (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 w.2)).2
    obtain ⟨k, hk⟩ := exists_iterate_eq_insert hDv
    obtain ⟨l, hl⟩ := exists_iterate_eq_insert hDw
    have hck := congrArg Finset.card hk
    have hcl := congrArg Finset.card hl
    rw [card_iterate_parent, Finset.card_insert_of_notMem hv] at hck
    rw [card_iterate_parent, Finset.card_insert_of_notMem hw] at hcl
    have hkl : k = l := by omega
    rw [hkl, hl] at hk
    have hvw' : v.1 = w.1 := by
      have := Finset.mem_insert_self v.1 U
      rw [← hk] at this
      exact (Finset.mem_insert.1 this).resolve_right hv
    exact hvw (Subtype.ext hvw')
termination_by #(univ \ U)
decreasing_by exact card_sdiff_insert_lt (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 v.2)).2

/-- Between two outputs, the traversal from `U` rejects at most `#(univ \ U) ^ 2` candidates. -/
private theorem length_le_of_infix (U : Finset V) :
    ∀ l, l <:+: denseModuleSearch W θ U → (∀ x ∈ l, x = none) → l.length ≤ #(univ \ U) ^ 2 := by
  intro l hl hnone
  rw [denseModuleSearch, List.flatMap_def] at hl
  have hbound := length_le_of_infix_flatten (b := (#(univ \ U) - 1) ^ 2) _ ?_ l hl hnone
  · rw [List.length_map, List.length_attach, Finset.length_sort] at hbound
    rcases Nat.eq_zero_or_pos #(univ \ U) with h0 | hpos
    · rw [h0] at hbound ⊢
      simpa using hbound
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hpos
      rw [hm] at hbound ⊢
      simp only [Nat.zero_add, Nat.add_sub_cancel] at hbound
      nlinarith
  · intro B hB
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hB
    have hv := (Finset.mem_sdiff.1 ((Finset.mem_sort _).1 v.2)).2
    split_ifs
    · refine Or.inr ⟨_, _, rfl, fun l' hl' hnone' => ?_⟩
      have := length_le_of_infix (insert v.1 U) l' hl' hnone'
      rwa [Finset.sdiff_insert, Finset.card_erase_of_mem
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩)] at this
    · exact Or.inl rfl
termination_by #(univ \ U)
decreasing_by exact card_sdiff_insert_lt hv

end Traversal

section Main

variable [Fintype V]

/-- **Reverse-search tree with monotone module density.** Let the finite set of nodes `V` carry a
strict total order, the order of `V`, and let `W : V → V → ℝ` be symmetric weights with
`0 ≤ W i j ≤ 1`. Then:

* (lemma) if `v ∈ U` has minimum weighted degree in `U` and `|U| ≥ 3`, then
  `density W U ≤ density W (U \ {v})`;
* (parent) every nonempty module `U` has `parent W U = U \ {u}`, where `u ∈ U` has minimum
  weighted degree in `U` and is the least, in the order of `V`, of the nodes of `U` with that
  weighted degree;
* (children) for `v ∉ U`, `parent W (U ∪ {v}) = U` iff every `u ∈ U` has
  `weightedDegree W (U ∪ {v}) v < weightedDegree W (U ∪ {v}) u`, or these two weighted degrees
  equal and `v < u`;
* (rooted tree) applying `parent W` to a module `U` `|U|` times gives `∅`;
* (monotone density) `density W U ≤ density W (parent W U)` whenever `|parent W U| ≥ 2`;
* (enumeration) for every `θ > 0`, the modules `C` with a step `some C` in
  `denseModuleSearch W θ ∅`, the outputs of the traversal from `∅` in order, form a list with no
  repeated entry whose entries are exactly the modules `U` with `θ ≤ density W U`; and every run
  of consecutive `none` steps, rejected candidates, in `denseModuleSearch W θ ∅` has at most
  `|V|^2` steps.

Source: E. Georgii, S. Dietmann, T. Uno, P. Pagel and K. Tsuda, "Enumeration of
condition-dependent dense modules in protein interaction networks", Bioinformatics 25 (2009),
933–940, Section 2.1: Lemma 1 (stated there without `|U| ≥ 3`), Definition 3 and the remarks after
it, and Algorithm 1 with the completeness and polynomial delay claimed for it; reverse search is
due to D. Avis and K. Fukuda, "Reverse search for enumeration", Discrete Applied Mathematics 65
(1996), 21–46. -/
theorem reverse_search_tree_monotone_density (W : V → V → ℝ) (hW : ∀ i j, W i j = W j i)
    (hW01 : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) :
    (∀ (U : Finset V) (v : V), v ∈ U → 3 ≤ #U →
        (∀ u ∈ U, weightedDegree W U v ≤ weightedDegree W U u) →
        density W U ≤ density W (U.erase v)) ∧
    (∀ U : Finset V, U.Nonempty → ∃ u ∈ U, parent W U = U.erase u ∧
        (∀ x ∈ U, weightedDegree W U u ≤ weightedDegree W U x) ∧
        ∀ x ∈ U, weightedDegree W U x = weightedDegree W U u → u ≤ x) ∧
    (∀ (U : Finset V) (v : V), v ∉ U → (parent W (insert v U) = U ↔ ∀ u ∈ U,
        weightedDegree W (insert v U) v < weightedDegree W (insert v U) u ∨
          weightedDegree W (insert v U) v = weightedDegree W (insert v U) u ∧ v < u)) ∧
    (∀ U : Finset V, (parent W)^[#U] U = ∅) ∧
    (∀ U : Finset V, 2 ≤ #(parent W U) → density W U ≤ density W (parent W U)) ∧
    ∀ θ : ℝ, 0 < θ → (denseModuleSearch W θ ∅).reduceOption.Nodup ∧
      (∀ U : Finset V, U ∈ (denseModuleSearch W θ ∅).reduceOption ↔ θ ≤ density W U) ∧
      ∀ l, l <:+: denseModuleSearch W θ ∅ → (∀ x ∈ l, x = none) →
        l.length ≤ Fintype.card V ^ 2 := by
  have hW1 : ∀ i j, W i j ≤ 1 := fun i j => (hW01 i j).2
  refine ⟨fun U v hv hU hmin => density_le_density_erase hW hv hU hmin,
    fun U hU => exists_parent_eq_erase hU, fun U v hv => parent_insert_eq_iff hv,
    iterate_parent_card, fun U hU => ?_, fun θ hθ => ⟨nodup_reduceOption ∅, fun U => ?_, ?_⟩⟩
  · rw [card_parent] at hU
    exact density_le_density_parent hW hW1 (by omega)
  · constructor
    · intro hU
      obtain ⟨k, -, hdense⟩ := exists_iterate_of_mem hU
      exact hdense 0 (Nat.zero_le k)
    · intro hU
      have hUne : U.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        simp [density] at hU
        linarith
      have hcard : 0 < #U := Finset.card_pos.2 hUne
      refine mem_of_iterate hθ (#U - 1) ?_ fun i hi => ?_
      · rw [Nat.sub_add_cancel hcard]
        exact iterate_parent_card U
      · induction i with
        | zero => exact hU
        | succ i ih =>
          rw [Function.iterate_succ_apply']
          refine (ih (by omega)).trans (density_le_density_parent hW hW1 ?_)
          rw [card_iterate_parent]
          omega
  · intro l hl hnone
    have := length_le_of_infix (W := W) (θ := θ) ∅ l hl hnone
    rwa [Finset.sdiff_empty, Finset.card_univ] at this

end Main

end Cslib.Bioinformatics.InteractionNetworks.DenseModuleEnumeration
