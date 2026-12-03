/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.Combinatorics.SimpleGraph.IncidentMinimum

/-!
# The Hanan grid and exhaustive rectilinear tree lengths

Terminals are a finite set of points, not a multiset of labels. The grid consists of the
intersections of coordinate hyperplanes through terminals, not their union. Edges of a simple
graph are undirected and carry their full ℓ¹ distance. A terminal need not be a leaf.

Sources: M. Hanan (1966), <https://doi.org/10.1137/0114025>; T. L. Snyder (1992),
<https://doi.org/10.1137/0221013>; S. A. Chowdhury et al. (2013), §§2.2–2.4,
<https://doi.org/10.1093/bioinformatics/btt205>.
-/

@[expose] public noncomputable section

namespace RectilinearSteiner

open Finset SimpleGraph

variable {d : ℕ}

open Classical in
/-- All points obtained by independently choosing each coordinate from that axis's terminal
coordinates. Different axes may use different terminals. -/
def hananGrid (S : Finset (Fin d → ℝ)) : Finset (Fin d → ℝ) :=
  Fintype.piFinset fun i => S.image fun p => p i

@[simp] theorem mem_hananGrid {S : Finset (Fin d → ℝ)} {q : Fin d → ℝ} :
    q ∈ hananGrid S ↔ ∀ i, ∃ p ∈ S, p i = q i := by
  classical
  simp [hananGrid]

theorem subset_hananGrid (S : Finset (Fin d → ℝ)) : S ⊆ hananGrid S :=
  fun p hp => mem_hananGrid.mpr fun _ => ⟨p, hp, rfl⟩

open Classical in
/-- If each axis uses at most `m` distinct coordinate values, the grid has at most `m ^ d`
points, including the terminals. -/
theorem card_hananGrid_le (S : Finset (Fin d → ℝ)) (m : ℕ)
    (h : ∀ i : Fin d, (S.image fun p => p i).card ≤ m) : (hananGrid S).card ≤ m ^ d := by
  rw [hananGrid, Fintype.card_piFinset]
  simpa using (Finset.prod_le_prod (s := univ) (fun i _ => h i))

/-- The ℓ¹ edge weights on the complete graph of a finite point set. -/
def rectilinearWeight (V : Finset (Fin d → ℝ)) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun p q => dist (WithLp.toLp 1 p.val) (WithLp.toLp 1 q.val),
    fun _ _ => dist_comm _ _⟩

@[simp] theorem rectilinearWeight_mk {V : Finset (Fin d → ℝ)} (p q : V) :
    rectilinearWeight V s(p, q) = ∑ i, |p.val i - q.val i| := by
  change dist (WithLp.toLp 1 p.val) (WithLp.toLp 1 q.val) = _
  rw [PiLp.dist_eq_of_L1]
  simp [Real.dist_eq]

open Classical in
/-- The finite set of costs of all undirected spanning trees on exactly `V`. -/
def spanningCosts (V : Finset (Fin d → ℝ)) : Finset ℝ :=
  (univ.filter (fun G : SimpleGraph V => G.IsTree)).image (·.edgeWeightSum (rectilinearWeight V))

@[simp] theorem mem_spanningCosts {V : Finset (Fin d → ℝ)} {c : ℝ} :
    c ∈ spanningCosts V ↔
      ∃ G : SimpleGraph V, G.IsTree ∧ G.edgeWeightSum (rectilinearWeight V) = c := by
  classical
  simp [spanningCosts]

theorem spanningCosts_nonempty {V : Finset (Fin d → ℝ)} (hV : V.Nonempty) :
    (spanningCosts V).Nonempty := by
  let : Nonempty V := hV.to_subtype
  obtain ⟨G, -, hG⟩ := Connected.exists_isTree_le (G := completeGraph V) connected_top
  exact ⟨_, mem_spanningCosts.mpr ⟨G, hG, rfl⟩⟩

/-- Minimum spanning-tree length on a nonempty finite vertex set, with complete rectilinear
edge weights. The minimum is attained since it is taken over a nonempty finite set. -/
def mstLength (V : Finset (Fin d → ℝ)) (hV : V.Nonempty) : ℝ :=
  (spanningCosts V).min' (spanningCosts_nonempty hV)

/-- Costs of all finite rectilinear trees spanning `S`. Extra vertices range over the whole
real coordinate space, with no grid restriction or degree condition on terminals. -/
def steinerCosts (S : Finset (Fin d → ℝ)) : Set ℝ :=
  {c | ∃ V : Finset (Fin d → ℝ), S ⊆ V ∧ c ∈ spanningCosts V}

open Classical in
/-- Exhaustive candidate subsets, including the empty subset (the terminal-only MST). -/
def candidates (S : Finset (Fin d → ℝ)) : Finset (Finset (Fin d → ℝ)) :=
  (hananGrid S \ S).powerset

open Classical in
theorem card_candidates (S : Finset (Fin d → ℝ)) :
    (candidates S).card = 2 ^ (hananGrid S \ S).card := card_powerset _

open Classical in
/-- The distance-table entries needed by the tested subsets `F`: one request for every
unordered pair of distinct augmented vertices, tagged with its subset. This counts repeated
pairs in different tables separately, but never charges a loop or the reverse of a pair. -/
def distanceRequests (S : Finset (Fin d → ℝ)) (F : Finset (Finset (Fin d → ℝ))) :
    Finset (Σ T : Finset (Fin d → ℝ), Sym2 ↥(S ∪ T)) :=
  F.sigma fun T => (⊤ : SimpleGraph ↥(S ∪ T)).edgeFinset

open Classical in
theorem card_distanceRequests (S : Finset (Fin d → ℝ)) (F : Finset (Finset (Fin d → ℝ))) :
    (distanceRequests S F).card = ∑ T ∈ F, (S ∪ T).card.choose 2 := by
  simp only [distanceRequests, card_sigma, card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

open Classical in
/-- **Distance work bound for subset enumeration.** Building the complete distance table once
for each tested candidate `T` costs at most `2 ^ k * n.choose 2` pair evaluations, where `k`
is the number of optional grid points and each `S ∪ T` has at most `n` vertices. This counts
distance evaluations, not the time to find an MST from a table. -/
theorem card_distanceRequests_le {S : Finset (Fin d → ℝ)} {F : Finset (Finset (Fin d → ℝ))}
    (hF : F ⊆ candidates S) (n : ℕ) (hn : ∀ T ∈ F, (S ∪ T).card ≤ n) :
    (distanceRequests S F).card ≤ 2 ^ (hananGrid S \ S).card * n.choose 2 := by
  rw [card_distanceRequests, ← card_candidates]
  calc
    _ ≤ ∑ _ ∈ F, n.choose 2 := sum_le_sum fun T hT => Nat.choose_le_choose 2 (hn T hT)
    _ = F.card * n.choose 2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hF)

open Classical in
/-- The materialized ℓ¹ distance table, indexed by the candidate and its unordered edge.
Keeping the key means two equal distances at different positions remain distinct entries. -/
def distanceTable (S : Finset (Fin d → ℝ)) (F : Finset (Finset (Fin d → ℝ))) :
    Finset ((Σ T : Finset (Fin d → ℝ), Sym2 ↥(S ∪ T)) × ℝ) :=
  (distanceRequests S F).map
    ⟨fun q => (q, rectilinearWeight (S ∪ q.1) q.2), fun _ _ h => congrArg Prod.fst h⟩

@[simp] theorem card_distanceTable (S : Finset (Fin d → ℝ)) (F : Finset (Finset (Fin d → ℝ))) :
    (distanceTable S F).card = (distanceRequests S F).card := card_map _

open Classical in
/-- Charging one unit per coordinate contribution in the sum of absolute differences at each
requested pair costs at most `2 ^ k * n.choose 2 * d` such contributions. Table allocation,
subset generation, MST operations and the bit cost of scalar arithmetic are not charged. -/
theorem coordinateContributions_le {S : Finset (Fin d → ℝ)} {F : Finset (Finset (Fin d → ℝ))}
    (hF : F ⊆ candidates S) (n : ℕ) (hn : ∀ T ∈ F, (S ∪ T).card ≤ n) :
    ((distanceRequests S F) ×ˢ (univ : Finset (Fin d))).card ≤
      2 ^ (hananGrid S \ S).card * n.choose 2 * d := by
  simpa only [card_product, card_univ, Fintype.card_fin] using
    Nat.mul_le_mul_right d (card_distanceRequests_le hF n hn)

open Classical in
/-- Exact number of complete-table entries before pruning, grouped by the number of chosen
Steiner vertices. There are `k.choose j` subsets adding exactly `j` vertices. -/
theorem all_distanceRequests_by_size (S : Finset (Fin d → ℝ)) :
    (distanceRequests S (candidates S)).card =
      ∑ j ∈ range ((hananGrid S \ S).card + 1),
        (hananGrid S \ S).card.choose j * (S.card + j).choose 2 := by
  let Q := hananGrid S \ S
  rw [card_distanceRequests]
  change (∑ T ∈ Q.powerset, (S ∪ T).card.choose 2) = _
  calc
    _ = ∑ T ∈ Q.powerset, (S.card + T.card).choose 2 := by
      apply sum_congr rfl
      intro T hT
      have hd : Disjoint S T := disjoint_left.mpr fun _ hs ht =>
        (mem_sdiff.mp (mem_powerset.mp hT ht)).2 hs
      rw [card_union_of_disjoint hd]
    _ = _ := by
      rw [sum_powerset]
      apply sum_congr rfl
      intro j _
      exact sum_powersetCard j Q (fun i => (S.card + i).choose 2)

open Classical in
/-- The least MST length over all subsets of the nonterminal grid points. For a fixed subset
`T` the MST uses exactly the vertex set `S ∪ T`. -/
def exhaustiveLength (S : Finset (Fin d → ℝ)) (hS : S.Nonempty) : ℝ :=
  (candidates S).inf' (⟨∅, mem_powerset.mpr (empty_subset _)⟩)
    fun T => mstLength (S ∪ T) (hS.mono subset_union_left)

open Classical in
theorem exhaustiveLength_le {S T : Finset (Fin d → ℝ)} (hS : S.Nonempty)
    (hT : T ∈ candidates S) : exhaustiveLength S hS ≤ mstLength (S ∪ T)
      (hS.mono subset_union_left) := inf'_le _ hT

open Classical in
/-- The finite search attains its value on an actual candidate subset and an actual spanning
tree, even before comparing its cost with trees that use off-grid vertices. -/
theorem exists_exhaustive_tree (S : Finset (Fin d → ℝ)) (hS : S.Nonempty) :
    ∃ T ∈ candidates S, ∃ G : SimpleGraph ↥(S ∪ T), G.IsTree ∧
      G.edgeWeightSum (rectilinearWeight (S ∪ T)) = exhaustiveLength S hS := by
  let f (T : Finset (Fin d → ℝ)) := mstLength (S ∪ T) (hS.mono subset_union_left)
  have hne : (candidates S).Nonempty := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨T, hT, hmin⟩ := (candidates S).exists_min_image f hne
  have he : f T = exhaustiveLength S hS :=
    le_antisymm (le_inf' hne _ hmin) (exhaustiveLength_le hS hT)
  obtain ⟨G, hG, hcost⟩ := mem_spanningCosts.mp
    (min'_mem _ (spanningCosts_nonempty (hS.mono (subset_union_left (s₂ := T)))))
  exact ⟨T, hT, G, hG, hcost.trans he⟩

open Classical in
/-- An unrestricted optimum supported on grid points exists if and only if the least cost
from the finite subset search is an unrestricted minimum. -/
theorem grid_optimum_iff_exhaustive (S : Finset (Fin d → ℝ)) (hS : S.Nonempty) :
    (∃ V : Finset (Fin d → ℝ), S ⊆ V ∧ V ⊆ hananGrid S ∧
      ∃ c ∈ spanningCosts V, IsLeast (steinerCosts S) c) ↔
    IsLeast (steinerCosts S) (exhaustiveLength S hS) := by
  obtain ⟨T, hT, G, hG, he⟩ := exists_exhaustive_tree S hS
  have hc := mem_spanningCosts.mpr ⟨G, hG, he⟩
  have hall : exhaustiveLength S hS ∈ steinerCosts S := ⟨_, subset_union_left, hc⟩
  constructor
  · rintro ⟨V, hSV, hV, c, hcost, hmin⟩
    have hdiff : V \ S ∈ candidates S :=
      mem_powerset.mpr (fun q hq => mem_sdiff.mpr ⟨hV (mem_sdiff.mp hq).1, (mem_sdiff.mp hq).2⟩)
    have hle := exhaustiveLength_le hS hdiff
    have hle' : exhaustiveLength S hS ≤ mstLength V (hS.mono hSV) := by
      simpa only [union_sdiff_of_subset hSV] using hle
    have heq := le_antisymm (hle'.trans (min'_le _ _ hcost)) (hmin.2 hall)
    exact heq.symm ▸ hmin
  · intro hmin
    refine ⟨_, subset_union_left, union_subset (subset_hananGrid S) ?_, _, hc, hmin⟩
    exact (mem_powerset.mp hT).trans sdiff_subset

theorem spanningCost_nonneg {V : Finset (Fin d → ℝ)} {c : ℝ} (hc : c ∈ spanningCosts V) :
    0 ≤ c := by
  classical
  obtain ⟨G, -, rfl⟩ := mem_spanningCosts.mp hc
  refine sum_nonneg fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ x y => rw [rectilinearWeight_mk]; exact sum_nonneg fun _ _ => abs_nonneg _

/-- A singleton terminal set has unrestricted optimum zero, in every dimension. -/
theorem singleton_optimum (p : Fin d → ℝ) : IsLeast (steinerCosts {p}) 0 := by
  classical
  have hs : ({p} : Finset (Fin d → ℝ)).Nonempty := singleton_nonempty _
  obtain ⟨c, hc⟩ := spanningCosts_nonempty hs
  obtain ⟨G, hG, rfl⟩ := mem_spanningCosts.mp hc
  have hz : G.edgeWeightSum (rectilinearWeight {p}) = 0 := by
    rw [hG.edgeWeightSum_of_eq_const _ 0 (fun e he => ?_)]
    · simp
    · induction e using Sym2.inductionOn with
      | _ x y => exact ((he : G.Adj x y).ne (Subsingleton.elim _ _)).elim
  exact ⟨⟨{p}, Subset.rfl, mem_spanningCosts.mpr ⟨G, hG, hz⟩⟩,
    fun _ ⟨_, _, hc⟩ => spanningCost_nonneg hc⟩

end RectilinearSteiner
