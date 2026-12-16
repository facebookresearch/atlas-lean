/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Defective colourings of finite graphs

Every finite simple graph admits a colouring with the stated palette size and defect bound.
The proof minimizes the number of monochromatic ordered adjacent pairs and recolours a
vertex if its current colour has more neighbours than another colour.

Sources: L. Lovász, "On decomposition of graphs", Studia Scientiarum Mathematicarum
Hungarica 1 (1966); F. Kuhn, "Weak Graph Colorings: Distributed Algorithms and Applications",
SPAA 2009.
-/

namespace SimpleGraph

open Finset

open Classical in
private noncomputable def monochromaticPairs {V C : Type*} [DecidableEq C] (G : SimpleGraph V)
    (c : V → C) (s : Finset V) : ℕ :=
  ∑ u ∈ s, ∑ w ∈ s, if G.Adj u w ∧ c u = c w then 1 else 0

open Classical in
private lemma monochromaticPairs_split {V C : Type*} [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    (c : V → C) (v : V) :
    monochromaticPairs G c univ = monochromaticPairs G c (univ.erase v) +
      2 * ((G.neighborFinset v).filter fun u => c u = c v).card := by
  let f := fun u w => if G.Adj u w ∧ c u = c w then (1 : ℕ) else 0
  have hsym (u w : V) : f u w = f w u := by
    simp only [f, G.adj_comm, eq_comm]
  have hrow : (∑ w, f v w) =
      ((G.neighborFinset v).filter fun u => c u = c v).card := by
    rw [← card_filter]
    congr 1
    ext w
    simp [mem_neighborFinset, eq_comm]
  have hcol : (∑ u ∈ univ.erase v, f u v) =
      ((G.neighborFinset v).filter fun u => c u = c v).card := by
    have h := sum_erase_add univ (fun u => f u v) (mem_univ v)
    have hv : f v v = 0 := by simp [f]
    rw [hv, add_zero] at h
    rw [h]
    simpa only [hsym] using hrow
  have hrows : (∑ u ∈ univ.erase v, ∑ w, f u w) =
      monochromaticPairs G c (univ.erase v) + ∑ u ∈ univ.erase v, f u v := by
    simp_rw [← sum_erase_add univ (f _) (mem_univ v)]
    exact sum_add_distrib
  change (∑ u, ∑ w, f u w) = _
  rw [← sum_erase_add univ (fun u => ∑ w, f u w) (mem_univ v), hrows, hcol, hrow]
  omega

open Classical in
/-- Every finite simple graph of maximum degree $\Delta$ has a $d$-defective colouring with
$k = \lceil(\Delta + 1) / (d + 1)\rceil$ available colours: each vertex has at most $d$ neighbours
of its own colour. Here $d \in \mathbb{N}$ expresses the nonnegative integer defect bound, and
natural-number division $(\Delta + d + 1) / (d + 1)$ equals this ceiling since $d + 1 > 0$.

The palette `Fin k` is a relabelling of $\{1, \dots, k\}$; every colour need not be used.
For $d = 0$, the neighbour bound is precisely proper colouring. Connectedness and distinct
polynomially bounded vertex identifiers describe the distributed setting and are unnecessary
for this existence result, which holds for every finite simple graph, including the empty graph.

Sources: L. Lovász, "On decomposition of graphs", Studia Scientiarum Mathematicarum
Hungarica 1 (1966); F. Kuhn, "Weak Graph Colorings: Distributed Algorithms and Applications",
SPAA 2009. -/
public theorem exists_defectiveColoring (V : Type*) [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    ∃ c : V → Fin ((G.maxDegree + d + 1) / (d + 1)), ∀ v : V,
      ((G.neighborFinset v).filter fun u => c u = c v).card ≤ d
    := by
  let k := (G.maxDegree + d + 1) / (d + 1)
  have hk : 0 < k := Nat.div_pos (by omega) (by omega)
  have hbound : G.maxDegree < (d + 1) * k := by
    have hmod := Nat.mod_lt (G.maxDegree + d + 1) (by omega : 0 < d + 1)
    have hdiv := Nat.mod_add_div (G.maxDegree + d + 1) (d + 1)
    dsimp [k]
    omega
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨c, _, hc⟩ := exists_min_image (univ : Finset (V → Fin k))
    (fun c => monochromaticPairs G c univ) univ_nonempty
  refine ⟨c, fun v => ?_⟩
  have hmin (a : Fin k) :
      ((G.neighborFinset v).filter fun u => c u = c v).card ≤
        ((G.neighborFinset v).filter fun u => c u = a).card := by
    let c' := Function.update c v a
    have hcore : monochromaticPairs G c' (univ.erase v) =
        monochromaticPairs G c (univ.erase v) := by
      unfold monochromaticPairs
      apply sum_congr rfl
      intro u hu
      apply sum_congr rfl
      intro w hw
      simp only [c', Function.update_of_ne (ne_of_mem_erase hu),
        Function.update_of_ne (ne_of_mem_erase hw)]
    have hnew : ((G.neighborFinset v).filter fun u => c' u = c' v) =
        (G.neighborFinset v).filter fun u => c u = a := by
      ext u
      by_cases hu : u = v
      · subst u
        simp
      · simp [c', hu]
    have h := hc c' (mem_univ c')
    rw [monochromaticPairs_split G c v, monochromaticPairs_split G c' v,
      hcore, hnew] at h
    omega
  by_contra h
  have hall (a : Fin k) : d + 1 ≤
      ((G.neighborFinset v).filter fun u => c u = a).card := by
    have := hmin a
    omega
  have hsum : k * (d + 1) ≤ G.degree v := by
    calc
      k * (d + 1) = ∑ _a : Fin k, (d + 1) := by simp
      _ ≤ ∑ a : Fin k, ((G.neighborFinset v).filter fun u => c u = a).card :=
        sum_le_sum fun a _ => hall a
      _ = G.degree v := by
        rw [sum_card_fiberwise_eq_card_filter]
        simp
  have hdegree := G.degree_le_maxDegree v
  rw [Nat.mul_comm] at hsum
  omega

end SimpleGraph
