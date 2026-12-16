/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.IncompatibleArcs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coverage bin packing on a splicing graph

A splicing graph summarizes the RNA-seq reads of one gene: a finite directed acyclic graph whose
arcs are splice junctions weighted by the number of reads spanning them, with an added source and
sink. BinPacker sweeps a topological order of the graph cut by cut. The arcs crossing a gap between
two consecutive positions form a maximal set of pairwise incompatible arcs, and at each step items
(transcript fragments, with the depths they carry as sizes) are packed into bins (arcs, with their
read counts as capacities) by a 0–1 quadratic program that penalizes the squared mismatch between
each capacity and the total size packed into that bin. Replacing every product of two assignment
variables by a new binary variable with three linear constraints turns the program into an
equivalent 0–1 integer linear program.

## Lean conventions

* A splicing graph is given by read counts `weight u v : ℕ`; its arcs are the pairs with a
  positive count (`junctionGraph`), and it must be an `s`-`t` DAG
  (`MathlibExt.Combinatorics.Digraph.SafeSequences.IsSTDAG`) for its source and sink.
* A packing instance has bins `Fin m` with capacities `c : Fin m → ℝ` and items `Fin n` with
  sizes `w : Fin n → ℝ`; an assignment is a real matrix `x : Fin m → Fin n → ℝ` whose entries
  are required to be `0` or `1`. The lower bounds `r : Fin m → ℕ` on the number of items per bin
  are `1` for the program of the source's Equation (1) and the previous item counts for the
  trap-vertex program of Equation (2).
* The linearized program uses `y : Fin m → Fin n → Fin n → ℝ`; the entry `y i j k` with
  `j ≤ k` replaces both products `x i j * x i k` and `x i k * x i j`, and the entries with
  `j > k` do not enter.

## Main results

* `SplicingGraph.gapArcs_maximal`: in a splicing graph with a topological order and for
  `1 ≤ i < |V|`, the source is first, the sink is last, the arcs crossing the gap `i` are
  pairwise incompatible, every other arc is compatible with one of them, and they form a maximal
  incompatible arc set.
* `isPackingAssignment_iff` and `isPackingAssignment_one_iff`: the feasible assignments are the
  matrices of maps from items to bins with at least `r i` items in bin `i`; for `r = 1` these
  are the surjective maps, so each item goes to exactly one bin and each bin receives an item.
* `packingObjective_assignmentMatrix`: for the matrix of a map from items to bins the objective
  is the sum over bins of the squared difference between capacity and packed size.
* `IsLinearizedAssignment.eq_mul` and `IsLinearizedAssignment.linearObjective_eq`: at every
  feasible point of the linearized program `y i j k = x i j * x i k` for `j ≤ k`, and the linear
  objective equals the quadratic one.
* `isOptimalLinearized_iff`: a point is optimal for the linearized program if and only if its
  assignment is optimal for the quadratic program and `y` is the matrix of products.

## References

* J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker:
  packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Computational Biology
  12(2) (2016) e1004772, Methods, Section 2 and Section 3 (Steps 2–4, Equations (1) and (2)),
  <https://doi.org/10.1371/journal.pcbi.1004772> (PMC4760927).
-/

@[expose] public section

namespace Domains.Biology.Transcriptomics.SplicingGraphBinPacking

open Finset
open MathlibExt.Combinatorics.Digraph.SafeSequences (IsSTDAG)

section SplicingGraph

variable {V : Type*}

/-- **Junction graph of read counts.** For read counts `w : V → V → ℕ`, where `w u v` counts the
reads spanning the junction from `u` to `v`, the digraph on `V` with an arc from `u` to `v`
exactly when `0 < w u v`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 2 (edge weights are the numbers of reads spanning the
junctions). -/
def junctionGraph (w : V → V → ℕ) : Digraph V where
  Adj u v := 0 < w u v

/-- **Splicing graph.** Read counts `weight u v` on ordered pairs of vertices together with a
source `source` and a sink `sink`, such that the junction graph of `weight` (an arc from `u` to
`v` exactly when `0 < weight u v`) is an `s`-`t` DAG for `s = source` and `t = sink`: it has no
directed cycle, every vertex is reachable from `source`, and `sink` is reachable from every
vertex.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods (splicing graphs are directed acyclic graphs), Section 2 (edge
weights) and Section 3 (the added source and sink). -/
structure SplicingGraph (V : Type*) where
  /-- The number of reads spanning the junction from the first vertex to the second. -/
  weight : V → V → ℕ
  /-- The added source. -/
  source : V
  /-- The added sink. -/
  sink : V
  /-- The junction graph of `weight` is an `s`-`t` DAG for `source` and `sink`. -/
  isSTDAG : IsSTDAG (junctionGraph weight) source sink

/-- **Cut sets of a splicing graph are maximal incompatible sets.** Let `S` be a splicing graph
on a finite vertex type, let `σ` be a topological order of its junction graph and let `i` be a
natural number with `1 ≤ i < |V|`. Then `σ` puts the source at position `0` and the sink at
position `|V| - 1`; the arcs crossing the gap `i` (the arcs `(u, v)` with `σ u < i ≤ σ v`) are
pairwise incompatible; every other arc is compatible with one of them; and they form a maximal
set of pairwise incompatible arcs.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 2 (the edges crossing two consecutive nodes of a
canonical splicing graph form a maximal set of pairwise incompatible edges). -/
theorem SplicingGraph.gapArcs_maximal [Fintype V] (S : SplicingGraph V)
    {σ : V ≃ Fin (Fintype.card V)} (hσ : (junctionGraph S.weight).IsTopologicalOrder σ)
    {i : ℕ} (hi₁ : 1 ≤ i) (hi : i < Fintype.card V) :
    (σ S.source : ℕ) = 0 ∧ (σ S.sink : ℕ) + 1 = Fintype.card V ∧
      ((junctionGraph S.weight).gapArcs σ i).Pairwise
        (fun e f => ¬ (junctionGraph S.weight).ArcsCompatible e f) ∧
      (∀ e, (junctionGraph S.weight).Adj e.1 e.2 → e ∉ (junctionGraph S.weight).gapArcs σ i →
        ∃ f ∈ (junctionGraph S.weight).gapArcs σ i,
          (junctionGraph S.weight).ArcsCompatible e f) ∧
      Maximal (junctionGraph S.weight).IsIncompatibleArcSet
        ((junctionGraph S.weight).gapArcs σ i) :=
  ⟨hσ.val_source_eq_zero S.isSTDAG, hσ.val_sink_add_one S.isSTDAG,
    hσ.pairwise_not_arcsCompatible_gapArcs i,
    fun _ he hne => Digraph.exists_arcsCompatible_mem_gapArcs hσ S.isSTDAG hi₁ hi he hne,
    Digraph.maximal_isIncompatibleArcSet_gapArcs hσ S.isSTDAG hi₁ hi⟩

end SplicingGraph

section Packing

variable {m n : ℕ}

/-- **Squared-mismatch packing objective.** For bin capacities `c : Fin m → ℝ`, item sizes
`w : Fin n → ℝ` and an assignment matrix `x : Fin m → Fin n → ℝ`, the value
`∑ i, (c i - ∑ j, w j * x i j) ^ 2`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 3, Equations (1) and (2) (objective `f`). -/
def packingObjective (c : Fin m → ℝ) (w : Fin n → ℝ) (x : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i, (c i - ∑ j, w j * x i j) ^ 2

/-- **Feasible packing assignment.** For lower bounds `r : Fin m → ℕ`, a matrix
`x : Fin m → Fin n → ℝ` is a feasible packing assignment when every entry is `0` or `1`, every
column sums to `1` (`∑ i, x i j = 1` for each item `j`), and every row `i` sums to at least
`r i` (`r i ≤ ∑ j, x i j`). With `r i = 1` for all `i` these are the constraints of the source's
Equation (1); with `r i` the number of items previously packed into bin `i` they are those of
Equation (2).

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 3, Equations (1) and (2) (constraints). -/
def IsPackingAssignment (r : Fin m → ℕ) (x : Fin m → Fin n → ℝ) : Prop :=
  (∀ i j, x i j = 0 ∨ x i j = 1) ∧ (∀ j, ∑ i, x i j = 1) ∧ ∀ i, (r i : ℝ) ≤ ∑ j, x i j

/-- **Optimal packing assignment.** For lower bounds `r`, capacities `c` and sizes `w`, a matrix
`x` is an optimal packing assignment when it is a feasible packing assignment for `r` and
`packingObjective c w x ≤ packingObjective c w x'` for every feasible packing assignment `x'`
for `r`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 3, Equations (1) and (2) (`min f`). -/
def IsOptimalPacking (r : Fin m → ℕ) (c : Fin m → ℝ) (w : Fin n → ℝ)
    (x : Fin m → Fin n → ℝ) : Prop :=
  IsPackingAssignment r x ∧
    ∀ x', IsPackingAssignment r x' → packingObjective c w x ≤ packingObjective c w x'

/-- **Matrix of a map from items to bins.** For `f : Fin n → Fin m`, the matrix with entry `1`
at `(i, j)` when `f j = i` and `0` otherwise.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 3 (`x_ij = 1` if item `j` is packed into
bin `i`, `0` otherwise). -/
def assignmentMatrix (f : Fin n → Fin m) : Fin m → Fin n → ℝ :=
  fun i j => if f j = i then 1 else 0

/-- **Feasible assignments are maps from items to bins.** For lower bounds `r : Fin m → ℕ`, a
matrix `x` is a feasible packing assignment if and only if `x` is the matrix of some map
`f : Fin n → Fin m` that sends at least `r i` items to each bin `i`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 3 (each item goes into one and only one bin;
the lower bounds of Equations (1) and (2)). -/
theorem isPackingAssignment_iff {r : Fin m → ℕ} {x : Fin m → Fin n → ℝ} :
    IsPackingAssignment r x ↔
      ∃ f : Fin n → Fin m, x = assignmentMatrix f ∧
        ∀ i, r i ≤ (univ.filter fun j => f j = i).card := by
  constructor
  · rintro ⟨hbin, hcol, hrow⟩
    have hex : ∀ j, ∃ i, x i j = 1 := by
      intro j
      by_contra h
      simp only [not_exists] at h
      have h0 : ∑ i, x i j = 0 := Finset.sum_eq_zero fun i _ => (hbin i j).resolve_right (h i)
      linarith [hcol j]
    choose f hf using hex
    have huniq : ∀ i j, x i j = 1 → f j = i := by
      intro i j hij
      by_contra hne
      have h2 : x (f j) j + x i j ≤ ∑ i', x i' j := by
        have hp := Finset.sum_pair (f := fun i₀ => x i₀ j) hne
        rw [← hp]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun k _ _ => by rcases hbin k j with h | h <;> simp [h]
      rw [hf j, hij, hcol j] at h2
      norm_num at h2
    have hx : x = assignmentMatrix f := by
      funext i j
      unfold assignmentMatrix
      split_ifs with h
      · rw [← h]
        exact hf j
      · exact (hbin i j).resolve_right fun h1 => h (huniq i j h1)
    refine ⟨f, hx, fun i => ?_⟩
    have h := hrow i
    rw [hx] at h
    unfold assignmentMatrix at h
    rw [Finset.sum_boole] at h
    exact_mod_cast h
  · rintro ⟨f, rfl, hr⟩
    refine ⟨fun i j => ?_, fun j => ?_, fun i => ?_⟩
    · unfold assignmentMatrix
      split_ifs <;> simp
    · unfold assignmentMatrix
      rw [Finset.sum_ite_eq]
      simp
    · unfold assignmentMatrix
      rw [Finset.sum_boole]
      exact_mod_cast hr i

/-- **Every item in one bin and every bin used.** A matrix `x` is a feasible packing assignment
for the lower bounds `r i = 1` if and only if `x` is the matrix of a surjective map from items to
bins: each item goes into exactly one bin and each bin receives at least one item.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 3, Equation (1) (one item goes into one and
only one bin, and each bin receives at least one item). -/
theorem isPackingAssignment_one_iff {x : Fin m → Fin n → ℝ} :
    IsPackingAssignment (fun _ => 1) x ↔
      ∃ f : Fin n → Fin m, Function.Surjective f ∧ x = assignmentMatrix f := by
  rw [isPackingAssignment_iff]
  constructor
  · rintro ⟨f, hx, hr⟩
    refine ⟨f, fun i => ?_, hx⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (hr i)
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  · rintro ⟨f, hf, hx⟩
    refine ⟨f, hx, fun i => Finset.card_pos.mpr ?_⟩
    obtain ⟨j, hj⟩ := hf i
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- **Objective of a map from items to bins.** For capacities `c`, sizes `w` and a map
`f : Fin n → Fin m`, the packing objective of the matrix of `f` is the sum over bins `i` of
`(c i - ∑ j ∈ {j | f j = i}, w j) ^ 2`, the squared difference between the capacity of bin `i`
and the total size of the items packed into it.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Steps 2 and 3, Equation (1) (a bin may hold items of
total size smaller or larger than its capacity). -/
theorem packingObjective_assignmentMatrix (c : Fin m → ℝ) (w : Fin n → ℝ)
    (f : Fin n → Fin m) :
    packingObjective c w (assignmentMatrix f) =
      ∑ i, (c i - ∑ j ∈ univ.filter (fun j => f j = i), w j) ^ 2 := by
  unfold packingObjective assignmentMatrix
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  simp only [mul_ite, mul_one, mul_zero]

/-- **Linearized packing objective.** For capacities `c`, sizes `w`, an assignment matrix `x`
and product variables `y : Fin m → Fin n → Fin n → ℝ`, the value
`∑ i, (c i ^ 2 - 2 * c i * ∑ j, w j * x i j + ∑ j, ∑ k, w j * w k * y i (min j k) (max j k))`:
the expansion of `∑ i, (c i - ∑ j, w j * x i j) ^ 2` with each product `x i j * x i k` replaced
by `y i (min j k) (max j k)`. At feasible points of the linearized program it equals
`packingObjective c w x` (`IsLinearizedAssignment.linearObjective_eq`).

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 4 (a new variable for each quadratic term of the
objective). -/
def linearObjective (c : Fin m → ℝ) (w : Fin n → ℝ) (x : Fin m → Fin n → ℝ)
    (y : Fin m → Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, (c i ^ 2 - 2 * c i * ∑ j, w j * x i j +
    ∑ j, ∑ k, w j * w k * y i (min j k) (max j k))

/-- **Feasible point of the linearized program.** For lower bounds `r`, a pair `(x, y)` is
feasible for the linearized program when `x` is a feasible packing assignment for `r` and, for
every bin `i` and items `j ≤ k`, the entry `y i j k` is `0` or `1` and satisfies
`y i j k ≤ x i j`, `y i j k ≤ x i k` and `x i j + x i k - 1 ≤ y i j k`. The entries with
`j > k` are not constrained.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 4 (constraints on the new variables for
`1 ≤ j ≤ k ≤ n`). -/
def IsLinearizedAssignment (r : Fin m → ℕ) (x : Fin m → Fin n → ℝ)
    (y : Fin m → Fin n → Fin n → ℝ) : Prop :=
  IsPackingAssignment r x ∧ ∀ i j k, j ≤ k →
    (y i j k = 0 ∨ y i j k = 1) ∧ y i j k ≤ x i j ∧ y i j k ≤ x i k ∧
      x i j + x i k - 1 ≤ y i j k

/-- **Optimal point of the linearized program.** For lower bounds `r`, capacities `c` and sizes
`w`, a pair `(x, y)` is optimal for the linearized program when it is feasible for it and
`linearObjective c w x y ≤ linearObjective c w x' y'` for every feasible pair `(x', y')`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 4 (the 0–1 linear program). -/
def IsOptimalLinearized (r : Fin m → ℕ) (c : Fin m → ℝ) (w : Fin n → ℝ)
    (x : Fin m → Fin n → ℝ) (y : Fin m → Fin n → Fin n → ℝ) : Prop :=
  IsLinearizedAssignment r x y ∧ ∀ x' y', IsLinearizedAssignment r x' y' →
    linearObjective c w x y ≤ linearObjective c w x' y'

private theorem eq_mul_of_linear {a b y : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hy : y = 0 ∨ y = 1) (h₁ : y ≤ a) (h₂ : y ≤ b) (h₃ : a + b - 1 ≤ y) : y = a * b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hy with rfl | rfl <;>
    linarith

variable {r : Fin m → ℕ} {x : Fin m → Fin n → ℝ} {y : Fin m → Fin n → Fin n → ℝ}

/-- **The linear constraints force the products.** If `(x, y)` is feasible for the linearized
program with lower bounds `r`, then `y i j k = x i j * x i k` for every bin `i` and all items
`j ≤ k`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 4 (equivalent transformation into a 0–1 linear
program). -/
theorem IsLinearizedAssignment.eq_mul (h : IsLinearizedAssignment r x y) {i : Fin m}
    {j k : Fin n} (hjk : j ≤ k) : y i j k = x i j * x i k := by
  obtain ⟨hy, h₁, h₂, h₃⟩ := h.2 i j k hjk
  exact eq_mul_of_linear (h.1.1 i j) (h.1.1 i k) hy h₁ h₂ h₃

/-- **The linear objective equals the quadratic one on feasible points.** If `(x, y)` is
feasible for the linearized program with lower bounds `r`, then for all capacities `c` and sizes
`w`, `linearObjective c w x y = packingObjective c w x`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 4 (equivalent transformation into a 0–1 linear
program). -/
theorem IsLinearizedAssignment.linearObjective_eq (h : IsLinearizedAssignment r x y)
    (c : Fin m → ℝ) (w : Fin n → ℝ) : linearObjective c w x y = packingObjective c w x := by
  unfold linearObjective packingObjective
  refine Finset.sum_congr rfl fun i _ => ?_
  have hy : ∀ j k, y i (min j k) (max j k) = x i j * x i k := by
    intro j k
    rcases le_total j k with hjk | hkj
    · rw [min_eq_left hjk, max_eq_right hjk]
      exact h.eq_mul hjk
    · rw [min_eq_right hkj, max_eq_left hkj, mul_comm (x i j)]
      exact h.eq_mul hkj
  have hsq : (∑ j, w j * x i j) ^ 2 = ∑ j, ∑ k, w j * w k * (x i j * x i k) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [hy]
  rw [sub_sq, hsq]

/-- **Products of a feasible assignment are feasible.** If `x` is a feasible packing assignment
for the lower bounds `r`, then `x` together with the products `y i j k = x i j * x i k` is
feasible for the linearized program.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 4 (equivalent transformation into a 0–1 linear
program). -/
theorem isLinearizedAssignment_mul (h : IsPackingAssignment r x) :
    IsLinearizedAssignment r x fun i j k => x i j * x i k := by
  refine ⟨h, fun i j k _ => ?_⟩
  rcases h.1 i j with h₁ | h₁ <;> rcases h.1 i k with h₂ | h₂ <;>
    simp only [h₁, h₂] <;> norm_num

/-- **The linearized program is equivalent to the quadratic program.** For lower bounds `r`,
capacities `c` and sizes `w`, a pair `(x, y)` is optimal for the linearized program if and only
if `x` is an optimal packing assignment and `y i j k = x i j * x i k` for every bin `i` and all
items `j ≤ k`.

Source: J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang,
*BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol.
12(2) (2016) e1004772, Methods, Section 3, Step 4 (the 0–1 quadratic program is equivalently
transformed into a 0–1 linear program). -/
theorem isOptimalLinearized_iff {c : Fin m → ℝ} {w : Fin n → ℝ} :
    IsOptimalLinearized r c w x y ↔
      IsOptimalPacking r c w x ∧ ∀ i j k, j ≤ k → y i j k = x i j * x i k := by
  constructor
  · rintro ⟨hxy, hmin⟩
    refine ⟨⟨hxy.1, fun x' hx' => ?_⟩, fun i j k hjk => hxy.eq_mul hjk⟩
    have h := hmin x' _ (isLinearizedAssignment_mul hx')
    rwa [hxy.linearObjective_eq, (isLinearizedAssignment_mul hx').linearObjective_eq] at h
  · rintro ⟨⟨hx, hmin⟩, hy⟩
    have hxy : IsLinearizedAssignment r x y := ⟨hx, fun i j k hjk => by
      rw [hy i j k hjk]
      exact (isLinearizedAssignment_mul hx).2 i j k hjk⟩
    refine ⟨hxy, fun x' y' hxy' => ?_⟩
    rw [hxy.linearObjective_eq, hxy'.linearObjective_eq]
    exact hmin x' hxy'.1

end Packing

end Domains.Biology.Transcriptomics.SplicingGraphBinPacking
