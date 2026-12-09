/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.PartitionFunction
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Backbone distance in RNA secondary structures

We count the unweighted noncrossing partial matchings in `PartitionFunction.structures` on
`n` positions, with no arc joining adjacent positions. The vertices of the backbone are
numbered from zero. A contact adds an undirected unit edge to the path.

Source: H. S. W. Han and C. M. Reidys, *The 5′–3′ distance of RNA secondary structures*,
J. Comput. Biol. 19 (2012), 867–878; arXiv:1104.3316v3, §§2, 6.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.RNAEndpointDistance

open Cslib.Bioinformatics.RNA.PartitionFunction

/-- **Minimum maximal-stack length.** For every `(i,j) ∈ A` without an immediately inner
chord `(i+1,j-1)` (that is, no `(k,l) ∈ A` has `k=i+1` and `l+1=j`), each `t < r`
extends outward to a chord `(a,j+t) ∈ A` with `a+t=i`. On a secondary structure this
requires every maximal stack to have at least `r` arcs.
Source: Han–Reidys, arXiv:1104.3316v3, §6. -/
def StackBound (r : ℕ) (A : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ A, (¬ ∃ q ∈ A, q.1 = p.1 + 1 ∧ p.2 = q.2 + 1) →
    ∀ j < r, ∃ q ∈ A, q.1 + j = p.1 ∧ q.2 = p.2 + j

/-- **Stack bound one is unrestricted.** `StackBound 1 A` holds for every finite set of
pairs `A`, since the only offset is zero. Source: derived here. -/
theorem stackBound_one (A : Finset (ℕ × ℕ)) : StackBound 1 A := by
  intro p hp _ j hj
  obtain rfl : j = 0 := by omega
  exact ⟨p, hp, by simp, by simp⟩

/-- **Backbone and chord graph.** On `Fin n`, take the union of the path graph and the
loopless undirected graph induced by `(i.val,j.val) ∈ A`. An out-of-range pair adds no edge.
Source: Han–Reidys, arXiv:1104.3316v3, §2. -/
def graph (n : ℕ) (A : Finset (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.pathGraph n ⊔ SimpleGraph.fromRel (fun i j : Fin n => (i.val, j.val) ∈ A)

/-- **Endpoint distance.** On `n+1` positions, `distance (n+1) A` is the length of a
shortest path from `0` to `Fin.last n` in `graph (n+1) A`. Its value at length zero is
set to zero and is excluded from the distance counts. Source: Han–Reidys, arXiv:1104.3316v3,
§2; the empty-length convention is defined here. -/
noncomputable def distance : ℕ → Finset (ℕ × ℕ) → ℕ
  | 0, _ => 0
  | n + 1, A => (graph (n + 1) A).dist 0 (Fin.last n)

/-- **Coincident endpoints.** `distance 1 A = 0` for every chord set `A`.
Source: derived here. -/
theorem distance_one (A : Finset (ℕ × ℕ)) : distance 1 A = 0 := by
  exact SimpleGraph.dist_self

open Classical in
/-- **Number of canonical structures.** `total r n` counts each length-`n` secondary
structure once: filter `structures` on `n` indistinguishable positions with every pair
compatible and minimum hairpin size one by `StackBound r`, then take cardinality.
Source: Han–Reidys, arXiv:1104.3316v3, §§2, 6. -/
noncomputable def total (r n : ℕ) : ℕ :=
  ((structures (fun _ _ : Unit => True) 1 (List.replicate n ())).filter (StackBound r)).card

/-- **Unrestricted counts are Waterman numbers.** For every `n`, `total 1 n = watermanNumber 1 n`.
Source: derived here from `card_structures_eq_watermanNumber` and `stackBound_one`. -/
theorem total_one (n : ℕ) : total 1 n = watermanNumber 1 n := by
  simpa [total, stackBound_one] using card_structures_eq_watermanNumber 1 n

open Classical in
/-- **Exact distance counts.** For `n > 0`, `count r n d` counts the structures in `total r n`
with `distance n A = d`. For `n = 0` it is zero for every `r,d`, since there are no endpoints.
Source: Han–Reidys, arXiv:1104.3316v3, §§3, 6 (the marked series has zero constant term). -/
noncomputable def count (r n d : ℕ) : ℕ :=
  if n = 0 then 0 else
    ((structures (fun _ _ : Unit => True) 1 (List.replicate n ())).filter
      fun A => StackBound r A ∧ distance n A = d).card

/-- **No distance class at length zero.** `count r 0 d = 0` for all `r,d`.
Source: derived here. -/
@[simp] theorem count_zero (r d : ℕ) : count r 0 d = 0 := by simp [count]

/-- **Counting series by length.** For all natural `r,n`, `[zⁿ] Sᵣ(z) = total r n`, counting
structures with minimum stack length `r`, including the empty structure at length zero.
Source: Han–Reidys, arXiv:1104.3316v3, §§3, 6. -/
noncomputable def totalSeries (r : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (total r n : ℝ)

/-- **Distance-marked counting series.** For natural `r,n` and real `u`, the length coefficient
`[zⁿ] Wᵣ(z,u) = ∑_{0 ≤ d < n} count r n d · uᵈ`; in particular `[z⁰] Wᵣ = 0`.
Source: Han–Reidys, arXiv:1104.3316v3, Theorems 1, 5. -/
noncomputable def distanceSeries (r : ℕ) (u : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ ∑ d ∈ Finset.range n, (count r n d : ℝ) * u ^ d

/-- **Unrestricted distance frequency.** `frequency n d = count 1 n d / total 1 n` in `ℝ`.
For `n > 0` this is the probability of distance `d` at uniform length `n` and stack bound one;
at `n = 0` the numerator is zero. Source: Han–Reidys, arXiv:1104.3316v3, Theorem 4. -/
noncomputable def frequency (n d : ℕ) : ℝ := (count 1 n d : ℝ) / total 1 n

end Domains.Biology.ComputationalBiology.RNAEndpointDistance
