/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Kingman
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Within-host genealogies of a fully observed transmission tree

The objects of Didelot, Gardy and Colijn's within-host coalescent model: a fully observed
transmission tree, the attachment coordinates of each host's genealogy, the partial genealogy
built by inserting dated leaves, the branch length available to a new lineage, and the
sequential attachment densities and their reference measures.

## References

* X. Didelot, J. Gardy and C. Colijn, "Bayesian inference of infectious disease transmission
  from whole-genome sequence data", Molecular Biology and Evolution 31(7) (2014), 1869–1879,
  Materials and Methods, Equations (2)–(3).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace Domains.Biology.Epidemiology.WithinHostCoalescentDensity

/-- **Fully observed transmission tree.** `n` hosts, one of them the root, each other host with
a parent (its infector), infection and removal ages increasing into the past with removal
younger than infection, every transmission from `i` to `j` strictly between the removal and
infection ages of `i` and younger than the infection of `i`, and for each host the list of the
hosts it infected, without repetition and ordered by increasing infection age. -/
structure TransmissionTree (n : ℕ) where
  root : Fin n
  parent : Fin n → Option (Fin n)
  infectionAge : Fin n → ℝ
  removalAge : Fin n → ℝ
  children : Fin n → List (Fin n)
  parent_none : ∀ i, parent i = none ↔ i = root
  removal_lt_infection : ∀ i, removalAge i < infectionAge i
  transmission_between : ∀ i j, parent j = some i →
    removalAge i < infectionAge j ∧ infectionAge j < infectionAge i
  children_nodup : ∀ i, (children i).Nodup
  mem_children : ∀ i j, j ∈ children i ↔ parent j = some i
  children_ordered : ∀ i, (children i).Pairwise
    (fun j k => infectionAge j ≤ infectionAge k)

/-- **Attachment coordinates of a host genealogy.** For host `i`, one pair (edge index,
attachment age) for each outgoing transmission of `i`, in the order of `T.children i`. -/
abbrev HostGenealogy {n : ℕ} (T : TransmissionTree n) (i : Fin n) :=
  Fin (T.children i).length → ℕ × ℝ

/-- **Coloured genealogy.** One family of attachment coordinates for each host. -/
abbrev ColouredGenealogy {n : ℕ} (T : TransmissionTree n) :=
  (i : Fin n) → HostGenealogy T i

/-- **Age of a transmission leaf.** The age of leaf `j` of host `i`: the infection age of the
`j`-th host in `T.children i`. -/
def leafAge {n : ℕ} (T : TransmissionTree n) (i : Fin n)
    (j : Fin (T.children i).length) : ℝ :=
  T.infectionAge ((T.children i).get j)

/-- **Leaf insertion into a list of edges.** For edges given as (young age, old age) pairs and a
leaf `x = (d, (k, t))` with date `d`, edge index `k` and attachment age `t`: remove edge `k`,
say `(a, b)`, and append the three edges `(a, t)`, `(t, b)` and `(d, t)`. An index beyond the
list reads the edge `(0, 0)`. -/
def insertLeaf (edges : List (ℝ × ℝ)) (x : ℝ × (ℕ × ℝ)) : List (ℝ × ℝ) :=
  let edge := edges.getD x.2.1 (0, 0)
  edges.eraseIdx x.2.1 ++ [(edge.1, x.2.2), (x.2.2, edge.2), (x.1, x.2.2)]

/-- **Partial edges before leaf `j`.** Starting from the single edge
`(T.removalAge i, T.infectionAge i)`, insert with `insertLeaf` the leaves `0, …, j - 1` of host
`i`, each with its age `leafAge T i k` and its coordinates `G k`. -/
def partialEdges {n : ℕ} (T : TransmissionTree n) (i : Fin n) (G : HostGenealogy T i)
    (j : Fin (T.children i).length) : List (ℝ × ℝ) :=
  ((List.ofFn (fun k => (leafAge T i k, G k))).take j.val).foldl insertLeaf
    [(T.removalAge i, T.infectionAge i)]

/-- **Admissible attachment coordinates of a host genealogy.** For every leaf `j`, its edge
index is an index of `partialEdges T i G j`, and its attachment age lies strictly after both the
leaf's age and the young end of that edge, and strictly before the edge's old end. -/
def Admissible {n : ℕ} (T : TransmissionTree n) (i : Fin n) (G : HostGenealogy T i) : Prop :=
  ∀ j, let edges := partialEdges T i G j
    (G j).1 < edges.length ∧
    max (leafAge T i j) (edges.getD (G j).1 (0, 0)).1 < (G j).2 ∧
    (G j).2 < (edges.getD (G j).1 (0, 0)).2

/-- **Available branch length.** The total length of the parts of the edges `(a, b)` that lie
between the ages `d` and `t`: the sum of `max 0 (min t b - max d a)` over the edges. -/
noncomputable def availableLength (edges : List (ℝ × ℝ)) (d t : ℝ) : ℝ :=
  (edges.map (fun edge => max 0 (min t edge.2 - max d edge.1))).sum

/-- **Rescaled pair survival.** The probability, under `piMeasure 2`, that `τ` times the
two-lineage holding time `(KingmanTimes.ofPi 2).T 2` exceeds `a`. -/
noncomputable def pairSurvival (τ a : ℝ) : ℝ :=
  (piMeasure 2).real {ω | a < τ * (KingmanTimes.ofPi 2).T 2 ω}

/-- **Sequential attachment density of a host genealogy.** Zero unless `Admissible T i G`;
otherwise `ofReal (∏ j, τ⁻¹ * pairSurvival τ A_j / (1 - pairSurvival τ B_j))`, where `A_j` and
`B_j` are the `availableLength` of `partialEdges T i G j` from `leafAge T i j` to the
attachment age `(G j).2`, resp. to `T.infectionAge i`. -/
noncomputable def hostDensity {n : ℕ} (T : TransmissionTree n) (τ : ℝ) (i : Fin n)
    (G : HostGenealogy T i) : ℝ≥0∞ := by
  classical
  exact if Admissible T i G then ENNReal.ofReal
    (∏ j, τ⁻¹ * pairSurvival τ
      (availableLength (partialEdges T i G j) (leafAge T i j) (G j).2) /
      (1 - pairSurvival τ
        (availableLength (partialEdges T i G j) (leafAge T i j) (T.infectionAge i))))
    else 0

/-- **Reference measure of a host genealogy.** The product, over the leaves, of counting measure
on edge indices times Lebesgue measure on attachment ages. -/
noncomputable def hostReference {n : ℕ} (T : TransmissionTree n) (i : Fin n) :
    Measure (HostGenealogy T i) :=
  Measure.pi (fun _ => (Measure.count : Measure ℕ).prod (volume : Measure ℝ))

/-- **Reference measure of a coloured genealogy.** The product of the hosts' reference
measures. -/
noncomputable def genealogyReference {n : ℕ} (T : TransmissionTree n) :
    Measure (ColouredGenealogy T) :=
  Measure.pi (hostReference T)

/-- **Density of a coloured genealogy.** Zero unless `Admissible T i (G i)` for every host `i`;
otherwise `ofReal` of the product over hosts `i` and leaves `j` of
`τ⁻¹ * exp (-A_ij / τ) / (1 - exp (-B_ij / τ))`, where `A_ij` and `B_ij` are the
`availableLength` of `partialEdges T i (G i) j` from `leafAge T i j` to the attachment age
`(G i j).2`, resp. to `T.infectionAge i`. -/
noncomputable def genealogyDensity {n : ℕ} (T : TransmissionTree n) (τ : ℝ)
    (G : ColouredGenealogy T) : ℝ≥0∞ := by
  classical
  exact if ∀ i, Admissible T i (G i) then ENNReal.ofReal
    (∏ i, ∏ j, τ⁻¹ * Real.exp
      (-availableLength (partialEdges T i (G i) j) (leafAge T i j) (G i j).2 / τ) /
      (1 - Real.exp
        (-availableLength (partialEdges T i (G i) j) (leafAge T i j)
          (T.infectionAge i) / τ)))
    else 0

end Domains.Biology.Epidemiology.WithinHostCoalescentDensity
