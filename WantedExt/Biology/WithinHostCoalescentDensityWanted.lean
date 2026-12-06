/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.Kingman
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory
open scoped ENNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace WantedExt.Biology.WithinHostCoalescentDensityWanted

/-- A fully observed transmission tree, with times expressed as ages increasing into the past.
The ordered children list records every outgoing transmission exactly once. Its ordering fixes
the insertion order when transmission dates tie. -/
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

/-- One attachment edge index and attachment age for each leaf after the removal sample.
Host `i` has `children.length + 1` leaves; a host without children has no attachment coordinates. -/
abbrev HostGenealogy {n : ℕ} (T : TransmissionTree n) (i : Fin n) :=
  Fin (T.children i).length → ℕ × ℝ

/-- The coloured genealogy as host pieces. Identifying a child's infection root with its
transmission leaf in its parent's piece pastes these pieces into the sampled genealogy. -/
abbrev ColouredGenealogy {n : ℕ} (T : TransmissionTree n) :=
  (i : Fin n) → HostGenealogy T i

/-- The age of a leaf contributed by an outgoing transmission. The first leaf, not indexed
here, is the genome sampled at `T.removalAge i`. -/
def leafAge {n : ℕ} (T : TransmissionTree n) (i : Fin n)
    (j : Fin (T.children i).length) : ℝ :=
  T.infectionAge ((T.children i).get j)

/-- Insert a dated leaf into an edge, splitting that edge at the attachment age. Edges are
young/old age pairs. Values for an invalid edge index are totalized; `Admissible` excludes them. -/
def insertLeaf (edges : List (ℝ × ℝ)) (x : ℝ × (ℕ × ℝ)) : List (ℝ × ℝ) :=
  let edge := edges.getD x.2.1 (0, 0)
  edges.eraseIdx x.2.1 ++ [(edge.1, x.2.2), (x.2.2, edge.2), (x.1, x.2.2)]

/-- Edges of the partial genealogy before inserting leaf `j`, starting from the removal
sample's single edge to the infection root and inserting earlier leaves in increasing age. -/
def partialEdges {n : ℕ} (T : TransmissionTree n) (i : Fin n) (G : HostGenealogy T i)
    (j : Fin (T.children i).length) : List (ℝ × ℝ) :=
  ((List.ofFn (fun k => (leafAge T i k, G k))).take j.val).foldl insertLeaf
    [(T.removalAge i, T.infectionAge i)]

/-- All attachments lie in the interiors of existing edges, after their leaf dates and
before infection. Endpoint coincidences have zero attachment-time reference measure. -/
def Admissible {n : ℕ} (T : TransmissionTree n) (i : Fin n) (G : HostGenealogy T i) : Prop :=
  ∀ j, let edges := partialEdges T i G j
    (G j).1 < edges.length ∧
    max (leafAge T i j) (edges.getD (G j).1 (0, 0)).1 < (G j).2 ∧
    (G j).2 < (edges.getD (G j).1 (0, 0)).2

/-- Total partial-tree branch length available between ages `d` and `t`. -/
noncomputable def availableLength (edges : List (ℝ × ℝ)) (d t : ℝ) : ℝ :=
  (edges.map (fun edge => max 0 (min t edge.2 - max d edge.1))).sum

/-- Standard Kingman pair survival after rescaling physical time by `τ`. The prerequisite's
two-lineage holding time has rate one, so the rescaled pair has rate `1 / τ` for `τ > 0`. -/
noncomputable def pairSurvival (τ a : ℝ) : ℝ :=
  (piMeasure 2).real {ω | a < τ * (KingmanTimes.ofPi 2).T 2 ω}

/-- Sequential attachment density from the Kingman pair survival law. The denominator
conditions each new lineage separately to attach before infection, given the partial tree. -/
noncomputable def hostDensity {n : ℕ} (T : TransmissionTree n) (τ : ℝ) (i : Fin n)
    (G : HostGenealogy T i) : ℝ≥0∞ := by
  classical
  exact if Admissible T i G then ENNReal.ofReal
    (∏ j, τ⁻¹ * pairSurvival τ
      (availableLength (partialEdges T i G j) (leafAge T i j) (G j).2) /
      (1 - pairSurvival τ
        (availableLength (partialEdges T i G j) (leafAge T i j) (T.infectionAge i))))
    else 0

/-- Counting measure on attachment edge choices times Lebesgue measure on attachment ages,
independently for all insertions. The empty product is a unit mass for a one-leaf host. -/
noncomputable def hostReference {n : ℕ} (T : TransmissionTree n) (i : Fin n) :
    Measure (HostGenealogy T i) :=
  Measure.pi (fun _ => (Measure.count : Measure ℕ).prod (volume : Measure ℝ))

/-- Product attachment-coordinate reference measure for the coloured genealogy. -/
noncomputable def genealogyReference {n : ℕ} (T : TransmissionTree n) :
    Measure (ColouredGenealogy T) :=
  Measure.pi (hostReference T)

/-- Didelot et al.'s within-host genealogy likelihood, with `A_j` the available branch length
to attachment and `B_j` the available branch length to infection. Zero outside admissible trees. -/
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

/-- **Within-host coalescent density of a coloured genealogy** (Didelot, Gardy and Colijn,
2014, Equation (3)). Construct the per-host sequentially conditioned probability laws for a
fully observed outbreak with one genome sampled at each removal and a complete, single-lineage
transmission bottleneck. A transmitted lineage is sampled neutrally from the infector: attachment
edge choices use counting measure with the same pair rate on every edge. The physical Kingman
timescale is the positive constant `N_e * g`; all `n` hosts are observed, and `T.root : Fin n`
ensures that the outbreak is nonempty. Strict infection/removal and attachment inequalities
exclude zero-length conditioning windows and null boundary configurations.

The first equality specifies each host law by the prerequisite Kingman pair survival probability,
conditioning each added leaf to join the partial genealogy before the infection root. The second
equality gives the conditional independence factorization and its explicit density:
`p(G | T, N_e g) = ∏ i, ∏ j=2,…,n_i,
  (N_e g)⁻¹ exp(-A_j/(N_e g)) / (1 - exp(-B_j/(N_e g)))`.
Here `n_i = (T.children i).length + 1`, and attachment coordinate `j` denotes source leaf `j + 2`.
The dated leaves are the removal sample and every outgoing transmission, in increasing age.
`partialEdges` computes the partial tree, so both available lengths depend on its actual geometry.
The density is relative to counting measure on attachment edges and Lebesgue measure on times.

For at most two leaves this agrees with conditioning the whole within-host genealogy to merge
before infection. For three or more leaves it generally does not: later `B_j` depend on the
partial genealogy, whereas global conditioning has one genealogy-independent normalizer.
This construction specifies Equation (3), retaining that distinction.

The between-host model in the source is Markov SIR with population `N`, infection rate
`β S I / N` and removal rate `γ I`. Since `T` is conditioned on here, its path law and these rates
do not enter this conditional density. The source uses the resulting likelihood in the posterior
`p(T, β, γ, N_e g | G) ∝ p(G | T, N_e g) p(T | β, γ) p(β) p(γ) p(N_e g)`;
its transmission/coalescent coincidence as `N_e g → 0` is background to this positive-timescale
construction, not an identification of transmission times with coalescent nodes.

Source: X. Didelot, J. Gardy and C. Colijn, "Bayesian inference of infectious disease transmission
from whole-genome sequence data", Molecular Biology and Evolution 31(7) (2014), 1869–1879,
Materials and Methods, "Model for the Genealogical Process within Hosts" and "Bayesian
Decomposition", Equations (1)–(3), https://doi.org/10.1093/molbev/msu121. -/
def_wanted colouredGenealogyLaw {n : ℕ} (T : TransmissionTree n) (N_e g : ℝ)
    (hN_e : 0 < N_e) (hg : 0 < g) :
    {P : (i : Fin n) → ProbabilityMeasure (HostGenealogy T i) //
      (∀ i, (P i : Measure (HostGenealogy T i)) =
        (hostReference T i).withDensity (hostDensity T (N_e * g) i)) ∧
      Measure.pi (fun i => (P i : Measure (HostGenealogy T i))) =
        (genealogyReference T).withDensity (genealogyDensity T (N_e * g))}

end WantedExt.Biology.WithinHostCoalescentDensityWanted
