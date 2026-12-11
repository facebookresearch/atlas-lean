/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.LaterDivergenceTimeGraphs
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Relaxed explanations and polynomial-time algorithms for LDT graphs

The time-comparison characterization is proved in `Domains`. The targets here ask for a
reconciliation on prescribed tree topologies, a decider, and a transducer returning both
dated trees and the reconciliation itself. The plant and the edge above the ordinary root
are included even for a one-leaf tree.
-/

@[expose] public section

namespace Phylogenetics.LaterDivergence

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime P)

/-- A reconciliation of finite dated gene and species trees with coloring `σ` sends plant
to plant at their common time `p`, strictly above both ordinary roots. On a gene cluster
`C`, `μ C = (false,D)` means the species vertex `D`, and `(true,D)` means the edge entering
`D`. The target must be in the species hierarchy. Each gene leaf maps to its named species,
and only leaves map to leaves. Vertex dates agree; an edge image has gene date strictly
above its child and below every strict ancestor of the child, including the plant. In a
finite hierarchy this is precisely the open interval between child and parent dates.
`μ` is read only on gene clusters. No surjectivity or ancestral monotonicity is imposed.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Definitions 4–6, https://doi.org/10.1007/s00285-021-01631-0. -/
def IsRelaxedMap {V M : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    (T : DatedTree V) (S : DatedTree M) (σ : V → M) (p : ℝ)
    (μ : Finset V → Bool × Finset M) : Prop :=
  T.date Finset.univ < p ∧ S.date Finset.univ < p ∧
  (∀ x, μ {x} = (false, {σ x})) ∧ ∀ C ∈ T.clusters,
    let D := (μ C).2
    D ∈ S.clusters ∧ if (μ C).1 then
      S.date D < T.date C ∧ T.date C < p ∧ ∀ A ∈ S.clusters, D ⊂ A → T.date C < S.date A
    else T.date C = S.date D ∧ (D.card = 1 → C.card = 1)

/-- Fix any finite leaf sets, a simple gene graph, any coloring into the species leaves,
and candidate gene and species cluster families. An explaining pair of dated trees with
those exact cluster families exists if and only if an explaining pair with those same
families admits a relaxed reconciliation. Neither family may change; both time maps may.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Definitions 7–9 and Lemma 2 (the reverse implication forgets the reconciliation),
https://doi.org/10.1007/s00285-021-01631-0. -/
theorem_wanted relaxed_iff_muFree_fixedTopologies {V M : Type} [Fintype V] [DecidableEq V]
    [Fintype M] [DecidableEq M] (G : SimpleGraph V) (σ : V → M)
    (H : Finset (Finset V)) (K : Finset (Finset M)) :
    (∃ (T : DatedTree V) (S : DatedTree M), T.clusters = H ∧ S.clusters = K ∧ Explains T S G σ ∧
      ∃ p μ, IsRelaxedMap T S σ p μ) ↔
    ∃ (T : DatedTree V) (S : DatedTree M), T.clusters = H ∧ S.clusters = K ∧ Explains T S G σ

/-- Encode a simple graph on `Fin n` and coloring into `Fin m` as the framed bit encoding
of an explicit palette (one zero per species), the gene color indices in order, and the
full adjacency matrix in row-major order. Unused species are kept, and listing their
leaves in an explanation does not require output exponential in a binary palette size.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Theorem 2, https://doi.org/10.1007/s00285-021-01631-0; the bit encoding is chosen here. -/
noncomputable def coloredGraphCode {n m : ℕ} (G : SimpleGraph (Fin n)) (σ : Fin n → Fin m) :
    List Bool := by
  classical
  exact bitEncode (List.replicate m false, List.ofFn (fun x => (σ x).val),
    List.ofFn (fun x => List.ofFn (fun y => decide (G.Adj x y))))

/-- An input word represents a yes-instance if it encodes a nonempty finite simple gene
graph with some finite palette and a coloring for which the graph is an LDT graph.
Malformed encodings are therefore not yes-instances.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Corollary 2, https://doi.org/10.1007/s00285-021-01631-0; encoding chosen here. -/
def IsLDTInput (w : List Bool) : Prop :=
  ∃ (n m : ℕ) (G : SimpleGraph (Fin (n + 1))) (σ : Fin (n + 1) → Fin m),
    w = coloredGraphCode G σ ∧ IsLDT G σ

/-- On bitstrings encoding finite nonempty simple graphs with an explicit finite palette
and any coloring, membership in the LDT class is decidable in polynomial time in the
encoded input length. The decider rejects malformed bitstrings and all no-instances.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Corollary 2, https://doi.org/10.1007/s00285-021-01631-0; encoding chosen here. -/
theorem_wanted recognition_inP :
    (fun w => @decide (IsLDTInput w) (Classical.propDecidable _)) ∈ P

/-- For a given finite colored simple graph, a success word starts with `true` followed by
the framed encoding of a common plant date, all gene-cluster rows and all species-cluster
rows in arbitrary order, without omissions or repetitions. Each row carries its leaf
membership mask and natural date; each gene row additionally carries its reconciliation
tag and the target species cluster's mask. The decoded hierarchies and dates must explain
the input, and the actual encoded reconciliation must be relaxed. Natural ranks suffice
for the finite relative comparisons of Definition 8; the table format is chosen here.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Definitions 4–9 and Theorem 2, https://doi.org/10.1007/s00285-021-01631-0. -/
def IsScenarioCode {n m : ℕ} (G : SimpleGraph (Fin n)) (σ : Fin n → Fin m) (w : List Bool) : Prop :=
  ∃ (T : DatedTree (Fin n)) (S : DatedTree (Fin m)) (p : ℕ)
      (μ : Finset (Fin n) → Bool × Finset (Fin m)) (genes : List (Finset (Fin n) × ℕ))
      (species : List (Finset (Fin m) × ℕ)),
    Explains T S G σ ∧ IsRelaxedMap T S σ p μ ∧
    (genes.map Prod.fst).Nodup ∧ (genes.map Prod.fst).toFinset = T.clusters ∧
    (species.map Prod.fst).Nodup ∧ (species.map Prod.fst).toFinset = S.clusters ∧
    (∀ e ∈ genes, T.date e.1 = (e.2 : ℝ)) ∧ (∀ e ∈ species, S.date e.1 = (e.2 : ℝ)) ∧
    w = true :: bitEncode (p, genes.map (fun (C, t) =>
      (List.ofFn (fun x => decide (x ∈ C)), t, (μ C).1, List.ofFn (fun y => decide (y ∈ (μ C).2)))),
      species.map (fun (D, t) => (List.ofFn (fun y => decide (y ∈ D)), t)))

/-- A single polynomial-time bitstring transducer returns the empty word for malformed
inputs and non-LDT graphs. On every nonempty finite LDT graph with any coloring into an
explicit finite palette it returns a nonempty code for a relaxed scenario explaining that
very graph with that coloring, including dates, both topologies, and the reconciliation.
Time is bounded by a polynomial in the length of the encoded input, not just the output.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Algorithm 1 and Theorem 2, https://doi.org/10.1007/s00285-021-01631-0; encoding chosen here. -/
theorem_wanted exists_polyTime_scenarioConstructor :
    ∃ build : List Bool → List Bool, IsPolyTime build ∧ (∀ w, ¬ IsLDTInput w → build w = []) ∧
      ∀ n m (G : SimpleGraph (Fin (n + 1))) (σ : Fin (n + 1) → Fin m), IsLDT G σ →
        IsScenarioCode G σ (build (coloredGraphCode G σ))

end Phylogenetics.LaterDivergence
