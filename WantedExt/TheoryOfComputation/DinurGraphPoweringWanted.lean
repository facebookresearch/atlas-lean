/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.RotationMap

@[expose] public section

set_option autoImplicit false

namespace DinurGraphPowering

open MathlibExt.Combinatorics

/-- A regular constraint multigraph, with the same relation on the two orientations of an edge.
Degree and adjacency multiplicity use the port convention of `RotationMap`. -/
structure ConstraintGraph (V : Type*) (d : ℕ) (S : Type*) where
  graph : RotationMap V (Fin d)
  constraint : V × Fin d → S → S → Prop
  constraint_reverse : ∀ (e : V × Fin d) (a b : S),
    constraint e a b ↔ constraint (graph.rot e) b a

/-- Endpoint of a walk specified by its successive outgoing ports; parallel edges retain their
identities, even when the vertex sequence is the same. -/
def walkEnd {V S : Type*} {d : ℕ} (G : ConstraintGraph V d S) :
    (t : ℕ) → V → (Fin t → Fin d) → V
  | 0, u, _ => u
  | t + 1, u, w => walkEnd G t (G.graph.rot (u, w 0)).1 (fun i => w i.succ)

/-- Vertices reachable by walks of exactly `r` steps. Self-loops make this the radius-`r` ball. -/
def inNeighborhood {V S : Type*} {d : ℕ} (G : ConstraintGraph V d S)
    (r : ℕ) (u x : V) : Prop :=
  ∃ w : Fin r → Fin d, walkEnd G r u w = x

/-- Local labels have one coordinate per radius-`⌈t/2⌉` walk, hence `d ^ ⌈t/2⌉` coordinates.
Repeated endpoints must receive the same label whenever a powered constraint is satisfied. -/
abbrev PoweredAlphabet (d t : ℕ) (S : Type*) :=
  (Fin ((t + 1) / 2) → Fin d) → S

/-- A powered constraint requires a common assignment agreeing with both local labels and
satisfying every original edge in the union of the two neighborhoods. The common assignment enforces
consistency both on overlaps and on repeated endpoints within either local label. -/
def poweredConstraint {V S : Type*} {d : ℕ} (G : ConstraintGraph V d S)
    (t : ℕ) (u v : V) (a b : PoweredAlphabet d t S) : Prop :=
  ∃ f : V → S,
    (∀ w, f (walkEnd G ((t + 1) / 2) u w) = a w) ∧
    (∀ w, f (walkEnd G ((t + 1) / 2) v w) = b w) ∧
    ∀ e : V × Fin d,
      (inNeighborhood G ((t + 1) / 2) u e.1 ∨
        inNeighborhood G ((t + 1) / 2) v e.1) →
      (inNeighborhood G ((t + 1) / 2) u (G.graph.rot e).1 ∨
        inNeighborhood G ((t + 1) / 2) v (G.graph.rot e).1) →
      G.constraint e (f e.1) (f (G.graph.rot e).1)

open Classical in
/-- Least fraction of violated edge occurrences. For finite nonempty assignment and edge types,
the infimum is a minimum. -/
noncomputable def minimumViolationFraction {A E : Type*} [Fintype E]
    (sat : A → E → Prop) : ℝ :=
  sInf (Set.range fun a : A =>
    ((Finset.univ.filter fun e : E => ¬ sat a e).card : ℝ) / Fintype.card E)

/-- Unsatisfiability, sampling a uniformly random vertex and outgoing port. Both orientations
carry the same constraint; adjacency multiplicities, including loop ports, are retained. -/
noncomputable def unsat {V S : Type*} [Fintype V] {d : ℕ}
    (G : ConstraintGraph V d S) : ℝ :=
  minimumViolationFraction fun (a : V → S) (e : V × Fin d) =>
    G.constraint e (a e.1) (a (G.graph.rot e).1)

/-- Unsatisfiability of the powered graph. Its vertices remain `V`; an edge occurrence is a
starting vertex and a `t`-step port walk, with endpoint `walkEnd G t e.1 e.2`. -/
noncomputable def poweredUnsat {V S : Type*} [Fintype V] {d : ℕ}
    (G : ConstraintGraph V d S) (t : ℕ) : ℝ :=
  minimumViolationFraction
    fun (a : V → PoweredAlphabet d t S) (e : V × (Fin t → Fin d)) =>
      poweredConstraint G t e.1 (walkEnd G t e.1 e.2)
        (a e.1) (a (walkEnd G t e.1 e.2))

/-- **Dinur's graph-powering amplification lemma.** For fixed degree `d`, alphabet size `q`, and
unnormalized adjacency spectral bound `0 < lam < d`, a positive constant `β₂`, depending only on
these parameters, satisfies
`UNSAT(G^t) ≥ β₂ * sqrt(t) * min(UNSAT(G), 1/t)` for every positive integer `t` and every
`d`-regular constraint graph with a self-loop at each vertex and spectral bound at most `lam`.

Vertex and alphabet types are finite and nonempty, making the least violation fractions genuine
minima. Edges and walks use the reversible port convention of `RotationMap`: each outgoing port
contributes once to adjacency and to the uniform constraint measure. Powered labels have exactly
`d ^ ⌈t/2⌉` coordinates, indexed by walks; satisfying constraints requires that coordinates
reaching the same vertex agree. The spectral hypothesis acts on the orthogonal complement of the
constants, with no normalization by `d`.

Source: I. Dinur, "The PCP theorem by gap amplification", Journal of the ACM 54(3), 2007;
ECCC TR05-046, Section 1.2, definition of graph powering and Lemma 1.6; Proposition 2.5 supplies
the random-walk estimate used in the proof. https://eccc.weizmann.ac.il/report/2005/046/ -/
theorem_wanted dinur_graph_powering (d q : ℕ) (lam : ℝ) (hlam : 0 < lam) (hlamd : lam < d) :
    ∃ β₂ : ℝ, 0 < β₂ ∧
      ∀ (t : ℕ), 1 ≤ t →
        ∀ (V S : Type) [Fintype V] [Nonempty V] [DecidableEq V]
          [Fintype S] [Nonempty S],
          Fintype.card S = q →
          ∀ G : ConstraintGraph V d S,
            (∀ v : V, ∃ i : Fin d, (G.graph.rot (v, i)).1 = v) →
            MathlibExt.Combinatorics.SpectralExpander.IsSpectralBound G.graph.adjMatrix lam →
            β₂ * Real.sqrt (t : ℝ) * min (unsat G) (1 / (t : ℝ)) ≤ poweredUnsat G t

end DinurGraphPowering
