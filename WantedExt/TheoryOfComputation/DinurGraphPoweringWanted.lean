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

/-- **Constraint graph.** A `d`-regular constraint multigraph on `V` with alphabet `S`: a rotation
map `graph` with ports `Fin d`, and for each port `e` a relation `constraint e a b` between the
labels `a` of `e.1` and `b` of `(graph.rot e).1`, with
`constraint e a b ↔ constraint (graph.rot e) b a`. -/
structure ConstraintGraph (V : Type*) (d : ℕ) (S : Type*) where
  graph : RotationMap V (Fin d)
  constraint : V × Fin d → S → S → Prop
  constraint_reverse : ∀ (e : V × Fin d) (a b : S),
    constraint e a b ↔ constraint (graph.rot e) b a

/-- **Endpoint of a port walk.** `walkEnd G t u w` is the vertex reached from `u` by following the
outgoing ports `w 0, …, w (t - 1)`: `walkEnd G 0 u w = u` and
`walkEnd G (t + 1) u w = walkEnd G t (G.graph.rot (u, w 0)).1 (fun i => w i.succ)`. -/
def walkEnd {V S : Type*} {d : ℕ} (G : ConstraintGraph V d S) :
    (t : ℕ) → V → (Fin t → Fin d) → V
  | 0, u, _ => u
  | t + 1, u, w => walkEnd G t (G.graph.rot (u, w 0)).1 (fun i => w i.succ)

/-- **Walk neighborhood.** `inNeighborhood G r u x` holds when a port walk of exactly `r` steps
from `u` ends at `x`: `∃ w : Fin r → Fin d, walkEnd G r u w = x`. -/
def inNeighborhood {V S : Type*} {d : ℕ} (G : ConstraintGraph V d S)
    (r : ℕ) (u x : V) : Prop :=
  ∃ w : Fin r → Fin d, walkEnd G r u w = x

/-- **Powered alphabet.** A label of the powered graph `G^t` is a map
`(Fin ((t + 1) / 2) → Fin d) → S`, with one coordinate in `S` for each port walk of
`⌈t/2⌉ = (t + 1) / 2` steps. -/
abbrev PoweredAlphabet (d t : ℕ) (S : Type*) :=
  (Fin ((t + 1) / 2) → Fin d) → S

/-- **Powered constraint.** With `r = (t + 1) / 2`, labels `a` at `u` and `b` at `v` satisfy the
powered constraint when some assignment `f : V → S` agrees with both,
`f (walkEnd G r u w) = a w` and `f (walkEnd G r v w) = b w` for every port walk `w`, and satisfies
`G.constraint e (f e.1) (f (G.graph.rot e).1)` for every port `e` with
`inNeighborhood G r u e.1` and `inNeighborhood G r v (G.graph.rot e).1`, that is, every constraint
of `G` between the two neighborhoods. -/
def poweredConstraint {V S : Type*} {d : ℕ} (G : ConstraintGraph V d S)
    (t : ℕ) (u v : V) (a b : PoweredAlphabet d t S) : Prop :=
  ∃ f : V → S,
    (∀ w, f (walkEnd G ((t + 1) / 2) u w) = a w) ∧
    (∀ w, f (walkEnd G ((t + 1) / 2) v w) = b w) ∧
    ∀ e : V × Fin d,
      inNeighborhood G ((t + 1) / 2) u e.1 →
      inNeighborhood G ((t + 1) / 2) v (G.graph.rot e).1 →
      G.constraint e (f e.1) (f (G.graph.rot e).1)

open Classical in
/-- **Minimum violation fraction.** For a relation `sat : A → E → Prop` with `E` finite, the
infimum over `a : A` of `#{e | ¬ sat a e} / #E`. -/
noncomputable def minimumViolationFraction {A E : Type*} [Fintype E]
    (sat : A → E → Prop) : ℝ :=
  sInf (Set.range fun a : A =>
    ((Finset.univ.filter fun e : E => ¬ sat a e).card : ℝ) / Fintype.card E)

/-- **Unsatisfiability of a constraint graph.** `unsat G` is the infimum over assignments
`a : V → S` of `#{e : V × Fin d | ¬ G.constraint e (a e.1) (a (G.graph.rot e).1)} / (#V * d)`,
the fraction of violated constraints over all ports. -/
noncomputable def unsat {V S : Type*} [Fintype V] {d : ℕ}
    (G : ConstraintGraph V d S) : ℝ :=
  minimumViolationFraction fun (a : V → S) (e : V × Fin d) =>
    G.constraint e (a e.1) (a (G.graph.rot e).1)

/-- **Unsatisfiability of the powered graph.** `poweredUnsat G t` is the infimum over labelings
`a : V → PoweredAlphabet d t S` of the fraction of pairs `(u, w)`, with `w : Fin t → Fin d` a
`t`-step port walk from `u`, for which
`poweredConstraint G t u (walkEnd G t u w) (a u) (a (walkEnd G t u w))` fails; there are
`#V * d ^ t` such pairs, one for each edge of `G^t`. -/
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
reaching the same vertex agree, and the powered constraint checks the constraints of `G` between
the two neighborhoods. The spectral hypothesis acts on the orthogonal complement of the
constants, with no normalization by `d`.

Source: I. Dinur, "The PCP theorem by gap amplification", Journal of the ACM 54(3), 2007,
Section 1.2 (definition of graph powering) and Lemma 1.6; Proposition 2.5 there supplies the
random-walk estimate used in the proof. Preprint: ECCC TR05-046,
https://eccc.weizmann.ac.il/report/2005/046/ -/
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
