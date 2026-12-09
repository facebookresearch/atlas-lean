/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Epistemic.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.SetNotation

/-!
# Finite stages of the common-knowledge iteration

For an epistemic model $M$ with a finite enumeration $W$ of worlds and a finite
enumeration $G$ of agents, and a decidable set $S \subseteq W$, the operator
$E_G(X) = \{w \in W : \forall v \in W, w R_G v \implies v \in X\}$ and the stages $X_0 = S$,
$X_{k+1} = S \cap E_G(X_k)$, where $R_G$ is the union of the accessibility relations
of the members of $G$. The step is tested by scanning $W$ and $G$; the guard
$w \in S$ at every stage requires the starting world itself to lie in $S$.

For the mu-calculus body $p \land [R_G]X$, $p$ is interpreted by $S$ and the
approximants are indexed from the first application to $W$, which yields $S$.
-/

@[expose] public section

namespace Cslib.Logic.CommonKnowledgeStagesWanted

open Cslib.Epistemic (Model groupRel)

universe u v w

/-- The operator `E_G` and the finite stages `Xₖ` of the common-knowledge
iteration for an epistemic model `M`, a finite enumeration `W` of worlds, a
finite enumeration `G` of agents, and a set `S` of worlds: `E_G(X)` holds at
exactly the worlds `w ∈ W` all of whose `G`-successors in `W` lie in `X`,
`X₀ = S`, and `Xₖ₊₁ = S ∩ E_G(Xₖ)`. Both `E_G` and the stages preserve
decidability, so the step is computable by scanning `W` and `G`. -/
structure CommonKnowledgeStages (World : Type u) (Atom : Type v) (Agent : Type w)
    [DecidableEq World] [DecidableEq Agent]
    (M : Model World Atom Agent) (W : Finset World) (G : Finset Agent)
    (S : Set World) where
  /-- The operator `E_G`: worlds in `W` all of whose `G`-successors in `W` lie in `X`. -/
  every : Set World → Set World
  /-- The stages `Xₖ`, indexed by `k : ℕ`. -/
  stage : ℕ → Set World
  /-- `E_G(X)` holds exactly at the worlds `w ∈ W` with all `G`-successors in `W` in `X`,
  where `R_G` is the reused group step `groupRel`. -/
  every_mem : ∀ (X : Set World) (w : World),
    w ∈ every X ↔ w ∈ W ∧ ∀ v ∈ W, groupRel M ↑G w v → v ∈ X
  /-- `X₀ = S`, the first application of the body to `W`. -/
  stage_zero : stage 0 = S
  /-- `Xₖ₊₁ = S ∩ E_G(Xₖ)`; the intersection guards by `w ∈ S`. -/
  stage_succ : ∀ k, stage (k + 1) = S ∩ every (stage k)
  /-- `E_G` preserves decidability: the step scans `W` and `G`. -/
  every_decidable : ∀ (X : Set World) [DecidablePred (· ∈ X)],
    DecidablePred (· ∈ every X)
  /-- Each stage is decidable. -/
  stage_decidable : ∀ k, DecidablePred (· ∈ stage k)

/-- **Finite stages of the common-knowledge iteration.** Let $M$ be an epistemic model with an
enumerated finite set $W$ of worlds, let $G$ be an enumerated finite set of agents, possibly
empty, and let $S \subseteq W$ have decidable membership. Assume each accessibility relation $R_i$
for $i \in G$ is decidable. Write $w R_G v$ when some $i \in G$ has $w R_i v$ (the union of the
group relations). For a set $X$ of worlds, $E_G(X) = \{w \in W : \forall v \in W, w R_G v \implies
v \in X\}$; the stages, indexed by $k \in \mathbb{N}$, are $X_0 = S$ and $X_{k+1} = S \cap
E_G(X_k)$. The step tests the condition by scanning the worlds and the group, and the guard
$w \in S$ at every stage requires the starting world itself to belong to $S$, not just its
successors. For the mu-calculus body $p \land [R_G]X$, $p$ is interpreted by $S$ and the
approximants are indexed from the first application to $W$, which yields $S$. Decidable equality on
worlds and agents makes membership in the enumerations decidable. The enumeration $W$ is
exhaustive: every world of $M$ belongs to $W$.

Sources: R. Rendsvig, J. Symons and Y. Wang, *Epistemic Logic*, Stanford Encyclopedia of
Philosophy, substantive revision 1 December 2023, §3.2, “Notions of Group Knowledge”,
https://plato.stanford.edu/entries/logic-epistemic/; J. Bradfield and I. Walukiewicz,
“The mu-calculus and Model Checking”, *Handbook of Model Checking*, Springer, 2018, §2.1,
pp. 4–5, https://doi.org/10.1007/978-3-319-10575-8_26, author manuscript
https://www.labri.fr/perso/igw/Papers/igw-mu.pdf. -/
public def_wanted commonKnowledgeStages (World : Type u) (Atom : Type v) (Agent : Type w)
    [DecidableEq World] [DecidableEq Agent]
    (M : Model World Atom Agent) (W : Finset World) (G : Finset Agent)
    (S : Set World) [DecidablePred (· ∈ S)]
    (hW : ∀ w : World, w ∈ W) (hS : S ⊆ ↑W)
    (hrel : ∀ i ∈ G, DecidableRel (M.rel i)) :
    CommonKnowledgeStages World Atom Agent M W G S

end Cslib.Logic.CommonKnowledgeStagesWanted
