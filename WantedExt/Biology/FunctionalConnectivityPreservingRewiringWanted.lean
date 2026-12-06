/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card

/-! # Functional-connectivity-preserving rewiring via bipartite networks

Signed edges are triples `(source, target, sign)`, with `true` for positive and `false`
for negative. Finsets exclude duplicate triples while allowing both signs at the same
ordered endpoints, including self-edges. Bipartite edges are ordered pairs of original
labels: the first and second coordinates belong to separate source and target copies,
even when their labels agree. Each side's node set is its endpoint support.
-/

@[expose] public section

namespace WantedExt.Biology.FunctionalConnectivityPreservingRewiringWanted

/-- The edge set of the bipartite component for the chosen sign $\ast$ (`true` for $+$, `false`
for $-$): $E^\ast = \{(a, b) : (a, b, \ast) \in E\}$. -/
def bipartiteComponent {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) (sign : Bool) : Finset (α × α) :=
  (edges.filter fun e => e.2.2 = sign).image fun e => (e.1, e.2.1)

/-- A bipartite rewiring of an edge set $E$ is an edge set $E' \ne E$ with the same
source support $\{a : (a, b) \in E'\} = \{a : (a, b) \in E\}$ and the same target support
$\{b : (a, b) \in E'\} = \{b : (a, b) \in E\}$, such that every vertex $v$ has
$|\{(v, b) \in E'\}| = |\{(v, b) \in E\}|$ and $|\{(a, v) \in E'\}| = |\{(a, v) \in E\}|$. -/
def IsBipartiteRewiring {α : Type*} [DecidableEq α]
    (edges rewired : Finset (α × α)) : Prop :=
  rewired.image Prod.fst = edges.image Prod.fst ∧
    rewired.image Prod.snd = edges.image Prod.snd ∧
    (∀ v : α, (rewired.filter fun e => e.1 = v).card =
      (edges.filter fun e => e.1 = v).card) ∧
    (∀ v : α, (rewired.filter fun e => e.2 = v).card =
      (edges.filter fun e => e.2 = v).card) ∧
    rewired ≠ edges

/-- Undo the role relabelling by taking the union of both components' endpoint supports: for
edge sets $E_1, E_2$, the nodes
$\{a : (a, b) \in E_1 \cup E_2\} \cup \{b : (a, b) \in E_1 \cup E_2\}$. -/
def reconstructedNodes {α : Type*} [DecidableEq α]
    (positive negative : Finset (α × α)) : Finset α :=
  positive.image Prod.fst ∪ negative.image Prod.fst ∪
    positive.image Prod.snd ∪ negative.image Prod.snd

/-- Reconstruct signed edges from the positive and negative bipartite components: for edge sets
$E_1, E_2$, the edges $\{(a, b, +) : (a, b) \in E_1\} \cup \{(a, b, -) : (a, b) \in E_2\}$. -/
def reconstructedEdges {α : Type*} [DecidableEq α]
    (positive negative : Finset (α × α)) : Finset (α × α × Bool) :=
  (positive.image fun e => (e.1, e.2, true)) ∪
    (negative.image fun e => (e.1, e.2, false))

/-- Cardinality of the incoming star of a vertex for the chosen sign: $|\{(a, v, \ast) \in E\}|$. -/
def signedInDegree {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) (v : α) (sign : Bool) : ℕ :=
  (edges.filter fun e => e.2.1 = v ∧ e.2.2 = sign).card

/-- Cardinality of the outgoing star of a vertex for the chosen sign: $|\{(v, b, \ast) \in E\}|$. -/
def signedOutDegree {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) (v : α) (sign : Bool) : ℕ :=
  (edges.filter fun e => e.1 = v ∧ e.2.2 = sign).card

/-- **Functional-connectivity-preserving rewiring, Proposition 1.**
For a finite directed signed network with no isolated nodes, independently rewiring
the positive and negative bipartite components preserves the original node set,
the total number of edges, and every vertex's four signed degrees, while changing
the signed edge set. The reconstructed edges have endpoints in the reconstructed
node set, so the result is an F-rewiring of the original network.
The finite interaction-network setting is explicit through `Finset` node and edge sets.

Source: F. Iorio, M. Bernardo-Faura, A. Gobbi, T. Cokelaer, G. Jurman and
J. Saez-Rodriguez, "Efficient randomization of biological networks while preserving
functional characterization of individual nodes", BMC Bioinformatics 17 (2016), 542,
Methods, Preliminary notations and reduction proof, Proposition 1,
https://doi.org/10.1186/s12859-016-1402-1. -/
public theorem_wanted reconstruction_isFRewiring {α : Type*} [DecidableEq α]
    (nodes : Finset α) (edges : Finset (α × α × Bool))
    (h_endpoints : ∀ e ∈ edges, e.1 ∈ nodes ∧ e.2.1 ∈ nodes)
    (h_no_isolated : ∀ v ∈ nodes, ∃ e ∈ edges, e.1 = v ∨ e.2.1 = v)
    (positive negative : Finset (α × α))
    (h_positive : IsBipartiteRewiring (bipartiteComponent edges true) positive)
    (h_negative : IsBipartiteRewiring (bipartiteComponent edges false) negative) :
    reconstructedNodes positive negative = nodes ∧
      (∀ e ∈ reconstructedEdges positive negative,
        e.1 ∈ reconstructedNodes positive negative ∧
          e.2.1 ∈ reconstructedNodes positive negative) ∧
      (reconstructedEdges positive negative).card = edges.card ∧
      reconstructedEdges positive negative ≠ edges ∧
      (∀ v ∈ nodes, ∀ sign : Bool,
        signedInDegree (reconstructedEdges positive negative) v sign =
            signedInDegree edges v sign ∧
          signedOutDegree (reconstructedEdges positive negative) v sign =
            signedOutDegree edges v sign)

end WantedExt.Biology.FunctionalConnectivityPreservingRewiringWanted
