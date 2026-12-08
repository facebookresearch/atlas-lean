/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Goldberg's conjecture on overfull parameter
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import MathlibExt.Combinatorics.EndpointMapMultigraph
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GraphTheory.GoldbergConjectureWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OPG-2242`), CC BY 4.0. -/

/-!
# Goldberg–Seymour conjecture — proved statement (Chen–Jing–Zang)

Stable source identifiers: [OPG-2242] Goldberg's conjecture, Open Problem Garden,
node 2242, URL: http://www.openproblemgarden.org/op/goldbergs_conjecture.
Author: Goldberg, Mark K. Subject path: Graph Theory > Coloring > Edge coloring.

Clause list (each item is formalized in `GoldbergConjecture` below):
(C0) graph well-formedness: every edge of G has both endpoints in V —
  formalized as `∀ e ∈ E, end₁ e ∈ V ∧ end₂ e ∈ V`; looplessness:
  `∀ e ∈ E, end₁ e ≠ end₂ e` (standard loopless multigraph domain).
(C1) universal domain over every finite multigraph G with parallel edges allowed —
  formalized as types `α β`, vertex/edge Finsets `V E`, endpoint maps `end₁ end₂`.
(C2) subgraph quantifier `H ⊆ G` is ordinary, not necessarily induced —
  formalized as `VH ⊆ V`, `EH ⊆ E` with endpoint closure into `VH`.
(C3) cardinals `|V(H)|`, `|E(H)|` — formalized as `VH.card`, `EH.card`.
(C4) inner floor `⌊|V(H)| / 2⌋` — formalized as `VH.card / 2` (Nat division).
(C5) outer ceiling `⌈|E(H)| / ⌊|V(H)| / 2⌋⌉` — formalized as
  `(EH.card + (VH.card / 2) - 1) / (VH.card / 2)`; denominator `0` gives `0`,
  contributing nothing to the maximum.
(C6) overfull parameter `w(G)` is the maximum over `H` — formalized as an
  upper-bound hypothesis plus an attained-witness hypothesis with one shared `w`.
(C7) maximum degree `Δ(G)` — formalized via the canonical endpoint-map
  degree `EndpointMapMultigraph.degreeWithin end₁ end₂ E` (MathlibExt)
  plus `Δ = V.sup (degreeWithin …)`.
(C8) edge-chromatic number `χ'(G)` is the least `k` admitting a proper
  edge-coloring — formalized as existence of `c` plus minimality; proper means
  distinct edges sharing an endpoint receive distinct `Fin`-colors.
(C9) claim `χ'(G) ≤ max {Δ(G) + 1, w(G)}` with exact `+1` and `max` —
  formalized as `χ' ≤ max (Δ + 1) w`.

Context only, not formalized as separate claims: Vizing's bound for simple graphs,
the triangle-with-parallel-edges example, Seymour variant bounds, solved special
cases, and literature-triage notes. Mathlib grounding: source multigraph and
edge-chromatic concepts have no direct Mathlib counterpart; the closest
Mathlib-grounded encoding uses `Finset`, `Nat` division, `Fin`, and `Subtype`,
which permit parallel edges since distinct edges may share endpoints.
-/

/-- Goldberg's conjecture [OPG-2242]
(http://www.openproblemgarden.org/op/goldbergs_conjecture): every finite multigraph
`G` satisfies `χ'(G) ≤ max {Δ(G) + 1, w(G)}` with
`w(G) = max_{H ⊆ G} ⌈|E(H)| / ⌊|V(H)| / 2⌋⌉`. Encodes clauses (C0)–(C9) above;
`G` is encoded with `Finset`s and endpoint maps permitting parallel edges, with
`G`-well-formedness requiring edge endpoints to lie in `V`, and looplessness
`end₁ e ≠ end₂ e`. This is the Goldberg–Seymour conjecture, proved by
Chen, Jing, and Zang (arXiv:1901.10316). -/
def conjecture : Prop :=
  ∀ (α : Type) (β : Type) [DecidableEq α] [DecidableEq β],
    ∀ (V : Finset α) (E : Finset β) (end₁ end₂ : β → α),
      (∀ e ∈ E, end₁ e ∈ V ∧ end₂ e ∈ V) →
      (∀ e ∈ E, end₁ e ≠ end₂ e) →
        ∀ (Δ : ℕ), Δ = V.sup (EndpointMapMultigraph.degreeWithin end₁ end₂ E) →
          ∀ (w : ℕ),
            (∀ (VH : Finset α) (EH : Finset β), VH ⊆ V → EH ⊆ E →
              (∀ (e : β), e ∈ EH → end₁ e ∈ VH ∧ end₂ e ∈ VH) →
              (EH.card + (VH.card / 2) - 1) / (VH.card / 2) ≤ w) →
            (∃ (VH : Finset α) (EH : Finset β),
              VH ⊆ V ∧ EH ⊆ E ∧
              (∀ (e : β), e ∈ EH → end₁ e ∈ VH ∧ end₂ e ∈ VH) ∧
              (EH.card + (VH.card / 2) - 1) / (VH.card / 2) = w) →
            ∀ (χ' : ℕ),
              (∃ (c : { e : β // e ∈ E } → Fin χ'),
                ∀ (e₁ e₂ : { e : β // e ∈ E }), e₁.val ≠ e₂.val →
                  (∃ (v : α),
                    (end₁ e₁.val = v ∨ end₂ e₁.val = v) ∧
                    (end₁ e₂.val = v ∨ end₂ e₂.val = v)) →
                  c e₁ ≠ c e₂) →
              (∀ (k' : ℕ),
                (∃ (c : { e : β // e ∈ E } → Fin k'),
                  ∀ (e₁ e₂ : { e : β // e ∈ E }), e₁.val ≠ e₂.val →
                    (∃ (v : α),
                      (end₁ e₁.val = v ∨ end₂ e₁.val = v) ∧
                      (end₁ e₂.val = v ∨ end₂ e₂.val = v)) →
                    c e₁ ≠ c e₂) →
                χ' ≤ k') →
              χ' ≤ max (Δ + 1) w

-- Carried source audit `OPG-2242` (see the Moved/ record).

/--
Resolved true: Chen-Jing-Zang prove chi'(G) <= max{Delta+1, ceil Gamma(G)}, Gamma = max
2|E(U)|/(|U|-1) over odd U, |U|>=3, for every (loopless) multigraph; published J. Comb. Optim.
50 (2025). The OPG overfull w(G) agrees: odd |V(H)|=2s+1 gives |E(H)|/s = 2|E(H)|/(|V(H)|-1),
maximized by induced U; even or 2-vertex H give <= Delta; |V(H)|<=1 gives 0 in Lean's Nat
ceiling. So max{Delta+1,w} = max{Delta+1, ceil Gamma}. Lean ceiling (a+b-1)/b is exact for b>=1;
degreeWithin counts incidences; chi' is the least proper coloring size. Polarity holds. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: G. Chen, G. Jing, W. Zang, Proof of the Goldberg-Seymour Conjecture on Edge-Colorings of
Multigraphs, arXiv:1901.10316v2, https://arxiv.org/abs/1901.10316; J. Comb. Optim. 50 (2025),
no. 3 (RePEc listing), https://doi.org/10.1007/s10878-025-01348-6; Open Problem Garden,
Goldberg's conjecture, https://www.openproblemgarden.org/op/goldbergs_conjecture. Moved from
`OpenConjectures/GraphTheory/GoldbergConjecture`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GraphTheory.GoldbergConjectureWanted
