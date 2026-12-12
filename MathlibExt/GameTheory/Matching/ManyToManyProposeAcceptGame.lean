/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ManyToMany

/-!
# The propose-and-accept game for many-to-many matching

The two-stage game `Γ(P)` of Echenique and Oviedo, for the markets and matchings of `ManyToMany`:
the firms propose sets of workers, then the workers, having seen every firm's proposal, propose
sets of firms, and a worker and a firm are matched when each proposed the other.

## Main definitions

* `Market.IsProposeAcceptEquilibrium`: a strategy profile of `Γ(P)` is a subgame-perfect Nash
  equilibrium.

## Implementation notes

* A firm's strategy is a proposal `η f : Finset W`, and a worker's strategy is a map `ξ w` from the
  profiles of the firms' proposals to proposals `Finset F`.
* The outcome is the helper `proposeAcceptOutcome η ξ`, the matching in which `w` and `f` are
  matched exactly when `w ∈ η f` and `f ∈ ξ w η`.
* `MathlibExt.GameTheory.ExtensiveFormGame.IsSubgamePerfect`, for games with information sets,
  needs finitely many actions at each information set and real payoffs; here `W` and `F` are
  arbitrary types and agents rank sets of partners by strict orders, so the definition states the
  source's two conditions.
* Public helper: `proposeAcceptOutcome`.

## References

* F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
  Theoretical Economics 1 (2006), 233–273 (the published version, open access, the version read).
-/

@[expose] public section

set_option autoImplicit false

open Finset MathlibExt.Order

namespace MathlibExt.GameTheory.ManyToManyMatching

variable {W F : Type*} [DecidableEq W] [DecidableEq F]

-- Helper: the outcome of the propose-and-accept game for the firms' proposals `η` and the
-- workers' strategies `ξ`, the matching in which `w` and `f` are matched exactly when `w ∈ η f`
-- and `f ∈ ξ w η`.
@[nolint docBlame]
def proposeAcceptOutcome (η : F → Finset W) (ξ : W → (F → Finset W) → Finset F) :
    Matching W F where
  workers f := (η f).filter fun w => f ∈ ξ w η
  firms w := (ξ w η).filter fun f => w ∈ η f
  mem_firms_iff w f := by
    simp only [mem_filter]
    exact and_comm

/-- **The propose-and-accept game for many-to-many matching.** In a many-to-many matching market
with workers $W$, firms $F$ and strict preferences $P$, where $A \mathrel{P(s)} B$ says that agent
$s$ prefers the set of partners $A$ to $B$, and $A \mathrel{R(s)} B$ that $A = B$ or
$A \mathrel{P(s)} B$, the game $\Gamma(P)$ has two stages of complete information. First every firm
$f$ simultaneously proposes a finite set $\eta_f \subseteq W$ of workers. Then, after observing the
profile $\eta = (\eta_f)_{f \in F}$, every worker $w$ simultaneously proposes a finite set
$\xi_w(\eta) \subseteq F$ of firms. The outcome is the matching in which $w$ and $f$ are matched
exactly when $w \in \eta_f$ and $f \in \xi_w(\eta)$: the partners of $w$ are
$\xi_w(\eta) \cap \{f : w \in \eta_f\}$, and those of $f$ are
$\eta_f \cap \{w : f \in \xi_w(\eta)\}$. A strategy of a firm is a proposal, a strategy of a worker
gives a proposal for every profile $\eta$, and agents rank outcomes by their own sets of partners. A
strategy profile $(\eta^*, \xi^*)$ is a subgame-perfect Nash equilibrium of $\Gamma(P)$ if:

* at every profile $\eta$, every worker $w$ has
  $\xi^*_w(\eta) \cap \{f : w \in \eta_f\} \mathrel{R(w)} A$ for every finite set $A$ of firms that
  proposed to $w$; and
* every firm $f$ weakly prefers, under $R(f)$, its partners
  $\eta^*_f \cap \{w : f \in \xi^*_w(\eta^*)\}$ to its partners
  $A \cap \{w : f \in \xi^*_w(A, \eta^*_{-f})\}$ at the profile $(A, \eta^*_{-f})$, in which $f$
  proposes $A$ and every other firm $g$ proposes $\eta^*_g$, for every finite set $A \subseteq W$.

Source: introduced here, for the game $\Gamma(P)$ and its subgame-perfect Nash equilibria of F.
Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*, Theoretical
Economics 1 (2006), 233–273, Section 7 on pp. 248–249 (the published version, open access, the
version read), which are stated there for finite sets of workers and firms with strict preferences
over sets of partners. -/
def Market.IsProposeAcceptEquilibrium (m : Market W F) (η : F → Finset W)
    (ξ : W → (F → Finset W) → Finset F) : Prop :=
  (∀ (ν : F → Finset W) (w : W) (A : Finset F), (∀ f ∈ A, w ∈ ν f) →
      (proposeAcceptOutcome ν ξ).firms w = A ∨
        (m.prefW w).lt ((proposeAcceptOutcome ν ξ).firms w) A) ∧
    ∀ (f : F) (A : Finset W),
      (proposeAcceptOutcome η ξ).workers f =
          (proposeAcceptOutcome (Function.update η f A) ξ).workers f ∨
        (m.prefF f).lt ((proposeAcceptOutcome η ξ).workers f)
          ((proposeAcceptOutcome (Function.update η f A) ξ).workers f)

end MathlibExt.GameTheory.ManyToManyMatching
