/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic

/-! # Dynamic bargaining and repeated games with public monitoring

Rubinstein's alternating-offers theorem and the Abreu–Pearce–Stacchetti self-generation
characterization of pure-strategy perfect public equilibrium payoffs.
-/

set_option autoImplicit false

namespace WantedExt.Economics.DynamicBargainingRepeatedMonitoringWanted

/-! ## Alternating-offers bargaining -/

-- Offer path: histories list the rejected offers, newest first; an offer x is player 1's share
-- of the partition (x, 1 - x), and player 1 proposes at histories of even length. From the
-- history h, offers follow the offer rule o as long as they are rejected.
private def offerPath (o : List ℝ → ℝ) (h : List ℝ) : ℕ → List ℝ
  | 0 => h
  | s + 1 => o (offerPath o h s) :: offerPath o h s

-- The play from h reaches its first acceptance at step s.
private def AcceptsFirstAt (o : List ℝ → ℝ) (a : List ℝ → ℝ → Prop) (h : List ℝ) (s : ℕ) :
    Prop :=
  a (offerPath o h s) (o (offerPath o h s)) ∧
    ∀ r < s, ¬ a (offerPath o h r) (o (offerPath o h r))

open Classical in
-- Payoffs from the proposal node h: agreement on x in period t pays the discounted shares,
-- perpetual disagreement pays zero to both players.
private noncomputable def proposalPayoff (δ1 δ2 : ℝ) (o : List ℝ → ℝ)
    (a : List ℝ → ℝ → Prop) (h : List ℝ) : ℝ × ℝ :=
  (∑' s, if AcceptsFirstAt o a h s then δ1 ^ (h.length + s) * o (offerPath o h s) else 0,
    ∑' s, if AcceptsFirstAt o a h s then
      δ2 ^ (h.length + s) * (1 - o (offerPath o h s)) else 0)

open Classical in
-- Payoffs from the response node (h, x).
private noncomputable def responsePayoff (δ1 δ2 : ℝ) (o : List ℝ → ℝ)
    (a : List ℝ → ℝ → Prop) (h : List ℝ) (x : ℝ) : ℝ × ℝ :=
  if a h x then (δ1 ^ h.length * x, δ2 ^ h.length * (1 - x))
  else proposalPayoff δ1 δ2 o a (x :: h)

open Classical in
-- Player 1 switches to (o', a'): she proposes at even-length histories and responds at
-- odd-length ones.
private noncomputable def deviate1 (o : List ℝ → ℝ) (a : List ℝ → ℝ → Prop)
    (o' : List ℝ → ℝ) (a' : List ℝ → ℝ → Prop) :
    (List ℝ → ℝ) × (List ℝ → ℝ → Prop) :=
  (fun h => if Even h.length then o' h else o h,
    fun h x => if Even h.length then a h x else a' h x)

open Classical in
-- Player 2 switches to (o', a'): she proposes at odd-length histories and responds at
-- even-length ones.
private noncomputable def deviate2 (o : List ℝ → ℝ) (a : List ℝ → ℝ → Prop)
    (o' : List ℝ → ℝ) (a' : List ℝ → ℝ → Prop) :
    (List ℝ → ℝ) × (List ℝ → ℝ → Prop) :=
  (fun h => if Even h.length then o h else o' h,
    fun h x => if Even h.length then a' h x else a h x)

-- Every offer is a partition share in the unit interval.
private def ValidOffers (o : List ℝ → ℝ) : Prop :=
  ∀ h, 0 ≤ o h ∧ o h ≤ 1

-- Subgame-perfect equilibrium: at every proposal node and every response node, no player gains
-- by switching her part of the profile to any other profile with valid offers.
private def IsSPE (δ1 δ2 : ℝ) (o : List ℝ → ℝ) (a : List ℝ → ℝ → Prop) : Prop :=
  ValidOffers o ∧ ∀ o' a', ValidOffers o' →
    (∀ h, (proposalPayoff δ1 δ2 (deviate1 o a o' a').1 (deviate1 o a o' a').2 h).1 ≤
      (proposalPayoff δ1 δ2 o a h).1) ∧
    (∀ h x, x ∈ Set.Icc (0 : ℝ) 1 →
      (responsePayoff δ1 δ2 (deviate1 o a o' a').1 (deviate1 o a o' a').2 h x).1 ≤
        (responsePayoff δ1 δ2 o a h x).1) ∧
    (∀ h, (proposalPayoff δ1 δ2 (deviate2 o a o' a').1 (deviate2 o a o' a').2 h).2 ≤
      (proposalPayoff δ1 δ2 o a h).2) ∧
    (∀ h x, x ∈ Set.Icc (0 : ℝ) 1 →
      (responsePayoff δ1 δ2 (deviate2 o a o' a').1 (deviate2 o a o' a').2 h x).2 ≤
        (responsePayoff δ1 δ2 o a h x).2)

-- Player 1's equilibrium share (1 - δ2) / (1 - δ1 δ2).
private noncomputable def rubX (δ1 δ2 : ℝ) : ℝ :=
  (1 - δ2) / (1 - δ1 * δ2)

-- Player 2's equilibrium share when she proposes, (1 - δ1) / (1 - δ1 δ2).
private noncomputable def rubY (δ1 δ2 : ℝ) : ℝ :=
  (1 - δ1) / (1 - δ1 * δ2)

open Classical in
-- Stationary offers: player 1 offers player 1 the share rubX, player 2 offers player 1 the
-- share 1 - rubY.
private noncomputable def rubOffer (δ1 δ2 : ℝ) : List ℝ → ℝ :=
  fun h => if Even h.length then rubX δ1 δ2 else 1 - rubY δ1 δ2

-- Stationary responses: player 2 accepts exactly when player 1's share is at most rubX,
-- player 1 accepts exactly when her share is at least 1 - rubY.
private def rubAccept (δ1 δ2 : ℝ) : List ℝ → ℝ → Prop :=
  fun h x => (Even h.length ∧ x ≤ rubX δ1 δ2) ∨ (¬ Even h.length ∧ 1 - rubY δ1 δ2 ≤ x)

/-- **Rubinstein's alternating-offers bargaining theorem.**

Two players divide a surplus of size one and have discount factors $\delta_1,\delta_2$ with
$0<\delta_1<1$ and $0<\delta_2<1$. An offer is a real number $x$, standing for the partition
$(x,1-x)$ that gives player 1 the share $x$. A history is a finite sequence of rejected offers;
after a history of length $t$ (period $t$) player 1 proposes if $t$ is even and player 2 if $t$
is odd, and the other player accepts or rejects. A strategy profile consists of an offer rule,
giving an offer after every history, and an acceptance rule, saying after every history $h$ and
offer $x$ whether the responder accepts. From a history, offers are made by the offer rule for as
long as they are rejected; agreement on $x$ in period $t$ gives the payoffs $\delta_1^t x$ and
$\delta_2^t(1-x)$, and perpetual disagreement gives both players $0$. A proposal node is a
history, and a response node is a history together with an offer on the table. A strategy profile
is a subgame-perfect equilibrium if all its offers lie in $[0,1]$ and, for every alternative
strategy profile whose offers lie in $[0,1]$, no player raises her payoff, at any proposal node
or at any response node whose offer lies in $[0,1]$, by replacing her own part of the profile
(her offers after the histories at which she proposes and her responses after the histories at
which she responds) by the corresponding part of the alternative profile. Put
$$x^*=\frac{1-\delta_2}{1-\delta_1\delta_2},\qquad y^*=\frac{1-\delta_1}{1-\delta_1\delta_2}.$$

Rubinstein (1982, Section 5, Proposition 1 and its proof, pp. 104–105, and Theorem, p. 106;
Section 6, Conclusion 2, p. 108; and the remark on p. 107) shows that the stationary strategies of
item 1 form a perfect equilibrium, that the partition $(x^*,1-x^*)$ is the unique
perfect-equilibrium partition, and that agreement is reached in the first period. Osborne and
Rubinstein (1994, Section 7.3, Proposition 122.1; not read; unverified) state that the
subgame-perfect equilibrium strategies themselves are unique; that clause, item 2, rests on this
unread source alone and is an open target, not an established result.

The statement to prove here:

1. (Equilibrium.) The stationary profile is a subgame-perfect equilibrium: after every history
   player 1 proposes the partition $(x^*,1-x^*)$ and player 2 proposes $(1-y^*,y^*)$; player 2
   accepts an offer $x$ exactly when $x\le x^*$, and player 1 accepts an offer $x$ exactly when
   $x\ge 1-y^*$.
2. (Uniqueness.) In every subgame-perfect equilibrium, after every history all of whose offers
   lie in $[0,1]$, the offer coincides with that of the stationary profile, and the response to
   every offer in $[0,1]$ coincides with that of the stationary profile.
3. (Immediate agreement.) Under the stationary profile the first offer $x^*$ is accepted at
   once, and the payoffs from the start of the game are $(x^*,1-x^*)$.

Sources: Ariel Rubinstein, *Perfect Equilibrium in a Bargaining Model*, *Econometrica*
50(1):97–109, 1982, https://doi.org/10.2307/1912531, Section 5, Proposition 1 and its proof,
pp. 104–105 (the stationary strategies form a perfect equilibrium), Section 5, Theorem, p. 106,
Section 6, Conclusion 2, p. 108 (the perfect-equilibrium partition is unique), and the remark on
p. 107 (agreement in the first period); Rubinstein states uniqueness of the equilibrium
partition, not of the strategies. Martin J. Osborne and Ariel Rubinstein, *A Course in Game
Theory*, MIT Press, 1994, ISBN 978-0-262-65040-3, Section 7.3, Proposition 122.1 (uniqueness of
the subgame-perfect equilibrium strategies) (not read; unverified).
-/
public theorem_wanted rubinstein_alternating_offers (δ1 δ2 : ℝ) :
    0 < δ1 → δ1 < 1 → 0 < δ2 → δ2 < 1 →
    IsSPE δ1 δ2 (rubOffer δ1 δ2) (rubAccept δ1 δ2) ∧
    (∀ o a, IsSPE δ1 δ2 o a → ∀ h : List ℝ, (∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) →
      o h = rubOffer δ1 δ2 h ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, (a h x ↔ rubAccept δ1 δ2 h x)) ∧
    rubAccept δ1 δ2 [] (rubOffer δ1 δ2 []) ∧
    proposalPayoff δ1 δ2 (rubOffer δ1 δ2) (rubAccept δ1 δ2) [] =
      (rubX δ1 δ2, 1 - rubX δ1 δ2)

/-! ## Repeated games with imperfect public monitoring -/

-- Stage game with public monitoring: finite players with finite action sets, a public signal
-- in a finite set drawn with probability rho given the action profile, and stage payoffs g.
private structure PublicMonitoringGame (N : Type*) (Act : N → Type*) (Y : Type*)
    [Fintype Y] where
  -- The signal distribution.
  ρ : (∀ i, Act i) → Y → ℝ
  ρ_nonneg : ∀ a y, 0 ≤ ρ a y
  ρ_sum : ∀ a, ∑ y, ρ a y = 1
  -- The stage payoffs.
  g : (∀ i, Act i) → N → ℝ

namespace PublicMonitoringGame

variable {N : Type*} [Fintype N] [DecidableEq N] {Act : N → Type*} [∀ i, Fintype (Act i)]
  {Y : Type*} [Fintype Y]

-- Expected stage payoff t periods after the public history h (newest signal first) under the
-- pure public strategy profile σ.
private noncomputable def expStage (G : PublicMonitoringGame N Act Y)
    (σ : List Y → ∀ i, Act i) : ℕ → List Y → N → ℝ
  | 0, h => G.g (σ h)
  | t + 1, h => fun i => ∑ y, G.ρ (σ h) y * expStage G σ t (y :: h) i

-- Normalized discounted continuation payoff after h.
private noncomputable def value (G : PublicMonitoringGame N Act Y) (δ : ℝ)
    (σ : List Y → ∀ i, Act i) (h : List Y) : N → ℝ :=
  fun i => (1 - δ) * ∑' t, δ ^ t * G.expStage σ t h i

-- Pure-strategy perfect public equilibrium: after every public history no player gains by
-- switching to another public strategy.
private def IsPPE (G : PublicMonitoringGame N Act Y) (δ : ℝ) (σ : List Y → ∀ i, Act i) :
    Prop :=
  ∀ (h : List Y) (i : N) (τ : List Y → Act i),
    G.value δ (fun h' => Function.update (σ h') i (τ h')) h i ≤ G.value δ σ h i

-- The set of pure-strategy perfect public equilibrium payoff vectors.
private def purePPEPayoffs (G : PublicMonitoringGame N Act Y) (δ : ℝ) : Set (N → ℝ) :=
  {v | ∃ σ, G.IsPPE δ σ ∧ G.value δ σ [] = v}

-- Enforceability of the action profile a on W by the continuation payoffs w.
private def IsEnforceable (G : PublicMonitoringGame N Act Y) (δ : ℝ) (W : Set (N → ℝ))
    (a : ∀ i, Act i) (w : Y → N → ℝ) : Prop :=
  (∀ y, w y ∈ W) ∧ ∀ i, ∀ b : Act i,
    (1 - δ) * G.g (Function.update a i b) i +
        δ * ∑ y, G.ρ (Function.update a i b) y * w y i ≤
      (1 - δ) * G.g a i + δ * ∑ y, G.ρ a y * w y i

-- The generating operator: payoff vectors generated by enforceable pairs on W.
private def generated (G : PublicMonitoringGame N Act Y) (δ : ℝ) (W : Set (N → ℝ)) :
    Set (N → ℝ) :=
  {v | ∃ a w, G.IsEnforceable δ W a w ∧
    v = fun i => (1 - δ) * G.g a i + δ * ∑ y, G.ρ a y * w y i}

-- Self-generation: W is contained in the set it generates.
private def IsSelfGenerating (G : PublicMonitoringGame N Act Y) (δ : ℝ) (W : Set (N → ℝ)) :
    Prop :=
  W ⊆ G.generated δ W

-- The iteration starting from the convex hull of the stage payoff vectors.
private def iterate (G : PublicMonitoringGame N Act Y) (δ : ℝ) : ℕ → Set (N → ℝ)
  | 0 => convexHull ℝ (Set.range G.g)
  | k + 1 => G.generated δ (iterate G δ k)

end PublicMonitoringGame

open PublicMonitoringGame in
/-- **Abreu–Pearce–Stacchetti self-generation theorem.**

Let $N$ be a finite set of players, each player $i$ with a finite set $A_i$ of actions, and put
$A=\prod_i A_i$. A public signal in a finite set $Y$ is drawn with probability $\rho(y\mid a)$
given the action profile $a\in A$, where $\rho(y\mid a)\ge 0$ and $\sum_y\rho(y\mid a)=1$, and
player $i$ has stage payoff $g_i(a)$; write $g(a)=(g_i(a))_{i\in N}\in\mathbb{R}^N$. Let
$0<\delta<1$. A pure public strategy profile $\sigma$ assigns an action profile to every public
history, a finite sequence of past signals. Under $\sigma$, the expected stage payoff zero
periods after a public history $h$ is $g(\sigma(h))$, and $t+1$ periods after $h$ it is the
average, with weights $\rho(y\mid\sigma(h))$ over $y\in Y$, of the expected stage payoff $t$
periods after the history $h$ extended by $y$; the payoff vector after $h$ is $(1-\delta)$ times
the sum over $t\ge 0$ of $\delta^t$ times the expected stage payoff $t$ periods after $h$. A
pure public strategy profile is a perfect public equilibrium if after every public history no
player raises her payoff by replacing her own component by any other map from public histories
to her actions; $E_{\mathrm{pure}}(\delta)\subseteq\mathbb{R}^N$ is the set of payoff vectors,
after the empty history, of perfect public equilibria. For $W\subseteq\mathbb{R}^N$, an action
profile $a$ is enforceable on $W$ by $w\colon Y\to W$ if for every player $i$ and every
$a_i'\in A_i$
$$(1-\delta)g_i(a)+\delta\sum_{y\in Y}\rho(y\mid a)w_i(y)\ \ge\
(1-\delta)g_i(a_i',a_{-i})+\delta\sum_{y\in Y}\rho(y\mid a_i',a_{-i})w_i(y);$$
$B(W)$ is the set of vectors $(1-\delta)g(a)+\delta\sum_y\rho(y\mid a)w(y)$ over all such pairs
$(a,w)$, and $W$ is self-generating if $W\subseteq B(W)$. Let $W_0$ be the convex hull of
$\lbrace g(a):a\in A\rbrace$ and $W_{k+1}=B(W_k)$.

Abreu, Pearce and Stacchetti (1990, Section 3, Theorems 1 and 2, Section 4, Lemma 1 and Theorem 4,
and Section 5, Theorem 5; not read; unverified) state self-generation, factorization, compactness
and the iterative algorithm for a real-valued public signal with a density, and Mailath and
Samuelson (2006, Section 7.3, Propositions 7.3.1, 7.3.2 and 7.3.3 and Corollary 7.3.1; not read;
unverified) state them for a finite signal set.

The statement to prove here:

1. (Self-generation.) Every bounded self-generating set $W\subseteq\mathbb{R}^N$ satisfies
   $W\subseteq E_{\mathrm{pure}}(\delta)$.
2. (Factorization.) $E_{\mathrm{pure}}(\delta)=B(E_{\mathrm{pure}}(\delta))$, and
   $E_{\mathrm{pure}}(\delta)$ is bounded.
3. (Compactness.) $E_{\mathrm{pure}}(\delta)$ is compact.
4. (Iteration.) Every $W_k$ is compact, $W_{k+1}\subseteq W_k$ for every $k$, and
   $\bigcap_k W_k=E_{\mathrm{pure}}(\delta)$.

Sources: Dilip Abreu, David Pearce, and Ennio Stacchetti, *Toward a Theory of Discounted Repeated
Games with Imperfect Monitoring*, *Econometrica* 58(5):1041–1063, 1990,
https://doi.org/10.2307/2938299, Section 3, Theorem 1 (self-generation) and Theorem 2
(factorization), Section 4, Lemma 1 and Theorem 4 (compactness), and Section 5, Theorem 5 (the
algorithm), for a real-valued public signal with a density (not read; unverified). George J.
Mailath and Larry Samuelson, *Repeated Games and Reputations: Long-Run Relationships*, Oxford
University Press, 2006, https://doi.org/10.1093/acprof:oso/9780195300796.001.0001, Section 7.3,
Propositions 7.3.1, 7.3.2 and 7.3.3 and Corollary 7.3.1, for a finite signal set (not read;
unverified).
-/
public theorem_wanted abreu_pearce_stacchetti_self_generation {N : Type*} [Fintype N]
    [DecidableEq N] {Act : N → Type*} [∀ i, Fintype (Act i)] {Y : Type*} [Fintype Y]
    (G : PublicMonitoringGame N Act Y) (δ : ℝ) :
    0 < δ → δ < 1 →
    (∀ W, Bornology.IsBounded W → G.IsSelfGenerating δ W → W ⊆ G.purePPEPayoffs δ) ∧
    (G.purePPEPayoffs δ = G.generated δ (G.purePPEPayoffs δ) ∧
      Bornology.IsBounded (G.purePPEPayoffs δ)) ∧
    IsCompact (G.purePPEPayoffs δ) ∧
    ((∀ k, IsCompact (G.iterate δ k) ∧ G.iterate δ (k + 1) ⊆ G.iterate δ k) ∧
      ⋂ k, G.iterate δ k = G.purePPEPayoffs δ)

end WantedExt.Economics.DynamicBargainingRepeatedMonitoringWanted
