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

@[expose] public section

namespace WantedExt.Economics.DynamicBargainingRepeatedMonitoringWanted

/-! ## Alternating-offers bargaining -/

/-- **Offer path.** Histories list the rejected offers, newest first; an offer `x` is player
1's share of the partition `(x, 1 - x)`, and the proposer at history `h` is player 1 when
`h.length` is even. From `h`, offers follow `o` as long as they are rejected. Source:
A. Rubinstein, Econometrica 50 (1982), https://doi.org/10.2307/1912531. -/
def offerPath (o : List ℝ → ℝ) (h : List ℝ) : ℕ → List ℝ
  | 0 => h
  | s + 1 => o (offerPath o h s) :: offerPath o h s

/-- **First acceptance at step `s`** of the play from `h`. Source: Rubinstein (1982),
https://doi.org/10.2307/1912531. -/
def AcceptsFirstAt (o : List ℝ → ℝ) (a : List ℝ → ℝ → Prop) (h : List ℝ) (s : ℕ) : Prop :=
  a (offerPath o h s) (o (offerPath o h s)) ∧
    ∀ r < s, ¬ a (offerPath o h r) (o (offerPath o h r))

open Classical in
/-- **Payoffs from a proposal node** `h`: agreement on `x` in period `t` pays
`(δ₁ᵗ x, δ₂ᵗ (1 - x))`, perpetual disagreement pays `(0, 0)`. Source: Rubinstein (1982),
https://doi.org/10.2307/1912531. -/
noncomputable def proposalPayoff (δ1 δ2 : ℝ) (o : List ℝ → ℝ) (a : List ℝ → ℝ → Prop)
    (h : List ℝ) : ℝ × ℝ :=
  (∑' s, if AcceptsFirstAt o a h s then δ1 ^ (h.length + s) * o (offerPath o h s) else 0,
    ∑' s, if AcceptsFirstAt o a h s then
      δ2 ^ (h.length + s) * (1 - o (offerPath o h s)) else 0)

open Classical in
/-- **Payoffs from a response node** `(h, x)`. Source: Rubinstein (1982),
https://doi.org/10.2307/1912531. -/
noncomputable def responsePayoff (δ1 δ2 : ℝ) (o : List ℝ → ℝ) (a : List ℝ → ℝ → Prop)
    (h : List ℝ) (x : ℝ) : ℝ × ℝ :=
  if a h x then (δ1 ^ h.length * x, δ2 ^ h.length * (1 - x))
  else proposalPayoff δ1 δ2 o a (x :: h)

open Classical in
/-- **Player 1's deviation** to `(o', a')`: player 1 proposes at even-length histories and
responds at odd-length ones. Source: Rubinstein (1982), https://doi.org/10.2307/1912531. -/
noncomputable def deviate1 (o : List ℝ → ℝ) (a : List ℝ → ℝ → Prop) (o' : List ℝ → ℝ)
    (a' : List ℝ → ℝ → Prop) : (List ℝ → ℝ) × (List ℝ → ℝ → Prop) :=
  (fun h => if Even h.length then o' h else o h,
    fun h x => if Even h.length then a h x else a' h x)

open Classical in
/-- **Player 2's deviation** to `(o', a')`: player 2 proposes at odd-length histories and
responds at even-length ones. Source: Rubinstein (1982), https://doi.org/10.2307/1912531. -/
noncomputable def deviate2 (o : List ℝ → ℝ) (a : List ℝ → ℝ → Prop) (o' : List ℝ → ℝ)
    (a' : List ℝ → ℝ → Prop) : (List ℝ → ℝ) × (List ℝ → ℝ → Prop) :=
  (fun h => if Even h.length then o h else o' h,
    fun h x => if Even h.length then a' h x else a h x)

/-- **Valid offers**: every offer is a partition, `0 ≤ x ≤ 1`. Source: Rubinstein (1982),
https://doi.org/10.2307/1912531. -/
def ValidOffers (o : List ℝ → ℝ) : Prop :=
  ∀ h, 0 ≤ o h ∧ o h ≤ 1

/-- **Subgame-perfect equilibrium**: at every proposal node and every response node, no player
gains by deviating to any strategy. Source: Rubinstein (1982), https://doi.org/10.2307/1912531. -/
def IsSPE (δ1 δ2 : ℝ) (o : List ℝ → ℝ) (a : List ℝ → ℝ → Prop) : Prop :=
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

/-- **Rubinstein share** `x* = (1 - δ₂) / (1 - δ₁ δ₂)`. Source: Rubinstein (1982),
https://doi.org/10.2307/1912531. -/
noncomputable def rubX (δ1 δ2 : ℝ) : ℝ :=
  (1 - δ2) / (1 - δ1 * δ2)

/-- **Rubinstein share** `y* = (1 - δ₁) / (1 - δ₁ δ₂)`. Source: Rubinstein (1982),
https://doi.org/10.2307/1912531. -/
noncomputable def rubY (δ1 δ2 : ℝ) : ℝ :=
  (1 - δ1) / (1 - δ1 * δ2)

open Classical in
/-- **Equilibrium offers**: player 1 proposes `(x*, 1 - x*)`, player 2 proposes
`(1 - y*, y*)`. Source: Rubinstein (1982), https://doi.org/10.2307/1912531. -/
noncomputable def rubOffer (δ1 δ2 : ℝ) : List ℝ → ℝ :=
  fun h => if Even h.length then rubX δ1 δ2 else 1 - rubY δ1 δ2

/-- **Equilibrium responses**: player 2 accepts exactly when her share is at least `1 - x*`,
player 1 exactly when her share is at least `1 - y*`. Source: Rubinstein (1982),
https://doi.org/10.2307/1912531. -/
def rubAccept (δ1 δ2 : ℝ) : List ℝ → ℝ → Prop :=
  fun h x => (Even h.length ∧ x ≤ rubX δ1 δ2) ∨ (¬ Even h.length ∧ 1 - rubY δ1 δ2 ≤ x)

/-- **Rubinstein's alternating-offers bargaining theorem.** For `δ₁, δ₂ ∈ (0, 1)` the unique
subgame-perfect equilibrium is the stationary profile in which player 1 always proposes
`(x*, 1 - x*)` and accepts exactly the shares `≥ 1 - y* = δ₁ x*`, and player 2 always proposes
`(1 - y*, y*)` and accepts exactly when her share is `≥ 1 - x* = δ₂ y*`; agreement on
`(x*, 1 - x*)` is immediate; uniqueness concerns behavior at histories of offers in `[0, 1]`
and at offers in `[0, 1]`. Source: A. Rubinstein, *Perfect Equilibrium in a Bargaining
Model*, Econometrica 50 (1982), 97–109, https://doi.org/10.2307/1912531. -/
public theorem_wanted rubinstein_alternating_offers (δ1 δ2 : ℝ) :
    0 < δ1 → δ1 < 1 → 0 < δ2 → δ2 < 1 →
    IsSPE δ1 δ2 (rubOffer δ1 δ2) (rubAccept δ1 δ2) ∧
    (∀ o a, IsSPE δ1 δ2 o a → ∀ h : List ℝ, (∀ y ∈ h, y ∈ Set.Icc (0 : ℝ) 1) →
      o h = rubOffer δ1 δ2 h ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, (a h x ↔ rubAccept δ1 δ2 h x)) ∧
    rubAccept δ1 δ2 [] (rubOffer δ1 δ2 []) ∧
    proposalPayoff δ1 δ2 (rubOffer δ1 δ2) (rubAccept δ1 δ2) [] =
      (rubX δ1 δ2, 1 - rubX δ1 δ2)

/-! ## Repeated games with imperfect public monitoring -/

/-- **Stage game with public monitoring.** Finite players `N` with finite action sets `Act i`,
a public signal in the finite set `Y` with law `ρ a`, and stage payoffs `g a i`. Source:
D. Abreu, D. Pearce and E. Stacchetti, Econometrica 58 (1990), https://doi.org/10.2307/2938299. -/
structure PublicMonitoringGame (N : Type*) (Act : N → Type*) (Y : Type*) [Fintype Y] where
  /-- The signal distribution. -/
  ρ : (∀ i, Act i) → Y → ℝ
  ρ_nonneg : ∀ a y, 0 ≤ ρ a y
  ρ_sum : ∀ a, ∑ y, ρ a y = 1
  /-- The stage payoffs. -/
  g : (∀ i, Act i) → N → ℝ

namespace PublicMonitoringGame

variable {N : Type*} [Fintype N] [DecidableEq N] {Act : N → Type*} [∀ i, Fintype (Act i)]
  {Y : Type*} [Fintype Y]

/-- **Expected stage payoff `t` periods after public history `h`** (newest signal first) under
the pure public strategy profile `σ`. Source: APS (1990), https://doi.org/10.2307/2938299. -/
noncomputable def expStage (G : PublicMonitoringGame N Act Y) (σ : List Y → ∀ i, Act i) :
    ℕ → List Y → N → ℝ
  | 0, h => G.g (σ h)
  | t + 1, h => fun i => ∑ y, G.ρ (σ h) y * expStage G σ t (y :: h) i

/-- **Normalized discounted continuation payoff** `(1 - δ) Σ δᵗ E[g(aᵗ)]` after `h`. Source:
APS (1990), https://doi.org/10.2307/2938299. -/
noncomputable def value (G : PublicMonitoringGame N Act Y) (δ : ℝ) (σ : List Y → ∀ i, Act i)
    (h : List Y) : N → ℝ :=
  fun i => (1 - δ) * ∑' t, δ ^ t * G.expStage σ t h i

/-- **Pure-strategy perfect public equilibrium**: after every public history no player gains by
switching to another public strategy. Source: APS (1990), https://doi.org/10.2307/2938299. -/
def IsPPE (G : PublicMonitoringGame N Act Y) (δ : ℝ) (σ : List Y → ∀ i, Act i) : Prop :=
  ∀ (h : List Y) (i : N) (τ : List Y → Act i),
    G.value δ (fun h' => Function.update (σ h') i (τ h')) h i ≤ G.value δ σ h i

/-- **`E_pure(δ)`**, the set of pure-strategy perfect public equilibrium payoffs. Source: APS
(1990), https://doi.org/10.2307/2938299. -/
def purePPEPayoffs (G : PublicMonitoringGame N Act Y) (δ : ℝ) : Set (N → ℝ) :=
  {v | ∃ σ, G.IsPPE δ σ ∧ G.value δ σ [] = v}

/-- **Enforceability** of `a` on `W` by continuation payoffs `w : Y → W`: no unilateral
deviation `bᵢ` raises `(1 - δ) gᵢ + δ Σ ρ(y | ·) wᵢ(y)`. Source: APS (1990),
https://doi.org/10.2307/2938299. -/
def IsEnforceable (G : PublicMonitoringGame N Act Y) (δ : ℝ) (W : Set (N → ℝ))
    (a : ∀ i, Act i) (w : Y → N → ℝ) : Prop :=
  (∀ y, w y ∈ W) ∧ ∀ i, ∀ b : Act i,
    (1 - δ) * G.g (Function.update a i b) i +
        δ * ∑ y, G.ρ (Function.update a i b) y * w y i ≤
      (1 - δ) * G.g a i + δ * ∑ y, G.ρ a y * w y i

/-- **Generating operator** `B(W)`: payoffs `(1 - δ) g(a) + δ Σ ρ(y | a) w(y)` with `a`
enforceable on `W` by `w`. Source: APS (1990), https://doi.org/10.2307/2938299. -/
def generated (G : PublicMonitoringGame N Act Y) (δ : ℝ) (W : Set (N → ℝ)) : Set (N → ℝ) :=
  {v | ∃ a w, G.IsEnforceable δ W a w ∧
    v = fun i => (1 - δ) * G.g a i + δ * ∑ y, G.ρ a y * w y i}

/-- **Self-generation** `W ⊆ B(W)`. Source: APS (1990), https://doi.org/10.2307/2938299. -/
def IsSelfGenerating (G : PublicMonitoringGame N Act Y) (δ : ℝ) (W : Set (N → ℝ)) : Prop :=
  W ⊆ G.generated δ W

/-- **APS iteration** `W₀ = conv {g(a)}`, `W_{k+1} = B(W_k)`. Source: APS (1990),
https://doi.org/10.2307/2938299. -/
def iterate (G : PublicMonitoringGame N Act Y) (δ : ℝ) : ℕ → Set (N → ℝ)
  | 0 => convexHull ℝ (Set.range G.g)
  | k + 1 => G.generated δ (iterate G δ k)

/-- **Mixed action profile**: each `α i` is a probability vector on `Act i`. Source: APS (1990),
https://doi.org/10.2307/2938299. -/
def IsMixedProfile (α : ∀ i, Act i → ℝ) : Prop :=
  ∀ i, (∀ b, 0 ≤ α i b) ∧ ∑ b, α i b = 1

/-- **Probability of a pure profile** `Π αᵢ(aᵢ)` under independent mixing. Source: APS (1990),
https://doi.org/10.2307/2938299. -/
noncomputable def profileProb (α : ∀ i, Act i → ℝ) (a : ∀ i, Act i) : ℝ :=
  ∏ i, α i (a i)

/-- **Expected stage payoff `t` periods after `h`** under the mixed public profile `σ`. Source:
APS (1990), https://doi.org/10.2307/2938299. -/
noncomputable def expStageMixed (G : PublicMonitoringGame N Act Y)
    (σ : List Y → ∀ i, Act i → ℝ) : ℕ → List Y → N → ℝ
  | 0, h => fun i => ∑ a, profileProb (σ h) a * G.g a i
  | t + 1, h => fun i => ∑ a, profileProb (σ h) a *
      ∑ y, G.ρ a y * expStageMixed G σ t (y :: h) i

/-- **Normalized discounted payoff** after `h` under a mixed public profile. Source: APS (1990),
https://doi.org/10.2307/2938299. -/
noncomputable def valueMixed (G : PublicMonitoringGame N Act Y) (δ : ℝ)
    (σ : List Y → ∀ i, Act i → ℝ) (h : List Y) : N → ℝ :=
  fun i => (1 - δ) * ∑' t, δ ^ t * G.expStageMixed σ t h i

/-- **Perfect public equilibrium in mixed public strategies**: after every public history no
player gains by switching to another mixed public strategy. Source: APS (1990),
https://doi.org/10.2307/2938299. -/
def IsMixedPPE (G : PublicMonitoringGame N Act Y) (δ : ℝ) (σ : List Y → ∀ i, Act i → ℝ) :
    Prop :=
  (∀ h, IsMixedProfile (σ h)) ∧ ∀ (h : List Y) (i : N) (τ : List Y → Act i → ℝ),
    (∀ h', (∀ b, 0 ≤ τ h' b) ∧ ∑ b, τ h' b = 1) →
    G.valueMixed δ (fun h' => Function.update (σ h') i (τ h')) h i ≤ G.valueMixed δ σ h i

/-- **`E(δ)`**, the set of perfect public equilibrium payoffs in mixed public strategies.
Source: APS (1990), https://doi.org/10.2307/2938299. -/
def mixedPPEPayoffs (G : PublicMonitoringGame N Act Y) (δ : ℝ) : Set (N → ℝ) :=
  {v | ∃ σ, G.IsMixedPPE δ σ ∧ G.valueMixed δ σ [] = v}

/-- **Payoff generated by a mixed profile** `α` and continuation payoffs `w`. Source: APS
(1990), https://doi.org/10.2307/2938299. -/
noncomputable def mixedGeneratedValue (G : PublicMonitoringGame N Act Y) (δ : ℝ)
    (α : ∀ i, Act i → ℝ) (w : Y → N → ℝ) : N → ℝ :=
  fun i => ∑ a, profileProb α a * ((1 - δ) * G.g a i + δ * ∑ y, G.ρ a y * w y i)

open Classical in
/-- **Enforceability of a mixed profile** `α` on `W` by `w`: no pure deviation `b` of any
player raises her generated payoff. Source: APS (1990), https://doi.org/10.2307/2938299. -/
def IsMixedEnforceable (G : PublicMonitoringGame N Act Y) (δ : ℝ) (W : Set (N → ℝ))
    (α : ∀ i, Act i → ℝ) (w : Y → N → ℝ) : Prop :=
  IsMixedProfile α ∧ (∀ y, w y ∈ W) ∧ ∀ i, ∀ b : Act i,
    G.mixedGeneratedValue δ (Function.update α i (fun b' => if b' = b then 1 else 0)) w i ≤
      G.mixedGeneratedValue δ α w i

/-- **Mixed generating operator** `B(W)`. Source: APS (1990), https://doi.org/10.2307/2938299. -/
def mixedGenerated (G : PublicMonitoringGame N Act Y) (δ : ℝ) (W : Set (N → ℝ)) :
    Set (N → ℝ) :=
  {v | ∃ α w, G.IsMixedEnforceable δ W α w ∧ v = G.mixedGeneratedValue δ α w}

/-- **APS iteration for mixed profiles** `W₀ = conv {g(a)}`, `W_{k+1} = B(W_k)`. Source: APS
(1990), https://doi.org/10.2307/2938299. -/
def mixedIterate (G : PublicMonitoringGame N Act Y) (δ : ℝ) : ℕ → Set (N → ℝ)
  | 0 => convexHull ℝ (Set.range G.g)
  | k + 1 => G.mixedGenerated δ (mixedIterate G δ k)

end PublicMonitoringGame

open PublicMonitoringGame in
/-- **Abreu–Pearce–Stacchetti self-generation theorem.** For `δ ∈ (0, 1)`: (1) every bounded
self-generating set is contained in `E_pure(δ)`; (2) `E_pure(δ) = B(E_pure(δ))` and
`E_pure(δ)` is bounded, hence the largest bounded self-generating set; (3) `E_pure(δ)` is
compact; (4) the sets `W_k` are compact and decreasing with intersection `E_pure(δ)`. The same
four statements hold for `E(δ)`, the payoffs of perfect public equilibria in mixed public
strategies (independent mixing by each player; public randomization is not modeled), with the
mixed generating operator. Source: D. Abreu, D. Pearce and E. Stacchetti,
Econometrica 58 (1990), 1041–1063,
https://doi.org/10.2307/2938299. -/
public theorem_wanted abreu_pearce_stacchetti_self_generation {N : Type*} [Fintype N]
    [DecidableEq N] {Act : N → Type*} [∀ i, Fintype (Act i)] {Y : Type*} [Fintype Y]
    (G : PublicMonitoringGame N Act Y) (δ : ℝ) :
    0 < δ → δ < 1 →
    (∀ W, Bornology.IsBounded W → G.IsSelfGenerating δ W → W ⊆ G.purePPEPayoffs δ) ∧
    (G.purePPEPayoffs δ = G.generated δ (G.purePPEPayoffs δ) ∧
      Bornology.IsBounded (G.purePPEPayoffs δ)) ∧
    IsCompact (G.purePPEPayoffs δ) ∧
    ((∀ k, IsCompact (G.iterate δ k) ∧ G.iterate δ (k + 1) ⊆ G.iterate δ k) ∧
      ⋂ k, G.iterate δ k = G.purePPEPayoffs δ) ∧
    (∀ W, Bornology.IsBounded W → W ⊆ G.mixedGenerated δ W → W ⊆ G.mixedPPEPayoffs δ) ∧
    (G.mixedPPEPayoffs δ = G.mixedGenerated δ (G.mixedPPEPayoffs δ) ∧
      Bornology.IsBounded (G.mixedPPEPayoffs δ)) ∧
    IsCompact (G.mixedPPEPayoffs δ) ∧
    ((∀ k, IsCompact (G.mixedIterate δ k) ∧ G.mixedIterate δ (k + 1) ⊆ G.mixedIterate δ k) ∧
      ⋂ k, G.mixedIterate δ k = G.mixedPPEPayoffs δ)

end WantedExt.Economics.DynamicBargainingRepeatedMonitoringWanted
