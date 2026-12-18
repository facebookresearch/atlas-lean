/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Cadet branching with price responsiveness schemes

The model of the US Army's branching process of Greenberg, Pathak and Sönmez. Cadets seek
positions at branches, and a cadet can raise their claim to some of a branch's positions by
accepting a higher price, such as a longer service commitment. Each branch has a baseline priority
order over the cadets and a price responsiveness scheme, which fixes when a higher price overturns
that order. Allocations are judged by individual rationality, nonwastefulness, the absence of
priority reversals and respect for the price responsiveness schemes, and direct mechanisms by
strategy-proofness.

## Main definitions

* `CadetPreference`: a strict preference over branch-price pairs and remaining unmatched under
  which a cheaper position at the same branch is preferred.
* `PriceResponsivenessScheme`: a strict total order on cadet-price pairs that agrees with a
  baseline priority order at each price and raises each cadet's claim with the price.
* `Market`: the capacities, flexible-price capacities, baseline priority orders and price
  responsiveness schemes of the branches.
* `Contract`, `Market.Allocation`, `Market.Allocation.assignment`: contracts, allocations and the
  assignment of a cadet.
* `Market.Allocation.IsIndividuallyRational`, `Market.Allocation.IsNonwasteful`,
  `Market.Allocation.HasNoPriorityReversal`: three axioms on allocations.
* `Market.Allocation.HasPriceReducedClaim`, `Market.Allocation.HasPriceElevatedClaim`,
  `Market.Allocation.RespectsPriceResponsiveness`: legitimate claims on an assignment, and the
  allocations on which no cadet has one.
* `Market.Mechanism`, `Market.DirectMechanism`, `Market.Mechanism.Satisfies`,
  `Market.DirectMechanism.IsStrategyProof`: mechanisms, direct mechanisms, mechanisms whose
  selected allocations have a property, which may depend on the messages, and strategy-proofness.

## Implementation notes

Allocations and the axioms take the prices to form a linearly ordered type with a least element
`⊥`, the base price, and call the other prices increased; preferences, schemes and markets use only
the relation `<` on prices. Greenberg, Pathak and Sönmez take a finite set of nonnegative real
prices, and their footnote 14 says that the analysis carries over to any finite linearly ordered set
of terms. They also take the number of flexible-price positions at each branch to be at most the
number of its positions. The definitions here need none of these assumptions. An allocation is a
finite set of contracts; with finitely many cadets, every set of contracts with at most one contract
per cadet is finite.

A property of a mechanism (`Market.Mechanism.Satisfies`) may depend on the message profile as well
as on the selected allocation, so that the allocation a direct mechanism selects can be judged
against the reported preferences or against fixed ones.

Strict orders are `MathlibExt.Order.StrictTotalOrder`s whose relation `lt x y` reads as `x` ranked
above `y`: preferred, of higher priority or of higher claim. A cadet's weak preference `x ⪰ y` is
`lt x y ∨ x = y`.

Greenberg, Pathak and Sönmez define a legitimate claim for a price-reduced version only on an
assignment at an increased price (Definition 4), and one for a price-elevated version only on an
assignment below the highest price (Definition 5). These restrictions are left out here: no price
lies below the base price, and none lies above a highest price.

## References

* [K. Greenberg, P. A. Pathak and T. Sönmez, *Redesigning the US Army's branching process: a case
  study in minimalist market design* (Section 3, Definitions 1–7)][greenberg2023branching]
-/

@[expose] public section

namespace Domains.Economics.Matching.CadetBranching

open MathlibExt.Order

variable {I B T : Type*}

/-- **Cadet preference in cadet branching.** For a set $B$ of branches and a set $T$ of prices
compared by a relation $<$, a cadet preference is a strict total order $\succ$ on the branch-price
pairs $(b, t) \in B \times T$ together with remaining unmatched, written $\varnothing$, where
$x \succ y$ reads as $x$ preferred to $y$, such that $(b, t) \succ (b, t')$ for every branch $b$ and
all prices $t < t'$: at the same branch, a cheaper position is preferred. The set of cadet
preferences is written $\mathcal P$.

Source: introduced here, for the cadet preferences of [K. Greenberg, P. A. Pathak and T. Sönmez,
*Redesigning the US Army's branching process: a case study in minimalist market design* (§3.1,
p. 13)][greenberg2023branching], which are defined there for a finite set of nonnegative real
prices. -/
structure CadetPreference (B T : Type*) [LT T] extends StrictTotalOrder (Option (B × T)) where
  /-- At the same branch, a cheaper position is preferred. -/
  lt_of_price_lt : ∀ (b : B) {t t' : T}, t < t' → lt (some (b, t)) (some (b, t'))

/-- **Price responsiveness scheme in cadet branching.** For a set $I$ of cadets, a strict total
order $\pi$ on $I$, where $i \mathrel{\pi} j$ reads as $i$ having higher baseline priority than $j$,
and a set $T$ of prices compared by a relation $<$, a price responsiveness scheme for $\pi$ is a
strict total order $\omega$ on the cadet-price pairs $I \times T$, where
$(i, t) \mathrel{\omega} (j, t')$ reads as cadet $i$ at price $t$ having a higher claim than cadet
$j$ at price $t'$, such that $(i, t) \mathrel{\omega} (j, t)$ if and only if $i \mathrel{\pi} j$,
for all cadets $i, j$ and every price $t$, and $(i, t') \mathrel{\omega} (i, t)$ for every cadet $i$
and all prices $t < t'$.

Source: introduced here, for the price responsiveness policies of [K. Greenberg, P. A. Pathak and T.
Sönmez, *Redesigning the US Army's branching process: a case study in minimalist market design*
(§3.2, p. 13)][greenberg2023branching], which are defined there for a finite set of nonnegative real
prices. -/
structure PriceResponsivenessScheme {I : Type*} (π : StrictTotalOrder I) (T : Type*) [LT T]
    extends StrictTotalOrder (I × T) where
  /-- At the same price, claims follow the baseline priority order. -/
  lt_iff_priority_lt : ∀ (i j : I) (t : T), lt (i, t) (j, t) ↔ π.lt i j
  /-- A cadet's claim rises with the price. -/
  lt_of_price_lt : ∀ (i : I) {t t' : T}, t < t' → lt (i, t') (i, t)

/-- **Cadet branching market.** For a set $I$ of cadets, a set $B$ of branches and a set $T$ of
prices compared by a relation $<$, a cadet branching market gives each branch $b$ a number $q^b$ of
identical positions, a number $q^b_f$ of flexible-price positions, a baseline priority order
$\pi^b$, which is a strict total order on $I$ where $i \mathrel{\pi^b} j$ reads as $i$ having higher
priority than $j$ at $b$, and a price responsiveness scheme $\omega^b$ for $\pi^b$, which is a
strict total order on $I \times T$ such that $(i, t) \mathrel{\omega^b} (j, t)$ if and only if
$i \mathrel{\pi^b} j$, for all cadets $i, j$ and every price $t$, and
$(i, t') \mathrel{\omega^b} (i, t)$ for every cadet $i$ and all prices $t < t'$.

Source: introduced here, for the model of [K. Greenberg, P. A. Pathak and T. Sönmez, *Redesigning
the US Army's branching process: a case study in minimalist market design* (§3, §3.1 and §3.2,
pp. 12–13)][greenberg2023branching], which is stated there for a finite set of nonnegative real
prices and with at most $q^b$ flexible-price positions at each branch $b$. -/
structure Market (I B T : Type*) [LT T] where
  /-- The number $q^b$ of positions at branch $b$. -/
  capacity : B → ℕ
  /-- The number $q^b_f$ of flexible-price positions at branch $b$. -/
  flexCapacity : B → ℕ
  /-- The baseline priority order $\pi^b$ at branch $b$. -/
  priority : B → StrictTotalOrder I
  /-- The price responsiveness scheme $\omega^b$ at branch $b$. -/
  scheme : (b : B) → PriceResponsivenessScheme (priority b) T

/-- **Contract in cadet branching.** For a set $I$ of cadets, a set $B$ of branches and a set $T$ of
prices, a contract $x = (i, b, t)$ matches the cadet $i(x) = i$ with the branch $b(x) = b$ at the
price $t(x) = t$.

Source: introduced here, for the contracts of [K. Greenberg, P. A. Pathak and T. Sönmez,
*Redesigning the US Army's branching process: a case study in minimalist market design* (§3.3,
p. 16)][greenberg2023branching], which are defined there for a finite set of nonnegative real
prices. -/
structure Contract (I B T : Type*) where
  /-- The cadet $i(x)$ of the contract. -/
  cadet : I
  /-- The branch $b(x)$ of the contract. -/
  branch : B
  /-- The price $t(x)$ of the contract. -/
  price : T
deriving DecidableEq

namespace Market

section Allocation

variable [DecidableEq I] [DecidableEq B] [LinearOrder T] [OrderBot T]

/-- **Allocation in cadet branching.** In a cadet branching market with cadets $I$, branches $B$ and
a linearly ordered set $T$ of prices whose least element $t^0$ is the base price, where each branch
$b$ has $q^b$ positions and $q^b_f$ flexible-price positions, an allocation is a finite set $X$ of
contracts $(i, b, t)$, each matching a cadet $i$ with a branch $b$ at a price $t$, with at most one
contract per cadet, and, for every branch $b$, at most $q^b$ contracts with branch $b$ and at most
$q^b_f$ contracts with branch $b$ and a price in $T^+ = T \setminus \{t^0\}$, the set of increased
prices.

Source: introduced here, for the allocations of [K. Greenberg, P. A. Pathak and T. Sönmez,
*Redesigning the US Army's branching process: a case study in minimalist market design* (§3.3,
p. 17)][greenberg2023branching], which are defined there for a finite set of nonnegative real prices
and with at most $q^b$ flexible-price positions at each branch $b$. -/
@[ext]
structure Allocation (M : Market I B T) where
  /-- The contracts of the allocation. -/
  contracts : Finset (Contract I B T)
  /-- At most one contract names any given cadet. -/
  card_filter_cadet_le_one : ∀ i : I, (contracts.filter fun x => x.cadet = i).card ≤ 1
  /-- At most $q^b$ contracts name the branch $b$. -/
  card_filter_branch_le : ∀ b : B, (contracts.filter fun x => x.branch = b).card ≤ M.capacity b
  /-- At most $q^b_f$ contracts name the branch $b$ at an increased price. -/
  card_filter_flex_le : ∀ b : B,
    (contracts.filter fun x => x.branch = b ∧ x.price ≠ ⊥).card ≤ M.flexCapacity b

variable {M : Market I B T}

/-- **Assignment of a cadet in cadet branching.** In a cadet branching market with cadets $I$,
branches $B$ and a linearly ordered set $T$ of prices whose least element is the base price, let $X$
be an allocation, a finite set of contracts $(i, b, t)$, each matching a cadet $i$ with a branch $b$
at a price $t$, with at most one contract per cadet and within the capacities of the branches. The
assignment $X_i$ of a cadet $i$ is $(b, t)$ if $(i, b, t) \in X$, and $\varnothing$ (unmatched) if
no contract in $X$ has the cadet $i$.

Source: introduced here, for the assignments of [K. Greenberg, P. A. Pathak and T. Sönmez,
*Redesigning the US Army's branching process: a case study in minimalist market design* (§3.3,
p. 17)][greenberg2023branching], which are defined there for a finite set of nonnegative real prices
and with at most $q^b$ flexible-price positions at each branch $b$ with $q^b$ positions. -/
noncomputable def Allocation.assignment (X : M.Allocation) (i : I) : Option (B × T) :=
  if h : ∃ x ∈ X.contracts, x.cadet = i then some (h.choose.branch, h.choose.price) else none

namespace Allocation

variable (X : M.Allocation)

theorem eq_of_cadet_eq {x y : Contract I B T} (hx : x ∈ X.contracts) (hy : y ∈ X.contracts)
    (h : x.cadet = y.cadet) : x = y :=
  Finset.card_le_one.mp (X.card_filter_cadet_le_one x.cadet) x (by simp [hx])
    y (by simp [hy, h])

theorem assignment_eq_some_iff {i : I} {b : B} {t : T} :
    X.assignment i = some (b, t) ↔ ⟨i, b, t⟩ ∈ X.contracts := by
  constructor
  · intro hX
    unfold assignment at hX
    split_ifs at hX with h
    obtain ⟨hmem, hcadet⟩ := h.choose_spec
    simp only [Option.some.injEq, Prod.mk.injEq] at hX
    obtain ⟨hb, ht⟩ := hX
    have : h.choose = ⟨i, b, t⟩ := by
      cases hc : h.choose
      simp_all
    rwa [← this]
  · intro hmem
    have h : ∃ x ∈ X.contracts, x.cadet = i := ⟨_, hmem, rfl⟩
    have hx : h.choose = ⟨i, b, t⟩ :=
      X.eq_of_cadet_eq h.choose_spec.1 hmem h.choose_spec.2
    simp [assignment, h, hx]

theorem assignment_eq_none_iff {i : I} :
    X.assignment i = none ↔ ∀ x ∈ X.contracts, x.cadet ≠ i := by
  unfold assignment
  split_ifs with h
  · obtain ⟨x, hx, hxi⟩ : ∃ x ∈ X.contracts, x.cadet = i := h
    exact ⟨False.elim, fun hall => absurd hxi (hall x hx)⟩
  · exact ⟨fun _ x hx hxi => h ⟨x, hx, hxi⟩, fun _ => rfl⟩

end Allocation

variable (M)

/-- **Mechanism in cadet branching.** In a cadet branching market with cadets $I$, branches $B$ and
a linearly ordered set $T$ of prices whose least element is the base price, given a message space
$\mathcal S_i$ for each cadet $i$, a mechanism is an outcome function $\varphi$ that selects an
allocation $\varphi(s)$ for each message profile $s = (s_i)_{i \in I}$ with $s_i \in \mathcal S_i$.
An allocation is a finite set of contracts $(i, b, t)$, each matching a cadet $i$ with a branch $b$
at a price $t$, with at most one contract per cadet and, for every branch $b$, at most $q^b$
contracts with branch $b$ and at most $q^b_f$ contracts with branch $b$ at an increased price, where
$q^b$ and $q^b_f$ are the numbers of positions and of flexible-price positions of $b$ and the
increased prices are those other than the least price.

Source: introduced here, for the mechanisms of [K. Greenberg, P. A. Pathak and T. Sönmez,
*Redesigning the US Army's branching process: a case study in minimalist market design* (§3.3,
p. 17)][greenberg2023branching], which are defined there for a finite set of nonnegative real prices
and with at most $q^b$ flexible-price positions at each branch $b$. -/
abbrev Mechanism (S : I → Type*) : Type _ := ((i : I) → S i) → M.Allocation

/-- **Direct mechanism in cadet branching.** In a cadet branching market with cadets $I$, branches
$B$ and a linearly ordered set $T$ of prices whose least element is the base price, a direct
mechanism is a mechanism whose message space is the set $\mathcal P$ of cadet preferences for every
cadet: an outcome function that selects an allocation for each profile of cadet preferences. A cadet
preference is a strict total order on the branch-price pairs $(b, t)$ and remaining unmatched,
$\varnothing$, under which a cheaper position at the same branch is preferred.

Source: introduced here, for the direct mechanisms of [K. Greenberg, P. A. Pathak and T. Sönmez,
*Redesigning the US Army's branching process: a case study in minimalist market design* (§3.3,
p. 17)][greenberg2023branching], which are defined there for a finite set of nonnegative real prices
and with at most $q^b$ flexible-price positions at each branch $b$ with $q^b$ positions. -/
abbrev DirectMechanism : Type _ := M.Mechanism fun _ : I => CadetPreference B T

variable {M}

/-- **Mechanism with a property of its allocations in cadet branching.** In a cadet branching market
with cadets $I$, branches $B$ and a linearly ordered set $T$ of prices whose least element is the
base price, let $\varphi$ be a mechanism, an outcome function that selects an allocation
$\varphi(s)$ for each message profile $s = (s_i)_{i \in I}$ with $s_i$ in a message space
$\mathcal S_i$ for each cadet $i$, and let $p(s, X)$ be a property of a message profile $s$ and an
allocation $X$. The mechanism $\varphi$ has the property $p$ if $p(s, \varphi(s))$ holds for every
message profile $s$. A property of allocations alone, such as individual rationality for given cadet
preferences, is a property $p$ that does not depend on $s$, and $\varphi$ has it if every allocation
it selects has it. For a direct mechanism, whose message profiles are profiles
$\succ = (\succ_i)_{i \in I}$ of cadet preferences, $p(\succ, X)$ can judge $X$ against the reported
profile $\succ$, as individual rationality of $X$ for $\succ$ does.

Source: introduced here, for mechanisms that satisfy an axiom in [K. Greenberg, P. A. Pathak and T.
Sönmez, *Redesigning the US Army's branching process: a case study in minimalist market design*
(§3.4, Definitions 1, 2, 3 and 6, pp. 18–21)][greenberg2023branching], where a mechanism satisfies
an axiom if the allocation it selects for every strategy profile does, and where the axioms are
defined for a finite set of nonnegative real prices and with at most $q^b$ flexible-price positions
at each branch $b$ with $q^b$ positions. -/
def Mechanism.Satisfies {S : I → Type*} (φ : M.Mechanism S)
    (p : ((i : I) → S i) → M.Allocation → Prop) : Prop :=
  ∀ s, p s (φ s)

namespace Allocation

variable (X : M.Allocation) (P : I → CadetPreference B T)

/-- **Individually rational allocation in cadet branching.** In a cadet branching market with cadets
$I$, branches $B$ and a linearly ordered set $T$ of prices whose least element is the base price,
let each cadet $i$ have a cadet preference $\succ_i$, a strict total order on the branch-price pairs
$(b, t)$ and remaining unmatched, $\varnothing$, under which a cheaper position at the same branch
is preferred. An allocation $X$ is individually rational if $X_i \succeq_i \varnothing$ for every
cadet $i$, where $X_i$ is the assignment of $i$ in $X$, which is $(b, t)$ if $X$ holds the contract
$(i, b, t)$ and $\varnothing$ if $X$ holds no contract with the cadet $i$, and $x \succeq_i y$ means
that $x \succ_i y$ or $x = y$.

Source: introduced here, for individual rationality in [K. Greenberg, P. A. Pathak and T. Sönmez,
*Redesigning the US Army's branching process: a case study in minimalist market design* (§3.4,
Definition 1, p. 18)][greenberg2023branching], where it is defined for a finite set of nonnegative
real prices and with at most $q^b$ flexible-price positions at each branch $b$ with $q^b$ positions.
-/
def IsIndividuallyRational : Prop :=
  ∀ i, (P i).lt (X.assignment i) none ∨ X.assignment i = none

/-- **Nonwasteful allocation in cadet branching.** In a cadet branching market with cadets $I$,
branches $B$ and a linearly ordered set $T$ of prices whose least element $t^0$ is the base price,
where each branch $b$ has $q^b$ positions, let each cadet $i$ have a cadet preference $\succ_i$, a
strict total order on the branch-price pairs $(b, t)$ and remaining unmatched, $\varnothing$, under
which a cheaper position at the same branch is preferred. An allocation $X$, a finite set of
contracts $(i, b, t)$ with at most one contract per cadet and within the capacities of the branches,
is nonwasteful if $\varnothing \succ_i (b, t^0)$ for every branch $b$ with fewer than $q^b$
contracts in $X$ and every cadet $i$ who is unmatched in $X$, that is, with no contract in $X$.

Source: introduced here, for nonwastefulness in [K. Greenberg, P. A. Pathak and T. Sönmez,
*Redesigning the US Army's branching process: a case study in minimalist market design* (§3.4,
Definition 2, p. 18)][greenberg2023branching], where it is defined for a finite set of nonnegative
real prices and with at most $q^b$ flexible-price positions at each branch $b$. -/
def IsNonwasteful : Prop :=
  ∀ (b : B) (i : I), (X.contracts.filter fun x => x.branch = b).card < M.capacity b →
    X.assignment i = none → (P i).lt none (some (b, ⊥))

/-- **Allocation with no priority reversal in cadet branching.** In a cadet branching market with
cadets $I$, branches $B$ and a linearly ordered set $T$ of prices whose least element is the base
price, where each branch $b$ has a baseline priority order $\pi^b$, a strict total order on $I$ with
$i \mathrel{\pi^b} j$ read as $i$ having higher priority than $j$ at $b$, let each cadet $i$ have a
cadet preference $\succ_i$, a strict total order on the branch-price pairs $(b, t)$ and remaining
unmatched, $\varnothing$, under which a cheaper position at the same branch is preferred. An
allocation $X$ has no priority reversal if $j \mathrel{\pi^b} i$ for all cadets $i, j$, every branch
$b$ and every price $t$ such that $X_j = (b, t)$ and $(b, t) \succ_i X_i$, where $X_i$ is the
assignment of $i$ in $X$, which is $(b', t')$ if $X$ holds the contract $(i, b', t')$ and
$\varnothing$ if $X$ holds no contract with the cadet $i$.

Source: introduced here, for the absence of priority reversals in [K. Greenberg, P. A. Pathak and T.
Sönmez, *Redesigning the US Army's branching process: a case study in minimalist market design*
(§3.4, Definition 3, p. 19)][greenberg2023branching], where it is defined for a finite set of
nonnegative real prices and with at most $q^b$ flexible-price positions at each branch $b$ with
$q^b$ positions. -/
def HasNoPriorityReversal : Prop :=
  ∀ (i j : I) (b : B) (t : T), X.assignment j = some (b, t) →
    (P i).lt (some (b, t)) (X.assignment i) → (M.priority b).lt j i

/-- **Legitimate claim for a price-reduced assignment in cadet branching.** In a cadet branching
market with cadets $I$, branches $B$ and a linearly ordered set $T$ of prices whose least element is
the base price, where each branch $b$ has a price responsiveness scheme $\omega^b$, a strict total
order on $I \times T$ with $(j, t') \mathrel{\omega^b} (i, t)$ read as cadet $j$ at price $t'$
having a higher claim at $b$ than cadet $i$ at price $t$, let each cadet $i$ have a cadet preference
$\succ_i$, a strict total order on the branch-price pairs $(b, t)$ and remaining unmatched,
$\varnothing$, under which a cheaper position at the same branch is preferred. For an allocation $X$
and a cadet $i$ with assignment $X_i = (b, t)$, that is, with the contract $(i, b, t)$ in $X$, a
cadet $j \ne i$ has a legitimate claim for a price-reduced version of $X_i$ if some price $t' < t$
has $(b, t') \succ_j X_j$ and $(j, t') \mathrel{\omega^b} (i, t)$, where the assignment $X_j$ of $j$
is $(b', t'')$ if $X$ holds the contract $(j, b', t'')$ and $\varnothing$ if $X$ holds no contract
with the cadet $j$.

Source: introduced here, for legitimate claims for a price-reduced version in [K. Greenberg, P. A.
Pathak and T. Sönmez, *Redesigning the US Army's branching process: a case study in minimalist
market design* (§3.4, Definition 4, p. 20)][greenberg2023branching], where they are defined for a
finite set of nonnegative real prices, with at most $q^b$ flexible-price positions at each branch
$b$ with $q^b$ positions, and for an assignment at a price above the least price. -/
def HasPriceReducedClaim (j i : I) : Prop :=
  j ≠ i ∧ ∃ (b : B) (t : T), X.assignment i = some (b, t) ∧
    ∃ t' < t, (P j).lt (some (b, t')) (X.assignment j) ∧ (M.scheme b).lt (j, t') (i, t)

/-- **Legitimate claim for a price-elevated assignment in cadet branching.** In a cadet branching
market with cadets $I$, branches $B$ and a linearly ordered set $T$ of prices whose least element is
the base price, where each branch $b$ has $q^b_f$ flexible-price positions and a price
responsiveness scheme $\omega^b$, a strict total order on $I \times T$ with
$(j, t') \mathrel{\omega^b} (i, t)$ read as cadet $j$ at price $t'$ having a higher claim at $b$
than cadet $i$ at price $t$, let each cadet $i$ have a cadet preference $\succ_i$, a strict total
order on the branch-price pairs $(b, t)$ and remaining unmatched, $\varnothing$, under which a
cheaper position at the same branch is preferred. For an allocation $X$ and a cadet $i$ with
assignment $X_i = (b, t)$, that is, with the contract $(i, b, t)$ in $X$, a cadet $j \ne i$ has a
legitimate claim for a price-elevated version of $X_i$ if some price $t' > t$ has
$(b, t') \succ_j X_j$ and $(j, t') \mathrel{\omega^b} (i, t)$, and $X$ has fewer than $q^b_f$
contracts with branch $b$ at an increased price, a price other than the base price. Here the
assignment $X_j$ of $j$ is $(b', t'')$ if $X$ holds the contract $(j, b', t'')$ and $\varnothing$ if
$X$ holds no contract with the cadet $j$.

Source: introduced here, for legitimate claims for a price-elevated version in [K. Greenberg, P. A.
Pathak and T. Sönmez, *Redesigning the US Army's branching process: a case study in minimalist
market design* (§3.4, Definition 5, p. 20)][greenberg2023branching], where they are defined for a
finite set of nonnegative real prices, with at most $q^b$ flexible-price positions at each branch
$b$ with $q^b$ positions, and for an assignment at a price below the highest price. -/
def HasPriceElevatedClaim (j i : I) : Prop :=
  j ≠ i ∧ ∃ (b : B) (t : T), X.assignment i = some (b, t) ∧
    (∃ t', t < t' ∧ (P j).lt (some (b, t')) (X.assignment j) ∧ (M.scheme b).lt (j, t') (i, t)) ∧
    (X.contracts.filter fun x => x.branch = b ∧ x.price ≠ ⊥).card < M.flexCapacity b

/-- **Allocation respecting the price responsiveness schemes in cadet branching.** In a cadet
branching market with cadets $I$, branches $B$ and a linearly ordered set $T$ of prices whose least
element is the base price, where each branch $b$ has $q^b_f$ flexible-price positions and a price
responsiveness scheme $\omega^b$, a strict total order on $I \times T$ with
$(j, t') \mathrel{\omega^b} (i, t)$ read as cadet $j$ at price $t'$ having a higher claim at $b$
than cadet $i$ at price $t$, let each cadet $i$ have a cadet preference $\succ_i$, a strict total
order on the branch-price pairs $(b, t)$ and remaining unmatched, $\varnothing$, under which a
cheaper position at the same branch is preferred. An allocation $X$ respects the price
responsiveness schemes if no cadet $j$ has a legitimate claim for a price-reduced or a
price-elevated version of the assignment $X_i = (b, t)$ of another cadet $i$. Such a claim is a
price $t' < t$, or a price $t' > t$ when $X$ has fewer than $q^b_f$ contracts with branch $b$ at an
increased price, a price other than the base price, with $(b, t') \succ_j X_j$ and
$(j, t') \mathrel{\omega^b} (i, t)$. Here the assignment $X_k$ of a cadet $k$ is $(b', t'')$ if $X$
holds the contract $(k, b', t'')$ and $\varnothing$ if $X$ holds no contract with the cadet $k$.

Source: introduced here, for the enforcement of the price responsiveness policy in [K. Greenberg, P.
A. Pathak and T. Sönmez, *Redesigning the US Army's branching process: a case study in minimalist
market design* (§3.4, Definition 6, p. 21)][greenberg2023branching], where it is defined for a
finite set of nonnegative real prices and with at most $q^b$ flexible-price positions at each branch
$b$ with $q^b$ positions. -/
def RespectsPriceResponsiveness : Prop :=
  ∀ i j : I, ¬ X.HasPriceReducedClaim P j i ∧ ¬ X.HasPriceElevatedClaim P j i

end Allocation

/-- **Strategy-proof direct mechanism in cadet branching.** In a cadet branching market with cadets
$I$, branches $B$ and a linearly ordered set $T$ of prices whose least element is the base price, a
direct mechanism $\varphi$, an outcome function that selects an allocation $\varphi(\succ)$ for each
profile $\succ = (\succ_j)_{j \in I}$ of cadet preferences, is strategy-proof if
$\varphi_i(\succ) \succeq_i \varphi_i(\succ_{-i}, \succ'_i)$ for every profile $\succ$, every cadet
$i$ and every cadet preference $\succ'_i$. A cadet preference is a strict total order on the
branch-price pairs $(b, t)$ and remaining unmatched, $\varnothing$, under which a cheaper position
at the same branch is preferred. Here $\varphi_i(\succ)$ is the assignment of $i$ in
$\varphi(\succ)$, which is $(b, t)$ if $\varphi(\succ)$ holds the contract $(i, b, t)$ and
$\varnothing$ if it holds no contract with the cadet $i$; the profile $(\succ_{-i}, \succ'_i)$
replaces $\succ_i$ by $\succ'_i$; and $x \succeq_i y$ means that $x \succ_i y$ or $x = y$.

Source: introduced here, for strategy-proofness in [K. Greenberg, P. A. Pathak and T. Sönmez,
*Redesigning the US Army's branching process: a case study in minimalist market design* (§3.4,
Definition 7, p. 21)][greenberg2023branching], where it is defined for a finite set of nonnegative
real prices and with at most $q^b$ flexible-price positions at each branch $b$ with $q^b$ positions.
-/
def DirectMechanism.IsStrategyProof (φ : M.DirectMechanism) : Prop :=
  ∀ (P : I → CadetPreference B T) (i : I) (Q : CadetPreference B T),
    (P i).lt ((φ P).assignment i) ((φ (Function.update P i Q)).assignment i) ∨
      (φ P).assignment i = (φ (Function.update P i Q)).assignment i

end Allocation

end Market

end Domains.Economics.Matching.CadetBranching
