/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Cast.WithTop
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

/-! # Refugee matching with multidimensional knapsack constraints -/

@[expose] public section

namespace MathlibExt.GameTheory.RefugeeMatchingWanted

open scoped BigOperators

/-- The families sent to `ℓ` by an assignment `μ : F → L`, that is, `{f | μ f = ℓ}` as a
`Finset` (`Finset.univ.filter (μ · = ℓ)`). The set `{f ∈ F | μ f = ℓ}` of families that an
assignment `μ : F → L` sends to locality `ℓ`, written `μ(ℓ)` on the page: the finite set of
all families `f` satisfying `μ f = ℓ`, for any assignment `μ : F → L` which need not be a
matching. -/
def assigned {F L : Type*} [Fintype F] [DecidableEq L]
    (μ : F → L) (ℓ : L) : Finset F :=
  Finset.univ.filter (fun f => μ f = ℓ)

/-- A strict order: irreflexive, transitive, and total on distinct elements. -/
def IsStrictOrder (α : Type*) (r : α → α → Prop) : Prop :=
  (∀ x, ¬ r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
    (∀ x y, x ≠ y → r x y ∨ r y x)

/-- Weak preference: strict or equal. -/
def IsWeakPref {L : Type*} (pref : L → L → Prop) (ℓ ℓ' : L) : Prop :=
  pref ℓ ℓ' ∨ ℓ = ℓ'

/-- The refugee-matching predicates for finite families `F`, localities `L` with null locality
`nullLoc`, and dimensions `D`, where family `f` has size $\mathrm{size}\,f\,d$ and locality `ℓ` has
capacity $\mathrm{cap}\,\ell\,d$ in dimension `d`, and $\mathrm{endow} : F \to L$ is the endowment;
the locality priorities `prio` enter no predicate. Their defining conditions:
- `CanAccommodate ℓ G` iff `∀ d, ((∑ g ∈ G, size g d : ℕ) : WithTop ℕ) ≤ cap ℓ d`:
  summed sizes are at most the capacities in every dimension.
- `CanAccommodateAlongside ℓ f G` iff `CanAccommodate ℓ (insert f G)`.
- `IsMatching μ` iff every locality accommodates its assigned set:
  `∀ ℓ, CanAccommodate ℓ (assigned μ ℓ)`.
- `IsPreferenceProfile pref` iff every `pref f` is a strict order ranking `nullLoc` last:
  `∀ f, IsStrictOrder L (pref f) ∧ (∀ ℓ, ℓ ≠ nullLoc → pref f ℓ nullLoc)`.
- `ParetoDominates pref μ μ'` iff `μ` is weakly preferred everywhere and strictly
  somewhere: `(∀ f, IsWeakPref (pref f) (μ f) (μ' f)) ∧ (∃ f, pref f (μ f) (μ' f))`.
- `ParetoWeak pref μ μ'` iff `ParetoDominates pref μ μ' ∨ μ = μ'`.
- `IsMechanism φ` iff `φ` maps valid profiles to matchings:
  `∀ pref, IsPreferenceProfile pref → IsMatching (φ pref)`.
- `IsStrategyProof φ` iff `IsMechanism φ` and no single-family valid misreport helps:
  for every valid `pref`, every family `f`, and every misreport `mis` with
  `IsStrictOrder L mis ∧ (∀ ℓ, ℓ ≠ nullLoc → mis ℓ nullLoc)`,
  `¬ pref f (φ (fun g => if g = f then mis else pref g) f) (φ pref f)`.
- `IsIndividuallyRational pref μ` iff `IsMatching μ ∧ ParetoWeak pref μ endow`.
- `IsParetoImprovingChain pref μ n fams locs` iff `0 < n`, `Function.Injective fams`,
  `Function.Injective locs`, and the three chain conditions: (1)
  `pref (fams i₀) (locs i₀) (μ (fams i₀))` whenever `i₀.val = 0`; (2) whenever
  `j.val = i.val + 1`, `CanAccommodateAlongside (locs i) (fams i)
  ((assigned μ (locs i)).erase (fams j)) ∧ pref (fams j) (locs j) (locs i) ∧
  μ (fams j) = locs i`; (3) whenever `ilast.val + 1 = n` and `ifirst.val = 0`,
  `CanAccommodateAlongside (locs ilast) (fams ilast)
  ((assigned μ (locs ilast)).erase (fams ifirst))`.
- `IsChainEfficient pref μ` iff `IsMatching μ` and there is no Pareto-improving chain:
  `IsMatching μ ∧ ¬ ∃ n fams locs, IsParetoImprovingChain pref μ n fams locs`.
- `IsMechanismIR φ` iff `IsMechanism φ` and
  `∀ pref, IsPreferenceProfile pref → IsIndividuallyRational pref (φ pref)`.
- `IsMechanismChainEfficient φ` iff `IsMechanism φ` and
  `∀ pref, IsPreferenceProfile pref → IsChainEfficient pref (φ pref)`. -/
structure Predicates (F L D : Type*) [Fintype F] [DecidableEq F]
    [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
    (nullLoc : L) (size : F → D → ℕ) (cap : L → D → WithTop ℕ)
    (prio : L → F → F → Prop) (endow : F → L) where
  CanAccommodate : L → Finset F → Prop
  canAccommodate_iff : ∀ ℓ G,
    CanAccommodate ℓ G ↔ ∀ d, ((∑ g ∈ G, size g d : ℕ) : WithTop ℕ) ≤ cap ℓ d
  CanAccommodateAlongside : L → F → Finset F → Prop
  alongside_iff : ∀ ℓ f G,
    CanAccommodateAlongside ℓ f G ↔ CanAccommodate ℓ (insert f G)
  IsMatching : (F → L) → Prop
  matching_iff : ∀ μ, IsMatching μ ↔ ∀ ℓ, CanAccommodate ℓ (assigned μ ℓ)
  IsPreferenceProfile : (F → L → L → Prop) → Prop
  pref_iff : ∀ pref, IsPreferenceProfile pref ↔
    ∀ f, IsStrictOrder L (pref f) ∧ (∀ ℓ, ℓ ≠ nullLoc → pref f ℓ nullLoc)
  ParetoDominates : (F → L → L → Prop) → (F → L) → (F → L) → Prop
  pareto_iff : ∀ pref μ μ', ParetoDominates pref μ μ' ↔
    (∀ f, IsWeakPref (pref f) (μ f) (μ' f)) ∧ (∃ f, pref f (μ f) (μ' f))
  ParetoWeak : (F → L → L → Prop) → (F → L) → (F → L) → Prop
  paretoWeak_iff : ∀ pref μ μ',
    ParetoWeak pref μ μ' ↔ ParetoDominates pref μ μ' ∨ μ = μ'
  IsMechanism : ((F → L → L → Prop) → (F → L)) → Prop
  mechanism_iff : ∀ φ, IsMechanism φ ↔
    ∀ pref, IsPreferenceProfile pref → IsMatching (φ pref)
  IsStrategyProof : ((F → L → L → Prop) → (F → L)) → Prop
  strategyproof_iff : ∀ φ, IsStrategyProof φ ↔ IsMechanism φ ∧
    ∀ (pref : F → L → L → Prop) (_ : IsPreferenceProfile pref) (f : F)
      (mis : L → L → Prop),
      (IsStrictOrder L mis ∧ (∀ ℓ, ℓ ≠ nullLoc → mis ℓ nullLoc)) →
      ¬ pref f (φ (fun g => if g = f then mis else pref g) f) (φ pref f)
  IsIndividuallyRational : (F → L → L → Prop) → (F → L) → Prop
  ir_iff : ∀ pref μ,
    IsIndividuallyRational pref μ ↔ IsMatching μ ∧ ParetoWeak pref μ endow
  IsParetoImprovingChain : (F → L → L → Prop) → (F → L) →
    (n : ℕ) → (Fin n → F) → (Fin n → L) → Prop
  chain_iff : ∀ pref μ n fams locs,
    IsParetoImprovingChain pref μ n fams locs ↔ 0 < n ∧
      Function.Injective fams ∧ Function.Injective locs ∧
      (∀ i0 : Fin n, i0.val = 0 → pref (fams i0) (locs i0) (μ (fams i0))) ∧
      (∀ i j : Fin n, j.val = i.val + 1 →
        CanAccommodateAlongside (locs i) (fams i)
          ((assigned μ (locs i)).erase (fams j)) ∧
        pref (fams j) (locs j) (locs i) ∧ μ (fams j) = locs i) ∧
      (∀ ilast ifirst : Fin n, ilast.val + 1 = n → ifirst.val = 0 →
        CanAccommodateAlongside (locs ilast) (fams ilast)
          ((assigned μ (locs ilast)).erase (fams ifirst)))
  IsChainEfficient : (F → L → L → Prop) → (F → L) → Prop
  chainEff_iff : ∀ pref μ, IsChainEfficient pref μ ↔
    IsMatching μ ∧ ¬ ∃ n fams locs, IsParetoImprovingChain pref μ n fams locs
  IsMechanismIR : ((F → L → L → Prop) → (F → L)) → Prop
  mechIR_iff : ∀ φ, IsMechanismIR φ ↔ IsMechanism φ ∧
    ∀ pref, IsPreferenceProfile pref → IsIndividuallyRational pref (φ pref)
  IsMechanismChainEfficient : ((F → L → L → Prop) → (F → L)) → Prop
  mechChainEff_iff : ∀ φ, IsMechanismChainEfficient φ ↔ IsMechanism φ ∧
    ∀ pref, IsPreferenceProfile pref → IsChainEfficient pref (φ pref)

/-- **Refugee matching with multidimensional knapsack constraints.** Returns the `Predicates`
bundle for finite families `F`, localities `L` with null locality `nullLoc` for the
unmatched, and dimensions `D`. Each family has a nonzero size vector `size f : D → ℕ`
(`hsize`); each locality has capacities `cap ℓ : D → WithTop ℕ` with `cap nullLoc = ⊤`
(`hnull`). Every family fits alone in some non-null locality (`hsome`). Fixed priorities
`prio ℓ` are strict orders (`IsStrictOrder`: irreflexive, transitive, total on distinct
elements) ranking first the families accommodated alone (`hprio`). The endowment `endow`
is a matching (`hendow`): every locality accommodates its `assigned` set.

The returned predicates are defined by: `CanAccommodate ℓ G` iff
`∀ d, ((∑ g ∈ G, size g d : ℕ) : WithTop ℕ) ≤ cap ℓ d`; `CanAccommodateAlongside ℓ f G`
iff `CanAccommodate ℓ (insert f G)`; `IsMatching μ` iff
`∀ ℓ, CanAccommodate ℓ (assigned μ ℓ)`; `IsPreferenceProfile pref` iff every `pref f`
is a strict order ranking `nullLoc` last; `ParetoDominates pref μ μ'` iff
`(∀ f, IsWeakPref (pref f) (μ f) (μ' f)) ∧ (∃ f, pref f (μ f) (μ' f))`;
`ParetoWeak pref μ μ'` iff `ParetoDominates pref μ μ' ∨ μ = μ'`; `IsMechanism φ` iff
`φ` maps every valid profile to a matching; `IsStrategyProof φ` iff `IsMechanism φ`
and for every valid `pref`, family `f`, and valid misreport `mis` (a strict order
ranking `nullLoc` last),
`¬ pref f (φ (fun g => if g = f then mis else pref g) f) (φ pref f)`;
`IsIndividuallyRational pref μ` iff `IsMatching μ ∧ ParetoWeak pref μ endow`;
`IsParetoImprovingChain pref μ n fams locs` iff `0 < n`, `Function.Injective fams`,
`Function.Injective locs`, and (1) `ℓ₁ ≻_{f₁} μ(f₁)` at index `0`, (2) for successive
indices, `locs i` accommodates `fams i` alongside `assigned μ (locs i)` minus `fams j`
while `locs j ≻_{fams j} locs i` with `μ (fams j) = locs i`, and (3) `locs ilast`
accommodates `fams ilast` alongside `assigned μ (locs ilast)` minus `fams ifirst`;
`IsChainEfficient pref μ` iff `IsMatching μ` with no Pareto-improving chain;
`IsMechanismIR φ` iff `IsMechanism φ` and every selected matching is individually
rational; `IsMechanismChainEfficient φ` iff `IsMechanism φ` and every selected matching
is chain-efficient.

Sources: David Delacrétaz, Scott Duke Kominers and Alexander Teytelboym, "Matching
mechanisms for refugee resettlement", American Economic Review 113 (2023), 2689–2717,
Section II (the model) and Section III.B (endowments, individual rationality,
Definitions 1–2); read in the published article.
The source takes every capacity of a locality other than the null locality to be a nonnegative
integer; allowing `⊤` for such localities generalises it.
https://doi.org/10.1257/aer.20210096 -/
def_wanted refugeeMatchingPredicates (F L D : Type*) [Fintype F] [DecidableEq F]
    [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
    (nullLoc : L) (size : F → D → ℕ) (cap : L → D → WithTop ℕ)
    (prio : L → F → F → Prop) (endow : F → L)
    (hnull : ∀ d, cap nullLoc d = ⊤)
    (hsize : ∀ f, ∃ d, size f d ≠ 0)
    (hsome : ∀ f, ∃ ℓ, ℓ ≠ nullLoc ∧
      ∀ d, ((size f d : ℕ) : WithTop ℕ) ≤ cap ℓ d)
    (hprio : ∀ ℓ, IsStrictOrder F (prio ℓ) ∧
      ∀ f g, (∀ d, ((size f d : ℕ) : WithTop ℕ) ≤ cap ℓ d) →
        ¬ (∀ d, ((size g d : ℕ) : WithTop ℕ) ≤ cap ℓ d) → prio ℓ f g)
    (hendow : ∀ ℓ, ∀ d,
      (((assigned endow ℓ).sum (fun f => size f d) : ℕ) : WithTop ℕ) ≤ cap ℓ d) :
    Predicates F L D nullLoc size cap prio endow

end MathlibExt.GameTheory.RefugeeMatchingWanted
