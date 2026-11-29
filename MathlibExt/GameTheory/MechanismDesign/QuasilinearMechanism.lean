/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import MathlibExt.GameTheory.Mechanisms.Myerson
public import MathlibExt.GameTheory.Mechanisms.Vickrey
public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
public import MathlibExt.GameTheory.MechanismDesign.SingleParameter

/-!
# Single-parameter quasilinear mechanisms

A *single-parameter environment* has bidders `i : ι`, each with a private value `vᵢ ≥ 0` per
unit of stuff, and a feasible set `X ⊆ ℝ^ι` of allocations. A sealed-bid mechanism for it,
`QuasilinearMechanism ι X`, collects a bid profile `b`, chooses a feasible allocation
`alloc b ∈ X` and a payment vector `pay b`; bidder `i` with value `v` gets the quasilinear
utility `v * alloc b i - pay b i` (Roughgarden 2013, Lecture 3, Sections 2 and 3). Values and
bids are nonnegative: the rules are functions on all of `ℝ^ι` and the utility functions are
defined at arbitrary profiles, but the predicates below quantify only over nonnegative
values and profiles.

Three properties are separate predicates:

* `QuasilinearMechanism.IsDSIC`: truthful bidding is a dominant strategy for every bidder with
  a nonnegative value, against every nonnegative profile of the other bids. For bidders
  `Fin n` it is the predicate `DSIC` of `MathlibExt.GameTheory.Mechanisms.Myerson`
  (`isDSIC_iff_dsic`). It is the instance of `IsDominantStrategyIncentiveCompatible` with the
  nonnegative values as types, outcomes (allocation, payments) and utility `v * xᵢ - pᵢ`
  (`isDSIC_iff_isDominantStrategyIncentiveCompatible`). For each fixed profile of the other
  bids it is incentive compatibility of the bidder's own-bid curves on every interval
  `[0, B]`, in the sense of `SingleParameter.IsIncentiveCompatibleOn`
  (`isDSIC_iff_forall_isIncentiveCompatibleOn`).
* `QuasilinearMechanism.IsIndividuallyRational`: a truthful bidder never gets negative
  utility. Roughgarden's DSIC includes this guarantee; here it is a separate property.
* `QuasilinearMechanism.IsNormalized`: a bid of `0` pays `0`, that is `pᵢ(0, b₋ᵢ) = 0`.

## Clause map

* Model and properties: `QuasilinearMechanism`, `QuasilinearMechanism.utility`,
  `QuasilinearMechanism.bidderAlloc`, `QuasilinearMechanism.bidderPay`,
  `QuasilinearMechanism.IsDSIC`, `QuasilinearMechanism.IsIndividuallyRational`,
  `QuasilinearMechanism.IsNormalized`, and the three characterizations of `IsDSIC` above.
* Revelation principle (dominant strategies): `quasilinearUtility`,
  `QuasilinearMechanism.toDirect`, `QuasilinearMechanism.ofStrategies`,
  `QuasilinearMechanism.toDirect_ofStrategies`, `QuasilinearMechanism.isDSIC_ofStrategies`.
* The Vickrey auction over the record, with unit vectors as allocations: `unitVectors`,
  `QuasilinearMechanism.vickrey`, `QuasilinearMechanism.vickrey_utility`,
  `QuasilinearMechanism.vickrey_isDSIC`, `QuasilinearMechanism.vickrey_isIndividuallyRational`,
  `QuasilinearMechanism.vickrey_isNormalized`.
* Nonvacuity: `QuasilinearMechanism.firstPrice`,
  `QuasilinearMechanism.firstPrice_utility_update_zero`,
  `QuasilinearMechanism.firstPrice_utility_lt`, `QuasilinearMechanism.firstPrice_not_isDSIC`.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013,
  Lecture 2 (mechanism design basics: Section 3, Claims 4.1 and 4.2, Theorem 5.1) and
  Lecture 3 (Myerson's lemma: Sections 2 and 3, Theorem 4.3).
* N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, Definition 9.15 and Proposition 9.25.
* W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", *J. Finance* 16
  (1961), 8–37.
-/

@[expose] public section

open scoped NNReal

namespace MathlibExt.GameTheory.MechanismDesign

/-- **Single-parameter quasilinear mechanism.** A sealed-bid mechanism for the
single-parameter environment with bidders `ι` and feasible set `X ⊆ ℝ^ι` of allocations: an
allocation rule `alloc`, whose value at every nonnegative bid profile lies in `X`, and a
payment rule `pay`. The bidder type is arbitrary and payments may be signed; the lecture's
finite-bidder no-subsidy setting is a special case. Bidder `i` with value `v` gets the
quasilinear utility
`v * alloc b i - pay b i` at the bid profile `b` (Roughgarden 2013, Lecture 3, Sections 2
and 3). -/
structure QuasilinearMechanism (ι : Type*) (X : Set (ι → ℝ)) where
  /-- The allocation rule: `alloc b i` is the amount given to bidder `i` at the bid profile
  `b`. -/
  alloc : (ι → ℝ) → ι → ℝ
  /-- The payment rule: `pay b i` is the payment of bidder `i` at the bid profile `b`. -/
  pay : (ι → ℝ) → ι → ℝ
  /-- Feasibility: at every nonnegative bid profile the allocation lies in `X`. -/
  alloc_mem : ∀ b : ι → ℝ, (∀ i, 0 ≤ b i) → alloc b ∈ X

/-- **Quasilinear utility of an outcome.** For bidder `i` with nonnegative value `v` and an
outcome `o = (x, p)`, an allocation `x` and a payment vector `p`, the utility
`v * x i - p i`. -/
def quasilinearUtility {ι : Type*} (i : ι) (v : ℝ≥0) (o : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  (v : ℝ) * o.1 i - o.2 i

/-- **Unit vectors.** The allocations `Pi.single i 1` that give one unit to a single bidder
`i` and nothing to the others. -/
def unitVectors (ι : Type*) [DecidableEq ι] : Set (ι → ℝ) :=
  Set.range fun i : ι => (Pi.single i (1 : ℝ) : ι → ℝ)

namespace QuasilinearMechanism

section General

variable {ι : Type*} {X : Set (ι → ℝ)}

/-- **Utility.** The quasilinear utility `v * alloc b i - pay b i` of bidder `i` with value
`v` at the bid profile `b`. -/
def utility (M : QuasilinearMechanism ι X) (i : ι) (v : ℝ) (b : ι → ℝ) : ℝ :=
  v * M.alloc b i - M.pay b i

/-- **Direct mechanism on nonnegative types.** The outcome (allocation, payments) of `M` when
the bidders report the nonnegative values `θ`. -/
def toDirect (M : QuasilinearMechanism ι X) (θ : ι → ℝ≥0) : (ι → ℝ) × (ι → ℝ) :=
  (M.alloc fun j => (θ j : ℝ), M.pay fun j => (θ j : ℝ))

/-- **Direct mechanism of an indirect one.** Bidder `i` chooses an action in `A i`; the action
profile `a` leads to the outcome `g a`, a feasible allocation `(g a).1 ∈ X` and a payment
vector `(g a).2`; and `s i v` is the action of bidder `i` with value `v`. The direct mechanism
asks for values and plays `s` on the bidders' behalf: at the bid profile `b` its outcome is
`g (fun j => s j (b j).toNNReal)`, so a negative bid is read as `0`. -/
noncomputable def ofStrategies {A : ι → Type*} (g : (∀ i, A i) → (ι → ℝ) × (ι → ℝ))
    (hg : ∀ a, (g a).1 ∈ X) (s : ∀ i, ℝ≥0 → A i) : QuasilinearMechanism ι X where
  alloc b := (g fun j => s j (b j).toNNReal).1
  pay b := (g fun j => s j (b j).toNNReal).2
  alloc_mem _ _ := hg _

/-- **The direct mechanism reproduces the outcomes.** On every profile `θ` of nonnegative
values, `ofStrategies g hg s` has the outcome `g (fun j => s j (θ j))` of the indirect
mechanism played with the strategies `s`. -/
theorem toDirect_ofStrategies {A : ι → Type*} (g : (∀ i, A i) → (ι → ℝ) × (ι → ℝ))
    (hg : ∀ a, (g a).1 ∈ X) (s : ∀ i, ℝ≥0 → A i) (θ : ι → ℝ≥0) :
    (ofStrategies g hg s).toDirect θ = g fun j => s j (θ j) := by
  change ((g fun j => s j (Real.toNNReal ((θ j : ℝ≥0) : ℝ))).1,
      (g fun j => s j (Real.toNNReal ((θ j : ℝ≥0) : ℝ))).2) = g fun j => s j (θ j)
  simp only [Real.toNNReal_coe]

variable [DecidableEq ι]

/-- **Own-bid allocation curve.** The allocation `xᵢ(z, b₋ᵢ)` of bidder `i` as a function of
its bid `z`, the other bids fixed at `b` (the entry `b i` is ignored). -/
def bidderAlloc (M : QuasilinearMechanism ι X) (i : ι) (b : ι → ℝ) (z : ℝ) : ℝ :=
  M.alloc (Function.update b i z) i

/-- **Own-bid payment curve.** The payment `pᵢ(z, b₋ᵢ)` of bidder `i` as a function of its
bid `z`, the other bids fixed at `b` (the entry `b i` is ignored). -/
def bidderPay (M : QuasilinearMechanism ι X) (i : ι) (b : ι → ℝ) (z : ℝ) : ℝ :=
  M.pay (Function.update b i z) i

/-- **Dominant-strategy incentive compatibility.** For every bidder `i`, every value `v ≥ 0`,
every bid `b' ≥ 0` and every nonnegative profile `b` of the other bids (its entry `b i` is
overwritten), bidding `b'` gives bidder `i` no more utility than bidding `v`. This is
Roughgarden's DSIC condition without its individual-rationality half, which is the separate
predicate `IsIndividuallyRational` (Roughgarden 2013, Lecture 2, Theorem 5.1 (1) and
Lecture 3, Section 5). -/
def IsDSIC (M : QuasilinearMechanism ι X) : Prop :=
  ∀ (i : ι) (v b' : ℝ) (b : ι → ℝ), 0 ≤ v → 0 ≤ b' → (∀ j, 0 ≤ b j) →
    M.utility i v (Function.update b i b') ≤ M.utility i v (Function.update b i v)

/-- **Individual rationality.** A truthful bidder never gets negative utility: for every
bidder `i`, every value `v ≥ 0` and every nonnegative profile `b` of the other bids,
`0 ≤ v * xᵢ(v, b₋ᵢ) - pᵢ(v, b₋ᵢ)` (Roughgarden 2013, Lecture 2, Claim 4.2 and
Theorem 5.1 (1)). -/
def IsIndividuallyRational (M : QuasilinearMechanism ι X) : Prop :=
  ∀ (i : ι) (v : ℝ) (b : ι → ℝ), 0 ≤ v → (∀ j, 0 ≤ b j) →
    0 ≤ M.utility i v (Function.update b i v)

/-- **Normalization.** A bidder who bids `0` pays `0`: `pᵢ(0, b₋ᵢ) = 0` for every bidder `i`
and every nonnegative profile `b` of the other bids (the normalization of Roughgarden 2013,
Lecture 3, Theorem 4.3 (b)). -/
def IsNormalized (M : QuasilinearMechanism ι X) : Prop :=
  ∀ (i : ι) (b : ι → ℝ), (∀ j, 0 ≤ b j) → M.pay (Function.update b i 0) i = 0

/-- **DSIC is the `DSIC` predicate for bidders `Fin n`.** `IsDSIC` agrees with the predicate
`DSIC` of `MathlibExt.GameTheory.Mechanisms.Myerson` applied to the allocation and payment
rules. -/
theorem isDSIC_iff_dsic {n : ℕ} {X : Set (Fin n → ℝ)} (M : QuasilinearMechanism (Fin n) X) :
    M.IsDSIC ↔ _root_.DSIC M.alloc M.pay := by
  exact Iff.rfl

/-- **DSIC on intervals.** `M` is DSIC iff for every bidder `i` and every nonnegative profile
`b` of the other bids, the own-bid curves `bidderAlloc i b` and `bidderPay i b` form a
mechanism that is incentive compatible on every interval `[0, B]` in the sense of
`SingleParameter.IsIncentiveCompatibleOn`: the multi-bidder property reduces to the
one-bidder property with the other bids fixed. -/
theorem isDSIC_iff_forall_isIncentiveCompatibleOn (M : QuasilinearMechanism ι X) :
    M.IsDSIC ↔ ∀ (i : ι) (b : ι → ℝ), (∀ j, 0 ≤ b j) → ∀ B : ℝ,
      SingleParameter.IsIncentiveCompatibleOn (M.bidderAlloc i b) (M.bidderPay i b) 0 B := by
  constructor
  · intro h i b hb B s hs t ht
    exact h i t s b ht.1 hs.1 hb
  · intro h i v b' b hv hb' hb
    exact h i b hb (max v b') b' ⟨hb', le_max_right _ _⟩ v ⟨hv, le_max_left _ _⟩

/-- **DSIC as strategy-proofness of the direct mechanism.** With the nonnegative values as
types, outcomes (allocation, payments) and utility `quasilinearUtility`, `M` is DSIC iff its
direct mechanism `M.toDirect` is dominant-strategy incentive compatible in the sense of
`IsDominantStrategyIncentiveCompatible`. -/
theorem isDSIC_iff_isDominantStrategyIncentiveCompatible (M : QuasilinearMechanism ι X) :
    M.IsDSIC ↔ IsDominantStrategyIncentiveCompatible quasilinearUtility M.toDirect := by
  constructor
  · intro h i θ θi'
    have hupd : (fun j => ((Function.update θ i θi' j : ℝ≥0) : ℝ))
        = Function.update (fun j => ((θ j : ℝ≥0) : ℝ)) i ((θi' : ℝ≥0) : ℝ) := by
      funext j
      by_cases hj : j = i
      · rw [hj]
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
    have hle := h i ((θ i : ℝ≥0) : ℝ) ((θi' : ℝ≥0) : ℝ) (fun j => ((θ j : ℝ≥0) : ℝ))
      (θ i).coe_nonneg θi'.coe_nonneg (fun j => (θ j).coe_nonneg)
    rw [Function.update_eq_self] at hle
    change M.utility i ((θ i : ℝ≥0) : ℝ)
        (fun j => ((Function.update θ i θi' j : ℝ≥0) : ℝ)) ≤
      M.utility i ((θ i : ℝ≥0) : ℝ) (fun j => ((θ j : ℝ≥0) : ℝ))
    rw [hupd]
    exact hle
  · intro H i v b' b hv hb' hb
    have hval : ((Function.update (fun j => (b j).toNNReal) i v.toNNReal i : ℝ≥0) : ℝ) = v := by
      rw [Function.update_self]
      exact Real.coe_toNNReal v hv
    have hfun1 : (fun j => ((Function.update (fun j => (b j).toNNReal) i v.toNNReal j : ℝ≥0) : ℝ))
        = Function.update b i v := by
      funext j
      by_cases hj : j = i
      · rw [hj]
        simp only [Function.update_self]
        exact Real.coe_toNNReal v hv
      · simp only [Function.update_of_ne hj]
        exact Real.coe_toNNReal _ (hb j)
    have hfun2 : (fun j => ((Function.update
        (Function.update (fun j => (b j).toNNReal) i v.toNNReal)
          i (b'.toNNReal) j : ℝ≥0) : ℝ)) = Function.update b i b' := by
      funext j
      by_cases hj : j = i
      · rw [hj]
        simp only [Function.update_self]
        exact Real.coe_toNNReal b' hb'
      · simp only [Function.update_of_ne hj]
        exact Real.coe_toNNReal _ (hb j)
    have hle := H i (Function.update (fun j => (b j).toNNReal) i v.toNNReal) (b'.toNNReal)
    have hle' : M.utility i ((Function.update (fun j => (b j).toNNReal) i v.toNNReal i : ℝ≥0) : ℝ)
        (fun j => ((Function.update (Function.update (fun j => (b j).toNNReal) i v.toNNReal)
          i (b'.toNNReal) j : ℝ≥0) : ℝ)) ≤
        M.utility i ((Function.update (fun j => (b j).toNNReal) i v.toNNReal i : ℝ≥0) : ℝ)
        (fun j => ((Function.update (fun j => (b j).toNNReal) i v.toNNReal j : ℝ≥0) : ℝ)) := hle
    rw [hval, hfun1, hfun2] at hle'
    exact hle'

/-- **Revelation principle for single-parameter quasilinear mechanisms (dominant
strategies).** If the strategies `s` form a profile of dominant strategies of the indirect
mechanism `g` for the quasilinear utilities of nonnegative values, then the direct mechanism
`ofStrategies g hg s`, which reproduces the outcomes of `g` under `s`
(`toDirect_ofStrategies`), is DSIC (Nisan 2007, Proposition 9.25, through
`revelationPrinciple_dominantStrategy`). -/
theorem isDSIC_ofStrategies {A : ι → Type*} (g : (∀ i, A i) → (ι → ℝ) × (ι → ℝ))
    (hg : ∀ a, (g a).1 ∈ X) (s : ∀ i, ℝ≥0 → A i)
    (hs : IsDominantStrategyProfile quasilinearUtility g s) :
    (ofStrategies g hg s).IsDSIC := by
  rw [isDSIC_iff_isDominantStrategyIncentiveCompatible]
  have h := revelationPrinciple_dominantStrategy hs
  have hfun : (ofStrategies g hg s).toDirect = fun θ => g fun j => s j (θ j) :=
    funext fun θ => toDirect_ofStrategies g hg s θ
  rw [hfun]
  exact h

end General

section Auctions

/-- **The Vickrey auction as a quasilinear mechanism.** With a positive number of bidders
`Fin n`, the item goes
to `vickreyWinner b`, the least index among the highest bids, who pays `vickreyPrice b`, the
highest other bid (`0` if there is no other bidder); every other bidder gets nothing and pays
nothing. Every allocation is a unit vector. -/
noncomputable def vickrey (n : ℕ) [Nonempty (Fin n)] :
    QuasilinearMechanism (Fin n) (unitVectors (Fin n)) where
  alloc b := Pi.single (vickreyWinner b) 1
  pay b := Pi.single (vickreyWinner b) (vickreyPrice b)
  alloc_mem b _ := ⟨vickreyWinner b, rfl⟩

/-- **Vickrey utilities.** The utility of bidder `i` with value `v` at the bid profile `b` in
`vickrey n` is `vickreyUtility v b i`: `v - vickreyPrice b` for the winner, `0` for the
others. -/
theorem vickrey_utility {n : ℕ} [Nonempty (Fin n)] (i : Fin n) (v : ℝ) (b : Fin n → ℝ) :
    (vickrey n).utility i v b = vickreyUtility v b i := by
  change v * (Pi.single (vickreyWinner b) (1 : ℝ) : Fin n → ℝ) i
      - (Pi.single (vickreyWinner b) (vickreyPrice b) : Fin n → ℝ) i
    = if vickreyWinner b = i then v - vickreyPrice b else 0
  by_cases h : vickreyWinner b = i
  · rw [h, Pi.single_eq_same, Pi.single_eq_same, ite_eq_left rfl]
    ring
  · rw [Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne (Ne.symm h), ite_eq_right h]
    ring

/-- **The winner's bid is maximal.** Every bid is at most the bid of `vickreyWinner b`. -/
theorem vickreyWinner_max {n : ℕ} [Nonempty (Fin n)] (b : Fin n → ℝ) (j : Fin n) :
    b j ≤ b (vickreyWinner b) := by
  have hm : vickreyWinner b ∈ Finset.univ.filter (fun k => ∀ j, b j ≤ b k) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hm).2 j

/-- **Sole positive bidder wins.** If every other bidder bids `0` and bidder `i` bids `z > 0`,
then `i` is the winner `vickreyWinner (Function.update 0 i z)`. -/
theorem vickreyWinner_update_zero {n : ℕ} [Nonempty (Fin n)] (i : Fin n) {z : ℝ}
    (hz : 0 < z) : vickreyWinner (Function.update 0 i z) = i := by
  by_contra hne
  have h1 : (Function.update (0 : Fin n → ℝ) i z)
      (vickreyWinner (Function.update 0 i z)) = 0 := by
    simp only [Function.update_of_ne hne, Pi.zero_apply]
  have h2 : (Function.update (0 : Fin n → ℝ) i z) i = z := Function.update_self _ _ _
  have h3 := vickreyWinner_max (Function.update 0 i z) i
  rw [h2, h1] at h3
  exact absurd h3 (not_le_of_gt hz)

/-- **Zero other bids mean a zero price.** If every bid other than the winner's is `0`, the
Vickrey price is `0`. -/
theorem vickreyPrice_eq_zero_of_forall_eq_zero {n : ℕ} [Nonempty (Fin n)] (b : Fin n → ℝ)
    (h : ∀ j, j ≠ vickreyWinner b → b j = 0) : vickreyPrice b = 0 := by
  have hall : ∀ y ∈ ((Finset.univ.erase (vickreyWinner b)).image b), y = 0 := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact h j (Finset.mem_erase.mp hj).1
  unfold vickreyPrice
  by_cases hne : ((Finset.univ.erase (vickreyWinner b)).image b).Nonempty
  · rw [dite_eq_left hne]
    exact hall _ (Finset.max'_mem _ hne)
  · rw [dite_eq_right hne]

/-- **Price against zero bids.** If every other bidder bids `0` and bidder `i` bids `z > 0`,
the Vickrey price at `Function.update 0 i z` is `0`. -/
theorem vickreyPrice_update_zero {n : ℕ} [Nonempty (Fin n)] (i : Fin n) {z : ℝ}
    (hz : 0 < z) : vickreyPrice (Function.update 0 i z) = 0 := by
  have hwin : vickreyWinner (Function.update 0 i z) = i := vickreyWinner_update_zero i hz
  apply vickreyPrice_eq_zero_of_forall_eq_zero
  intro j hj
  rw [hwin] at hj
  simp only [Function.update_of_ne hj, Pi.zero_apply]

/-- **The Vickrey auction is DSIC** for any positive number of bidders:
`vickrey_truthful_dominant` restated over the record (Vickrey 1961; Roughgarden 2013,
Lecture 2, Claim 4.1). -/
theorem vickrey_isDSIC {n : ℕ} [Nonempty (Fin n)] : (vickrey n).IsDSIC := by
  by_cases hn1 : n = 1
  · subst hn1
    intro i v b' b hv hb' hb
    have hwin : ∀ c : Fin 1 → ℝ, vickreyWinner c = i := fun c => Subsingleton.elim _ _
    have hprice : ∀ c : Fin 1 → ℝ, vickreyPrice c = 0 := by
      intro c
      apply vickreyPrice_eq_zero_of_forall_eq_zero
      intro j hj
      exact absurd (Subsingleton.elim j (vickreyWinner c)) hj
    have hutil : ∀ c : Fin 1 → ℝ, vickreyUtility v c i = v := by
      intro c
      unfold vickreyUtility
      rw [ite_eq_left (hwin c), hprice c, sub_zero]
    have e : vickreyUtility v (Function.update b i b') i
        = vickreyUtility v (Function.update b i v) i := by rw [hutil, hutil]
    rw [vickrey_utility, vickrey_utility]
    exact le_of_eq e
  · intro i v b' b hv hb' hb
    have hn : 2 ≤ n := by
      have hlt := i.isLt
      omega
    have h := vickrey_truthful_dominant hn i v (Function.update b i b')
    rw [Function.update_idem] at h
    rw [vickrey_utility, vickrey_utility]
    exact h

/-- **The Vickrey auction is individually rational** for any positive number of bidders:
`vickrey_ir` restated over the record (Roughgarden 2013, Lecture 2, Claim 4.2). -/
theorem vickrey_isIndividuallyRational {n : ℕ} [Nonempty (Fin n)] :
    (vickrey n).IsIndividuallyRational := by
  by_cases hn1 : n = 1
  · subst hn1
    intro i v b hv hb
    have hwin : ∀ c : Fin 1 → ℝ, vickreyWinner c = i := fun c => Subsingleton.elim _ _
    have hprice : ∀ c : Fin 1 → ℝ, vickreyPrice c = 0 := by
      intro c
      apply vickreyPrice_eq_zero_of_forall_eq_zero
      intro j hj
      exact absurd (Subsingleton.elim j (vickreyWinner c)) hj
    have hutil : ∀ c : Fin 1 → ℝ, vickreyUtility v c i = v := by
      intro c
      unfold vickreyUtility
      rw [ite_eq_left (hwin c), hprice c, sub_zero]
    rw [vickrey_utility, hutil]
    exact hv
  · intro i v b hv hb
    have hn : 2 ≤ n := by
      have hlt := i.isLt
      omega
    rw [vickrey_utility]
    exact vickrey_ir hn i hv b

/-- **The Vickrey auction is normalized:** with a positive number of bidders, a bidder who
bids `0` against nonnegative bids pays `0`. -/
theorem vickrey_isNormalized {n : ℕ} [Nonempty (Fin n)] : (vickrey n).IsNormalized := by
  intro i b hb
  change (Pi.single (vickreyWinner (Function.update b i 0))
      (vickreyPrice (Function.update b i 0)) : Fin n → ℝ) i = 0
  by_cases h : vickreyWinner (Function.update b i 0) = i
  · have h0 : (Function.update b i 0) (vickreyWinner (Function.update b i 0)) = 0 := by
      rw [h]
      exact Function.update_self _ _ _
    have hprice : vickreyPrice (Function.update b i 0) = 0 := by
      apply vickreyPrice_eq_zero_of_forall_eq_zero
      intro j hj
      have hle : (Function.update b i 0) j ≤ 0 := by
        have hmax := vickreyWinner_max (Function.update b i 0) j
        rw [h0] at hmax
        exact hmax
      have hge : 0 ≤ (Function.update b i 0) j := by
        by_cases hji : j = i
        · rw [hji, Function.update_self]
        · rw [Function.update_of_ne hji]
          exact hb j
      exact le_antisymm hle hge
    rw [h, Pi.single_eq_same]
    exact hprice
  · exact Pi.single_eq_of_ne (Ne.symm h) _

/-- **The first-price auction as a quasilinear mechanism.** With a positive number of bidders
`Fin n`, the item goes to `vickreyWinner b`, the least index among the highest bids, who pays
its own bid;
every other bidder gets nothing and pays nothing. Every allocation is a unit vector. -/
noncomputable def firstPrice (n : ℕ) [Nonempty (Fin n)] :
    QuasilinearMechanism (Fin n) (unitVectors (Fin n)) where
  alloc b := Pi.single (vickreyWinner b) 1
  pay b := Pi.single (vickreyWinner b) (b (vickreyWinner b))
  alloc_mem b _ := ⟨vickreyWinner b, rfl⟩

/-- **First-price utility against zero bids.** If every other bidder bids `0` and bidder
`i` bids `z > 0`, the utility of `i` with value `v` is `v - z` (the proof shows `i` wins
and pays `z`). -/
theorem firstPrice_utility_update_zero {n : ℕ} [Nonempty (Fin n)] (i : Fin n) (v : ℝ) {z : ℝ}
    (hz : 0 < z) : (firstPrice n).utility i v (Function.update 0 i z) = v - z := by
  have hwin : vickreyWinner (Function.update 0 i z) = i := vickreyWinner_update_zero i hz
  change v * (Pi.single (vickreyWinner (Function.update 0 i z)) (1 : ℝ) : Fin n → ℝ) i
      - (Pi.single (vickreyWinner (Function.update 0 i z))
        ((Function.update (0 : Fin n → ℝ) i z)
          (vickreyWinner (Function.update 0 i z))) : Fin n → ℝ) i
    = v - z
  rw [hwin, Pi.single_eq_same, Pi.single_eq_same, Function.update_self]
  ring

/-- **Underbidding pays in the first-price auction.** A bidder with value `1` facing zero
bids gets strictly less utility from bidding its value than from bidding `1 / 2`. -/
theorem firstPrice_utility_lt {n : ℕ} [Nonempty (Fin n)] (i : Fin n) :
    (firstPrice n).utility i 1 (Function.update 0 i 1) <
      (firstPrice n).utility i 1 (Function.update 0 i (1 / 2)) := by
  rw [firstPrice_utility_update_zero i 1 zero_lt_one,
    firstPrice_utility_update_zero i 1 (by positivity : (0 : ℝ) < 1 / 2)]
  linarith

/-- **The first-price auction is not DSIC**, for any positive number of bidders: a bidder
with value `1` facing zero opposing bids can gain by bidding `1 / 2` instead
(`firstPrice_utility_lt`; Roughgarden 2013, Lecture 2, Sections 3 and 4, the remark after
Claim 4.1). -/
theorem firstPrice_not_isDSIC {n : ℕ} [Nonempty (Fin n)] : ¬ (firstPrice n).IsDSIC := by
  intro h
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
  have hlt := firstPrice_utility_lt i
  have hle := h i 1 (1 / 2) 0 (by positivity) (by positivity) (fun j => by simp)
  exact absurd hle (not_le_of_gt hlt)

end Auctions

end QuasilinearMechanism

end MathlibExt.GameTheory.MechanismDesign
