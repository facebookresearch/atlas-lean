/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExchangeEquilibriumExistence
public import Domains.Economics.FirstWelfare
public import Domains.Economics.Consumer.BudgetExhaustion

@[expose] public section

/-!
# Competitive equilibrium from a Marshallian demand selection

The existence theorem
`ExchangeEquilibriumExistence.ExchangeEconomy.exists_isFreeDisposalEquilibrium`
(Gale–Nikaido–Debreu) is stated for an exchange economy in demand form: demands are given
functions of normalized prices, assumed continuous on the closed price simplex and to exhaust the
budget there. This file derives existence of a genuine consumer-form competitive equilibrium,
the canonical `ExchangeEconomy.IsWalrasianEquilibrium` of `Domains.Economics.FirstWelfare`, from
preferences:

* every consumer's utility is locally nonsatiated on the nonnegative orthant;
* `d i p` is a *selection* of consumer `i`'s Marshallian demand correspondence: at every
  normalized price `p` it maximizes `utility i` over the nonnegative bundles costing at most
  the endowment value `p ⬝ᵥ endowment i` (it is one maximizer; uniqueness is not assumed);
* each selection `d i` is continuous on the closed price simplex.

Budget exhaustion is not assumed: it is derived from local nonsatiation
(`Consumer.dotProduct_eq_of_isMarshallianDemand`). The free-disposal equilibrium of the
associated demand-form economy `toDemandForm` then gives a Walrasian equilibrium: no good is in
excess demand, so the selected allocation is feasible, and a good with positive price is not in
excess supply, so it clears.

No sign condition on endowments is assumed. The selection hypothesis already forces each
endowment value `p ⬝ᵥ endowment i` to be nonnegative on the simplex
(`dotProduct_endowment_nonneg_of_isMarshallianDemand`), since a nonnegative bundle costing at
most that value exists. The hypothesis is demanding at the simplex boundary: if a good has
price zero and adding any positive amount of it raises a consumer's utility at every bundle, that
consumer has no demand at that price, so no such selection exists (the exercises check this for
utility `y₁` at prices `(1, 0)`). The open-simplex boundary condition of
Mas-Colell–Whinston–Green, Proposition 17.C.1, is not treated here.

## Main results

* `ExchangeEconomy.isWalrasianEquilibrium_of_isFreeDisposalEquilibrium`: a free-disposal
  equilibrium of the demand form of a Marshallian selection is a Walrasian equilibrium.
* `ExchangeEconomy.exists_isWalrasianEquilibrium_of_isMarshallianSelection`: existence of a
  Walrasian equilibrium at normalized prices, with the selected demands as the allocation.
* `ExchangeEconomy.exists_pos_isWalrasianEquilibrium_of_isMarshallianSelection`: with strict
  excess demand for every free good, existence at strictly positive prices with exact clearing.
* `ExchangeEconomy.exists_isWalrasianEquilibrium_isParetoEfficient_of_isMarshallianSelection`:
  under the same hypotheses, some normalized price gives a Walrasian equilibrium whose
  selected-demand allocation is Pareto efficient (first welfare theorem).

## References

* D. Gale, *The law of supply and demand*, Math. Scand. 3 (1955), 155–169.
* H. Nikaido, *On the classical multilateral exchange problem*, Metroeconomica 8 (1956), 135–145.
* G. Debreu, *Market equilibrium*, Proc. Natl. Acad. Sci. USA 42 (1956), 876–878.
* A. Mas-Colell, M. D. Whinston, J. R. Green, *Microeconomic Theory*, Oxford University Press
  (1995), Definition 3.B.3, Proposition 3.D.2 (Walras' law for one consumer), Sections 17.B–17.C.
-/

namespace MathlibExt.Economics.ExchangeEconomy

open MathlibExt.Economics.ExchangeEquilibriumExistence (priceSimplex)

/-- The demand predicate of `IsWalrasianEquilibrium` on the orthant `{z | 0 ≤ z}` agrees with the
consumer-theory predicate `MathlibExt.Economics.Consumer.IsMarshallianDemand` on the coordinatewise
orthant. -/
theorem isMarshallianDemand_orthant_iff {L : Type*} [Fintype L] {u : (L → ℝ) → ℝ}
    {p : L → ℝ} {w : ℝ} {x : L → ℝ} :
    _root_.Economics.Consumer.IsMarshallianDemand u {z | 0 ≤ z} p w x ↔
      MathlibExt.Economics.Consumer.IsMarshallianDemand u {z | ∀ l, 0 ≤ z l} p w x :=
  Iff.rfl

/-- Budget exhaustion at endowment wealth: a Marshallian demand on the nonnegative orthant of a
locally nonsatiated utility at wealth `p ⬝ᵥ e` costs exactly `p ⬝ᵥ e`. -/
theorem dotProduct_eq_dotProduct_of_isMarshallianDemand {L : Type*} [Fintype L]
    {u : (L → ℝ) → ℝ} {p e x : L → ℝ}
    (hu : MathlibExt.Economics.Consumer.LocallyNonsatiated u {z | 0 ≤ z})
    (hx : _root_.Economics.Consumer.IsMarshallianDemand u {z | 0 ≤ z} p (p ⬝ᵥ e) x) :
    p ⬝ᵥ x = p ⬝ᵥ e :=
  MathlibExt.Economics.Consumer.dotProduct_eq_of_isMarshallianDemand hu hx

/-- At nonnegative prices, a Marshallian demand on the nonnegative orthant at wealth `p ⬝ᵥ e`
exists only if that wealth is nonnegative. -/
theorem dotProduct_endowment_nonneg_of_isMarshallianDemand {L : Type*} [Fintype L]
    {u : (L → ℝ) → ℝ} {p e x : L → ℝ} (hp : 0 ≤ p)
    (hx : _root_.Economics.Consumer.IsMarshallianDemand u {z | 0 ≤ z} p (p ⬝ᵥ e) x) :
    0 ≤ p ⬝ᵥ e := by
  have hx0 : 0 ≤ x := hx.1.1
  have hval : 0 ≤ p ⬝ᵥ x := Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (hx0 l)
  exact hval.trans hx.1.2

/-- The demand-form economy of a demand selection `d`: the endowments of `E`, with `d i p` the
bundle demanded by consumer `i` at prices `p`. -/
def toDemandForm {I L : Type*} (E : ExchangeEconomy I L) (d : I → (L → ℝ) → L → ℝ) :
    ExchangeEquilibriumExistence.ExchangeEconomy I L where
  endowment := E.endowment
  demand := d

/-- Aggregate excess demand of the demand form: total selected demand minus total endowment. -/
theorem excessDemand_toDemandForm {I L : Type*} [Fintype I] (E : ExchangeEconomy I L)
    (d : I → (L → ℝ) → L → ℝ) (p : L → ℝ) :
    (E.toDemandForm d).excessDemand p = ∑ i, d i p - ∑ i, E.endowment i := by
  simp only [ExchangeEquilibriumExistence.ExchangeEconomy.excessDemand, toDemandForm,
    Finset.sum_sub_distrib]

/-- **Bridge from free disposal to Walrasian equilibrium.** Let `E` be an exchange economy with
finitely many consumers and goods and `d` a demand schedule. If, at the price `p`, each `d i p`
maximizes `utility i` over the nonnegative bundles costing at most `p ⬝ᵥ endowment i`, and `p` is
a free-disposal equilibrium of the demand form `E.toDemandForm d` (normalized, no good in excess
demand, every good in excess supply free), then `p` and the allocation `fun i => d i p` form a
Walrasian equilibrium of `E`. No local nonsatiation or continuity is assumed. -/
theorem isWalrasianEquilibrium_of_isFreeDisposalEquilibrium {I L : Type*} [Fintype I]
    [Fintype L] (E : ExchangeEconomy I L) (d : I → (L → ℝ) → L → ℝ) {p : L → ℝ}
    (hd : ∀ i, _root_.Economics.Consumer.IsMarshallianDemand (E.utility i) {z | 0 ≤ z} p
      (p ⬝ᵥ E.endowment i) (d i p))
    (hp : (E.toDemandForm d).IsFreeDisposalEquilibrium p) :
    E.IsWalrasianEquilibrium p (fun i => d i p) := by
  obtain ⟨⟨hp0, hp1⟩, hle, hslack⟩ := hp
  have hz : ∀ l, (E.toDemandForm d).excessDemand p l =
      (∑ i, d i p) l - (∑ i, E.endowment i) l := by
    intro l
    rw [excessDemand_toDemandForm, Pi.sub_apply]
  refine ⟨fun l => hp0 l, ?_, ⟨fun i => (hd i).1.1, fun l => ?_⟩, fun l hl => ?_, hd⟩
  · intro h
    rw [h] at hp1
    simp at hp1
  · have h := hle l
    rw [hz] at h
    exact sub_nonpos.mp h
  · have h := hle l
    rw [hz] at h
    by_contra hne
    have hlt : (E.toDemandForm d).excessDemand p l < 0 := by
      rw [hz]
      exact sub_neg.mpr (lt_of_le_of_ne (sub_nonpos.mp h) hne)
    have h0 := hslack l hlt
    linarith

/-- **Existence of competitive equilibrium from a Marshallian selection.** Let `E` be an exchange
economy with finitely many consumers and finitely many, at least one, goods. Assume:
every utility is locally nonsatiated on the nonnegative orthant; for every consumer `i` and every
`p` in the closed price simplex, `d i p` maximizes `utility i` over the nonnegative bundles
costing at most `p ⬝ᵥ endowment i`; and each `d i` is continuous on the closed price simplex.
Then there exists a price `p` in the price simplex such that `p` and the allocation
`fun i => d i p` form a Walrasian equilibrium of `E`. No sign condition on endowments is
assumed. -/
theorem exists_isWalrasianEquilibrium_of_isMarshallianSelection {I L : Type*} [Fintype I]
    [Fintype L] [Nonempty L] (E : ExchangeEconomy I L) (d : I → (L → ℝ) → L → ℝ)
    (hLNS : ∀ i, MathlibExt.Economics.Consumer.LocallyNonsatiated (E.utility i) {z | 0 ≤ z})
    (hd : ∀ i, ∀ p ∈ priceSimplex L, _root_.Economics.Consumer.IsMarshallianDemand
      (E.utility i) {z | 0 ≤ z} p (p ⬝ᵥ E.endowment i) (d i p))
    (hcont : ∀ i, ContinuousOn (d i) (priceSimplex L)) :
    ∃ p ∈ priceSimplex L, E.IsWalrasianEquilibrium p (fun i => d i p) := by
  have hbudget : ∀ i, ∀ p ∈ priceSimplex L,
      ∑ l, p l * (E.toDemandForm d).demand i p l =
        ∑ l, p l * (E.toDemandForm d).endowment i l :=
    fun i p hp => dotProduct_eq_dotProduct_of_isMarshallianDemand (hLNS i) (hd i p hp)
  obtain ⟨p, hp⟩ :=
    ExchangeEquilibriumExistence.ExchangeEconomy.exists_isFreeDisposalEquilibrium
      (E.toDemandForm d) hcont hbudget
  exact ⟨p, hp.1,
    isWalrasianEquilibrium_of_isFreeDisposalEquilibrium E d (fun i => hd i p hp.1) hp⟩

/-- **Existence at strictly positive prices with exact clearing.** Let `E` be an exchange
economy with finitely many consumers and finitely many, at least one, goods. Assume: every
utility is locally nonsatiated on the nonnegative orthant; for every consumer `i` and every `p`
in the closed price simplex, `d i p` maximizes `utility i` over the nonnegative bundles costing
at most `p ⬝ᵥ endowment i`; each `d i` is continuous on the closed price simplex; and at every
`p` in the simplex, each good with price zero is in strict aggregate excess demand. Then there
exists a strictly positive price `p` in the simplex such that `p` and the allocation
`fun i => d i p` form a Walrasian equilibrium of `E` and total selected demand equals total
endowment. -/
theorem exists_pos_isWalrasianEquilibrium_of_isMarshallianSelection {I L : Type*} [Fintype I]
    [Fintype L] [Nonempty L] (E : ExchangeEconomy I L) (d : I → (L → ℝ) → L → ℝ)
    (hLNS : ∀ i, MathlibExt.Economics.Consumer.LocallyNonsatiated (E.utility i) {z | 0 ≤ z})
    (hd : ∀ i, ∀ p ∈ priceSimplex L, _root_.Economics.Consumer.IsMarshallianDemand
      (E.utility i) {z | 0 ≤ z} p (p ⬝ᵥ E.endowment i) (d i p))
    (hcont : ∀ i, ContinuousOn (d i) (priceSimplex L))
    (hdes : ∀ p ∈ priceSimplex L, ∀ l, p l = 0 → (∑ i, E.endowment i) l < (∑ i, d i p) l) :
    ∃ p ∈ priceSimplex L, (∀ l, 0 < p l) ∧ E.IsWalrasianEquilibrium p (fun i => d i p) ∧
      ∑ i, d i p = ∑ i, E.endowment i := by
  have hbudget : ∀ i, ∀ p ∈ priceSimplex L,
      ∑ l, p l * (E.toDemandForm d).demand i p l =
        ∑ l, p l * (E.toDemandForm d).endowment i l :=
    fun i p hp => dotProduct_eq_dotProduct_of_isMarshallianDemand (hLNS i) (hd i p hp)
  have hdes' : ∀ p ∈ priceSimplex L, ∀ l, p l = 0 → 0 < (E.toDemandForm d).excessDemand p l := by
    intro p hp l hl
    rw [excessDemand_toDemandForm, Pi.sub_apply]
    exact sub_pos.mpr (hdes p hp l hl)
  obtain ⟨p, hp, hpos, hz⟩ :=
    ExchangeEquilibriumExistence.ExchangeEconomy.exists_excessDemand_eq_zero
      (E.toDemandForm d) hcont hbudget hdes'
  have hfd : (E.toDemandForm d).IsFreeDisposalEquilibrium p := by
    refine ⟨hp, fun l => ?_, fun l hl => ?_⟩
    · rw [hz]
      exact le_rfl
    · rw [hz] at hl
      exact absurd hl (lt_irrefl _)
  refine ⟨p, hp, hpos,
    isWalrasianEquilibrium_of_isFreeDisposalEquilibrium E d (fun i => hd i p hp) hfd, ?_⟩
  rw [excessDemand_toDemandForm] at hz
  exact sub_eq_zero.mp hz

/-- **Existence of an efficient competitive equilibrium.** Let `E` be an exchange economy with
finitely many consumers and finitely many, at least one, goods. Assume: every utility is locally
nonsatiated on the nonnegative orthant; for every consumer `i` and every `p` in the closed price
simplex, `d i p` maximizes `utility i` over the nonnegative bundles costing at most
`p ⬝ᵥ endowment i`; and each `d i` is continuous on the closed price simplex. Then there exists a
price `p` in the price simplex such that `p` and the allocation `fun i => d i p` form a Walrasian
equilibrium of `E` and that allocation is Pareto efficient (first welfare theorem). -/
theorem exists_isWalrasianEquilibrium_isParetoEfficient_of_isMarshallianSelection {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] (E : ExchangeEconomy I L) (d : I → (L → ℝ) → L → ℝ)
    (hLNS : ∀ i, MathlibExt.Economics.Consumer.LocallyNonsatiated (E.utility i) {z | 0 ≤ z})
    (hd : ∀ i, ∀ p ∈ priceSimplex L, _root_.Economics.Consumer.IsMarshallianDemand
      (E.utility i) {z | 0 ≤ z} p (p ⬝ᵥ E.endowment i) (d i p))
    (hcont : ∀ i, ContinuousOn (d i) (priceSimplex L)) :
    ∃ p ∈ priceSimplex L, E.IsWalrasianEquilibrium p (fun i => d i p) ∧
      E.IsParetoEfficient (fun i => d i p) := by
  obtain ⟨p, hp, heq⟩ := exists_isWalrasianEquilibrium_of_isMarshallianSelection E d hLNS hd hcont
  exact ⟨p, hp, heq, isParetoEfficient_of_isWalrasianEquilibrium E hLNS heq⟩

end MathlibExt.Economics.ExchangeEconomy
