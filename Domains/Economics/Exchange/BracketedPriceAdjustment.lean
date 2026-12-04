/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Exchange.WalrasLaw
public import Domains.Economics.Exchange.PriceNormalization
public import MathlibExt.Analysis.Calculus.Bisection
import Domains.Economics.Consumer.BudgetExhaustion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Bracketed two-good price adjustment by bisection

With two goods and the second good as numeraire, prices are `(q, 1)` with relative price
`q > 0`. Suppose the first good's aggregate excess demand `Z₁(q)` is continuous on an interval
`[a, b]` with `0 < a ≤ b`, is nonnegative at the low relative price `a` and nonpositive at the
high relative price `b`, and every consumer's demand exhausts the value of the endowment at every
price in `[a, b]`. Running bisection on `-Z₁` (raise the relative price when the first good is in
excess demand, lower it when it is in excess supply) produces midpoints that converge to a
relative price `c ∈ [a, b]` at which **both** markets clear, with the explicit error bound
`|mₙ - c| ≤ (b - a) / 2^(n+1)`.

The second market is never assumed to clear: it clears because, by Walras' law, the value
`c · Z₁(c) + Z₂(c)` of aggregate excess demand is zero, and `Z₁(c) = 0` at the limit.
The root itself comes from `MetaMathlibExt.bisection_approximate_root_with_rate` applied to
`-Z₁`; every bisection sequence works, including ones that choose either half on a tie.

## Main results

* `ExchangeEquilibriumExistence.ExchangeEconomy.excessDemand_eq_zero_of_excessDemand_zero`:
  with exhausted budgets, clearing of the first market at `(q, 1)` forces clearing of both.
* `ExchangeEquilibriumExistence.ExchangeEconomy.bisection_excessDemand_eq_zero_with_rate`:
  demand-form bracketed price search, full market clearing at the limit, and the midpoint bound.
* `ExchangeEconomy.bisection_isWalrasianEquilibrium_with_rate`: the same search for a
  preference-form exchange economy with genuine utility-maximizing selections at endowment
  wealth; the limit is a Walrasian equilibrium (`ExchangeEconomy.IsWalrasianEquilibrium`) in
  which both goods clear exactly.
* `ExchangeEconomy.exists_isWalrasianEquilibrium_of_two_good_sign_change` and
  `ExchangeEconomy.exists_isWalrasianEquilibrium_of_opposite_signs`: an **aggregate-sign
  generalization** of Osborne and Rubinstein's two-good existence result. Only the aggregate
  excess demand for good 1 is required to be strictly positive at one relative price and strictly
  negative at another, and budget exhaustion is a hypothesis; a Walrasian equilibrium strictly
  between the two prices exists, together with every positive rescaling of its price.
* `ExchangeEconomy.exists_isWalrasianEquilibrium_of_individual_signs` and
  `ExchangeEconomy.exists_isWalrasianEquilibrium_of_individual_signs_of_monotone`: the
  **source form** of Osborne and Rubinstein, Proposition 10.2. At a common low relative price
  `q₀` and a common high one `q₁`, *every* consumer's excess demand for good 1 is strictly positive
  at `q₀` and strictly negative at `q₁`; only each consumer's demand for good 1 is required to be
  continuous in the relative price; preferences are locally nonsatiated, or monotone in the
  sense that a bundle larger in every good is strictly preferred (O&R §10.1 assume monotone
  preferences), and budget exhaustion is derived from this rather than assumed. The individual
  signs imply the aggregate ones by summing over the finite, nonempty set of consumers.

This is a scalar sign-bracketing method for two goods. It is not a multi-good tâtonnement
theorem: nothing here says that a price process `p ↦ p + h · z(p)` converges. Theorem 6.10 of
Codenotti and Varadarajan (Algorithmic Game Theory, Chapter 6), a discrete, oracle-based,
polynomial-time guarantee for computing a weak approximate equilibrium, is neither used nor
claimed. The bisection only queries the sign of `Z₁`, a sign oracle in the sense of Boyd and
Vandenberghe's bisection for quasiconvex problems (§4.2.5, Algorithm 4.1); no feasibility oracle
or monotonicity of `Z₁` is used, and the limit need not be the only equilibrium price.

## References

* M. J. Osborne and A. Rubinstein, *Models in Microeconomic Theory*, 2nd ed., Open Book
  Publishers, 2023, Chapter 10, Proposition 10.2.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §4.2.5.
* R. L. Burden and J. D. Faires, *Numerical Analysis*, 10th ed., Theorem 2.1 (bisection).
-/

open Filter Topology

namespace MathlibExt.Economics

/-- The two-good price vector `(q, 1)`: the second good is the numeraire and `q` is the price of
the first good relative to it. -/
def normalizedPrice (q : ℝ) : Fin 2 → ℝ := ![q, 1]

@[simp] theorem normalizedPrice_zero (q : ℝ) : normalizedPrice q 0 = q := rfl

@[simp] theorem normalizedPrice_one (q : ℝ) : normalizedPrice q 1 = 1 := rfl

/-- Value of a two-good bundle at prices `(q, 1)`. -/
theorem normalizedPrice_dotProduct (q : ℝ) (y : Fin 2 → ℝ) :
    normalizedPrice q ⬝ᵥ y = q * y 0 + y 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- A positive relative price gives a nonnegative, nonzero price vector `(q, 1)` with both
coordinates positive. -/
theorem normalizedPrice_pos {q : ℝ} (hq : 0 < q) : ∀ l, 0 < normalizedPrice q l := by
  intro l
  fin_cases l
  · exact hq
  · exact one_pos

namespace ExchangeEquilibriumExistence.ExchangeEconomy

variable {I : Type*} [Fintype I]

/-- **Walras' law with two goods.** If every consumer's demand exhausts the value of the
endowment at prices `(q, 1)`, then `q · Z₁ + Z₂ = 0` for aggregate excess demand `Z`. -/
theorem normalizedPrice_mul_excessDemand_add (E : ExchangeEconomy I (Fin 2)) {q : ℝ}
    (hbudget : ∀ i, normalizedPrice q ⬝ᵥ E.demand i (normalizedPrice q) =
      normalizedPrice q ⬝ᵥ E.endowment i) :
    q * E.excessDemand (normalizedPrice q) 0 + E.excessDemand (normalizedPrice q) 1 = 0 := by
  have h := E.dotProduct_excessDemand_eq_zero hbudget
  rwa [normalizedPrice_dotProduct] at h

/-- **Clearing one market clears both.** If every consumer's demand exhausts the value of the
endowment at prices `(q, 1)` and the market for the first good clears, then aggregate excess
demand is zero in both goods. -/
theorem excessDemand_eq_zero_of_excessDemand_zero (E : ExchangeEconomy I (Fin 2)) {q : ℝ}
    (hbudget : ∀ i, normalizedPrice q ⬝ᵥ E.demand i (normalizedPrice q) =
      normalizedPrice q ⬝ᵥ E.endowment i)
    (h0 : E.excessDemand (normalizedPrice q) 0 = 0) :
    E.excessDemand (normalizedPrice q) = 0 := by
  have hw := E.normalizedPrice_mul_excessDemand_add hbudget
  rw [h0, mul_zero, zero_add] at hw
  funext l
  fin_cases l
  · exact h0
  · exact hw

/-- **Bracketed two-good price search.** Let `0 < a ≤ b`. Suppose the first good's aggregate
excess demand `Z₁(q) = Z(q, 1)₁` is continuous on `[a, b]`, `Z₁(a) ≥ 0 ≥ Z₁(b)`, and every
consumer's demand exhausts the value of the endowment at `(q, 1)` for every `q ∈ [a, b]`. Then for
every bisection sequence `u, v` for `-Z₁` from `a` to `b` there is a relative price `c ∈ [a, b]`,
so `c > 0`, at which aggregate excess demand vanishes in both goods, the midpoints
`(uₙ + vₙ)/2` converge to `c`, and `|(uₙ + vₙ)/2 - c| ≤ (b - a)/2^(n+1)` for every `n`. -/
theorem bisection_excessDemand_eq_zero_with_rate (E : ExchangeEconomy I (Fin 2)) {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b)
    (hcont : ContinuousOn (fun q => E.excessDemand (normalizedPrice q) 0) (Set.Icc a b))
    (ha : 0 ≤ E.excessDemand (normalizedPrice a) 0)
    (hb : E.excessDemand (normalizedPrice b) 0 ≤ 0)
    (hbudget : ∀ q ∈ Set.Icc a b, ∀ i, normalizedPrice q ⬝ᵥ E.demand i (normalizedPrice q) =
      normalizedPrice q ⬝ᵥ E.endowment i)
    (u v : ℕ → ℝ)
    (huv : MetaMathlibExt.IsBisectionSequence
      (fun q => -E.excessDemand (normalizedPrice q) 0) a b u v) :
    ∃ c ∈ Set.Icc a b, 0 < c ∧ E.excessDemand (normalizedPrice c) = 0 ∧
      Tendsto (fun n => (u n + v n) / 2) atTop (𝓝 c) ∧
      ∀ n, |(u n + v n) / 2 - c| ≤ (b - a) / (2 : ℝ) ^ (n + 1) := by
  obtain ⟨c, hc, hroot, htend, hrate⟩ :=
    MetaMathlibExt.bisection_approximate_root_with_rate hab hcont.neg
      (by simpa using ha) (by simpa using hb) u v huv
  have h0 : E.excessDemand (normalizedPrice c) 0 = 0 := neg_eq_zero.mp hroot
  exact ⟨c, hc, ha0.trans_le hc.1,
    E.excessDemand_eq_zero_of_excessDemand_zero (hbudget c hc) h0, htend, hrate⟩

end ExchangeEquilibriumExistence.ExchangeEconomy

namespace ExchangeEconomy

variable {I : Type*}

/-- The demand-form economy induced by a demand selection `x q i` at relative prices `q`: at the
price vector `p` consumer `i` demands `x (p 0 / p 1) i`, which depends on `p` only through the
relative price, and owns the same endowment as in `E`. -/
noncomputable def selectionEconomy (E : ExchangeEconomy I (Fin 2)) (x : ℝ → I → Fin 2 → ℝ) :
    ExchangeEquilibriumExistence.ExchangeEconomy I (Fin 2) where
  endowment := E.endowment
  demand := fun i p => x (p 0 / p 1) i

theorem selectionEconomy_demand_normalizedPrice (E : ExchangeEconomy I (Fin 2))
    (x : ℝ → I → Fin 2 → ℝ) (q : ℝ) (i : I) :
    (E.selectionEconomy x).demand i (normalizedPrice q) = x q i := by
  simp [selectionEconomy]

theorem selectionEconomy_excessDemand_normalizedPrice [Fintype I] (E : ExchangeEconomy I (Fin 2))
    (x : ℝ → I → Fin 2 → ℝ) (q : ℝ) :
    (E.selectionEconomy x).excessDemand (normalizedPrice q) =
      ∑ i, (x q i - E.endowment i) := by
  simp [ExchangeEquilibriumExistence.ExchangeEconomy.excessDemand, selectionEconomy]

/-- A utility-maximizing allocation at prices `(c, 1)` with `c > 0` and endowment wealth, in which
both goods clear exactly, is a Walrasian equilibrium. -/
theorem isWalrasianEquilibrium_normalizedPrice_of_clear [Fintype I]
    (E : ExchangeEconomy I (Fin 2)) {c : ℝ} (hc : 0 < c) {y : I → Fin 2 → ℝ}
    (hopt : ∀ i, _root_.Economics.Consumer.IsMarshallianDemand (E.utility i) {z | 0 ≤ z}
      (normalizedPrice c) (normalizedPrice c ⬝ᵥ E.endowment i) (y i))
    (hclear : ∑ i, y i = ∑ i, E.endowment i) :
    E.IsWalrasianEquilibrium (normalizedPrice c) y := by
  refine ⟨fun l => (normalizedPrice_pos hc l).le, ?_, ⟨fun i => (hopt i).1.1, hclear.le⟩,
    fun l _ => by rw [hclear], hopt⟩
  intro h
  have h1 := congrFun h 1
  simp at h1

/-- **Bracketed price search with genuine optimal selections.** Let `E` be a two-good
preference-form exchange economy, `0 < a ≤ b`, and `x q i` a selection such that for every
`q ∈ [a, b]` each bundle `x q i` maximizes `utility i` over nonnegative bundles affordable at
prices `(q, 1)` with endowment wealth `q · eᵢ₁ + eᵢ₂`, and exhausts that wealth. If the first
good's aggregate excess demand `Z₁(q) = ∑ᵢ (x q i 0 - eᵢ₁)` is continuous on `[a, b]` with
`Z₁(a) ≥ 0 ≥ Z₁(b)`, then for every bisection sequence `u, v` for `-Z₁` from `a` to `b` there is
`c ∈ [a, b]` such that `((c, 1), x c)` is a Walrasian equilibrium, both goods clear exactly,
the midpoints converge to `c`, and `|(uₙ + vₙ)/2 - c| ≤ (b - a)/2^(n+1)`. -/
theorem bisection_isWalrasianEquilibrium_with_rate [Fintype I] (E : ExchangeEconomy I (Fin 2))
    (x : ℝ → I → Fin 2 → ℝ) {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b)
    (hopt : ∀ q ∈ Set.Icc a b, ∀ i,
      _root_.Economics.Consumer.IsMarshallianDemand (E.utility i) {z | 0 ≤ z}
        (normalizedPrice q) (normalizedPrice q ⬝ᵥ E.endowment i) (x q i))
    (hexhaust : ∀ q ∈ Set.Icc a b, ∀ i,
      normalizedPrice q ⬝ᵥ x q i = normalizedPrice q ⬝ᵥ E.endowment i)
    (hcont : ContinuousOn (fun q => ∑ i, (x q i 0 - E.endowment i 0)) (Set.Icc a b))
    (ha : 0 ≤ ∑ i, (x a i 0 - E.endowment i 0))
    (hb : ∑ i, (x b i 0 - E.endowment i 0) ≤ 0)
    (u v : ℕ → ℝ)
    (huv : MetaMathlibExt.IsBisectionSequence
      (fun q => -∑ i, (x q i 0 - E.endowment i 0)) a b u v) :
    ∃ c ∈ Set.Icc a b, E.IsWalrasianEquilibrium (normalizedPrice c) (x c) ∧
      ∑ i, x c i = ∑ i, E.endowment i ∧
      Tendsto (fun n => (u n + v n) / 2) atTop (𝓝 c) ∧
      ∀ n, |(u n + v n) / 2 - c| ≤ (b - a) / (2 : ℝ) ^ (n + 1) := by
  set D := E.selectionEconomy x with hD
  have hZ : ∀ q, D.excessDemand (normalizedPrice q) 0 = ∑ i, (x q i 0 - E.endowment i 0) := by
    intro q
    rw [hD, selectionEconomy_excessDemand_normalizedPrice]
    simp [Finset.sum_apply]
  have hbudget : ∀ q ∈ Set.Icc a b, ∀ i,
      normalizedPrice q ⬝ᵥ D.demand i (normalizedPrice q) =
        normalizedPrice q ⬝ᵥ D.endowment i := by
    intro q hq i
    rw [hD, selectionEconomy_demand_normalizedPrice]
    exact hexhaust q hq i
  have huv' : MetaMathlibExt.IsBisectionSequence
      (fun q => -D.excessDemand (normalizedPrice q) 0) a b u v := by
    simpa only [hZ] using huv
  obtain ⟨c, hc, hcpos, hzero, htend, hrate⟩ :=
    D.bisection_excessDemand_eq_zero_with_rate ha0 hab (by simpa only [hZ] using hcont)
      (by rw [hZ]; exact ha) (by rw [hZ]; exact hb) hbudget u v huv'
  have hclear : ∑ i, x c i = ∑ i, E.endowment i := by
    have h := hzero
    rw [hD, selectionEconomy_excessDemand_normalizedPrice, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  exact ⟨c, hc, E.isWalrasianEquilibrium_normalizedPrice_of_clear hcpos (hopt c hc) hclear,
    hclear, htend, hrate⟩

/-- **Clearing the first market at an optimal selection gives a Walrasian equilibrium.** If at
`(c, 1)` with `c > 0` each bundle `x c i` is utility maximizing at endowment wealth and exhausts
it, and the first good's aggregate excess demand is zero, then both goods clear and
`((c, 1), x c)` is a Walrasian equilibrium. -/
theorem isWalrasianEquilibrium_of_excessDemand_zero [Fintype I] (E : ExchangeEconomy I (Fin 2))
    (x : ℝ → I → Fin 2 → ℝ) {c : ℝ} (hc : 0 < c)
    (hopt : ∀ i, _root_.Economics.Consumer.IsMarshallianDemand (E.utility i) {z | 0 ≤ z}
      (normalizedPrice c) (normalizedPrice c ⬝ᵥ E.endowment i) (x c i))
    (hexhaust : ∀ i, normalizedPrice c ⬝ᵥ x c i = normalizedPrice c ⬝ᵥ E.endowment i)
    (hzero : ∑ i, (x c i 0 - E.endowment i 0) = 0) :
    E.IsWalrasianEquilibrium (normalizedPrice c) (x c) ∧ ∑ i, x c i = ∑ i, E.endowment i := by
  set D := E.selectionEconomy x with hD
  have hZ : D.excessDemand (normalizedPrice c) 0 = ∑ i, (x c i 0 - E.endowment i 0) := by
    rw [hD, selectionEconomy_excessDemand_normalizedPrice]
    simp [Finset.sum_apply]
  have hbudget : ∀ i, normalizedPrice c ⬝ᵥ D.demand i (normalizedPrice c) =
      normalizedPrice c ⬝ᵥ D.endowment i := by
    intro i
    rw [hD, selectionEconomy_demand_normalizedPrice]
    exact hexhaust i
  have hall := D.excessDemand_eq_zero_of_excessDemand_zero hbudget (hZ.trans hzero)
  have hclear : ∑ i, x c i = ∑ i, E.endowment i := by
    rw [hD, selectionEconomy_excessDemand_normalizedPrice, Finset.sum_sub_distrib] at hall
    exact sub_eq_zero.mp hall
  exact ⟨E.isWalrasianEquilibrium_normalizedPrice_of_clear hc hopt hclear, hclear⟩

/-- Core of the two-good sign-change theorems: only continuity of the aggregate first-good excess
demand on `[q₀, q₁]` is used. -/
private theorem exists_isWalrasianEquilibrium_of_sign_change_aux [Fintype I]
    (E : ExchangeEconomy I (Fin 2)) (x : ℝ → I → Fin 2 → ℝ)
    (hopt : ∀ q, 0 < q → ∀ i,
      _root_.Economics.Consumer.IsMarshallianDemand (E.utility i) {z | 0 ≤ z}
        (normalizedPrice q) (normalizedPrice q ⬝ᵥ E.endowment i) (x q i))
    (hexhaust : ∀ q, 0 < q → ∀ i,
      normalizedPrice q ⬝ᵥ x q i = normalizedPrice q ⬝ᵥ E.endowment i)
    {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq : q₀ < q₁)
    (hcontZ : ContinuousOn (fun q => ∑ i, (x q i 0 - E.endowment i 0)) (Set.Icc q₀ q₁))
    (hlow : 0 < ∑ i, (x q₀ i 0 - E.endowment i 0))
    (hhigh : ∑ i, (x q₁ i 0 - E.endowment i 0) < 0) :
    ∃ c, q₀ < c ∧ c < q₁ ∧ E.IsWalrasianEquilibrium (normalizedPrice c) (x c) ∧
      ∑ i, x c i = ∑ i, E.endowment i ∧
      ∀ t : ℝ, 0 < t → E.IsWalrasianEquilibrium (t • normalizedPrice c) (x c) := by
  have hsub : Set.Icc q₀ q₁ ⊆ Set.Ioi 0 := fun q hq' => hq₀.trans_le hq'.1
  obtain ⟨u, v, huv⟩ := MetaMathlibExt.exists_isBisectionSequence
    (fun q => -∑ i, (x q i 0 - E.endowment i 0)) q₀ q₁
  obtain ⟨c, hc, heq, hclear, -, -⟩ :=
    E.bisection_isWalrasianEquilibrium_with_rate x hq₀ hq.le
      (fun q hq' => hopt q (hsub hq')) (fun q hq' => hexhaust q (hsub hq')) hcontZ
      hlow.le hhigh.le u v huv
  have hZc : ∑ i, (x c i 0 - E.endowment i 0) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h := congrFun hclear 0
    simpa [Finset.sum_apply] using h
  have hlt0 : q₀ < c := by
    rcases hc.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hZc
      linarith
  have hlt1 : c < q₁ := by
    rcases hc.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hZc
      linarith
  exact ⟨c, hlt0, hlt1, heq, hclear, fun t ht =>
    (E.isWalrasianEquilibrium_smul_iff ht _ _).mpr heq⟩

/-- **Two-good existence from an aggregate sign change.** Let `E` be a two-good preference-form
exchange economy and `x q i` a selection of utility-maximizing bundles at endowment wealth for
every relative price `q > 0`, each exhausting that wealth and each continuous in `q` on the
positive reals. If at some relative prices `0 < q₀ < q₁` the *aggregate* excess demand for the
first good is strictly positive at `q₀` and strictly negative at `q₁`, then some `c` with
`q₀ < c < q₁` makes `((c, 1), x c)` a Walrasian equilibrium in which both goods clear, and so does
`(t • (c, 1), x c)` for every `t > 0`.

This generalizes Osborne and Rubinstein, Proposition 10.2, which asks every consumer's excess
demand for good 1 to have these signs at common prices and assumes monotone preferences; that
source form is `exists_isWalrasianEquilibrium_of_individual_signs`. Here only the aggregate signs
are needed and budget exhaustion is a hypothesis.

These hypotheses imply those of `bisection_isWalrasianEquilibrium_with_rate` on `[q₀, q₁]`:
continuity of each selection gives continuity of aggregate excess demand, strict signs give the
weak ones, and the conditions at all positive prices restrict to the interval. The equilibrium is
the limit of any bisection run on that interval. -/
theorem exists_isWalrasianEquilibrium_of_two_good_sign_change [Fintype I]
    (E : ExchangeEconomy I (Fin 2))
    (x : ℝ → I → Fin 2 → ℝ)
    (hopt : ∀ q, 0 < q → ∀ i,
      _root_.Economics.Consumer.IsMarshallianDemand (E.utility i) {z | 0 ≤ z}
        (normalizedPrice q) (normalizedPrice q ⬝ᵥ E.endowment i) (x q i))
    (hexhaust : ∀ q, 0 < q → ∀ i,
      normalizedPrice q ⬝ᵥ x q i = normalizedPrice q ⬝ᵥ E.endowment i)
    (hcont : ∀ i, ContinuousOn (fun q => x q i) (Set.Ioi 0))
    {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq : q₀ < q₁)
    (hlow : 0 < ∑ i, (x q₀ i 0 - E.endowment i 0))
    (hhigh : ∑ i, (x q₁ i 0 - E.endowment i 0) < 0) :
    ∃ c, q₀ < c ∧ c < q₁ ∧ E.IsWalrasianEquilibrium (normalizedPrice c) (x c) ∧
      ∑ i, x c i = ∑ i, E.endowment i ∧
      ∀ t : ℝ, 0 < t → E.IsWalrasianEquilibrium (t • normalizedPrice c) (x c) := by
  have hsub : Set.Icc q₀ q₁ ⊆ Set.Ioi 0 := fun q hq' => hq₀.trans_le hq'.1
  have hcontZ : ContinuousOn (fun q => ∑ i, (x q i 0 - E.endowment i 0)) (Set.Icc q₀ q₁) := by
    apply continuousOn_finsetSum Finset.univ
    intro i _
    exact (((continuous_apply 0).comp_continuousOn (hcont i)).mono hsub).sub continuousOn_const
  exact exists_isWalrasianEquilibrium_of_sign_change_aux E x hopt hexhaust hq₀ hq hcontZ hlow
    hhigh

/-- **Two-good existence from opposite signs at any two prices.** Under the hypotheses of
`exists_isWalrasianEquilibrium_of_two_good_sign_change`, the order of the two prices does not
matter: if the first good is in strictly positive excess demand at some relative price `q₀ > 0`
and in strictly negative excess demand at some `q₁ > 0`, then a Walrasian equilibrium `((c, 1),
x c)` in which both goods clear exists for some `c` strictly between `q₀` and `q₁`. When
`q₁ < q₀` the root is found by bisection on `Z₁` itself rather than on `-Z₁`. -/
theorem exists_isWalrasianEquilibrium_of_opposite_signs [Fintype I]
    (E : ExchangeEconomy I (Fin 2))
    (x : ℝ → I → Fin 2 → ℝ)
    (hopt : ∀ q, 0 < q → ∀ i,
      _root_.Economics.Consumer.IsMarshallianDemand (E.utility i) {z | 0 ≤ z}
        (normalizedPrice q) (normalizedPrice q ⬝ᵥ E.endowment i) (x q i))
    (hexhaust : ∀ q, 0 < q → ∀ i,
      normalizedPrice q ⬝ᵥ x q i = normalizedPrice q ⬝ᵥ E.endowment i)
    (hcont : ∀ i, ContinuousOn (fun q => x q i) (Set.Ioi 0))
    {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hpos : 0 < ∑ i, (x q₀ i 0 - E.endowment i 0))
    (hneg : ∑ i, (x q₁ i 0 - E.endowment i 0) < 0) :
    ∃ c, min q₀ q₁ < c ∧ c < max q₀ q₁ ∧
      E.IsWalrasianEquilibrium (normalizedPrice c) (x c) ∧ ∑ i, x c i = ∑ i, E.endowment i := by
  rcases lt_trichotomy q₀ q₁ with hlt | heq | hgt
  · obtain ⟨c, h0, h1, heqm, hclear, -⟩ :=
      E.exists_isWalrasianEquilibrium_of_two_good_sign_change x hopt hexhaust hcont hq₀ hlt
        hpos hneg
    exact ⟨c, by rwa [min_eq_left hlt.le], by rwa [max_eq_right hlt.le], heqm, hclear⟩
  · subst heq
    exact absurd (hpos.trans hneg) (lt_irrefl 0)
  · have hsub : Set.Icc q₁ q₀ ⊆ Set.Ioi 0 := fun q hq' => hq₁.trans_le hq'.1
    have hcontZ : ContinuousOn (fun q => ∑ i, (x q i 0 - E.endowment i 0)) (Set.Icc q₁ q₀) := by
      apply continuousOn_finsetSum Finset.univ
      intro i _
      exact (((continuous_apply 0).comp_continuousOn (hcont i)).mono hsub).sub
        continuousOn_const
    obtain ⟨u, v, huv⟩ := MetaMathlibExt.exists_isBisectionSequence
      (fun q => ∑ i, (x q i 0 - E.endowment i 0)) q₁ q₀
    obtain ⟨c, hc, hroot, -, -⟩ :=
      MetaMathlibExt.bisection_approximate_root_with_rate hgt.le hcontZ hneg.le hpos.le u v huv
    have hcpos : 0 < c := hq₁.trans_le hc.1
    obtain ⟨heqm, hclear⟩ := E.isWalrasianEquilibrium_of_excessDemand_zero x hcpos
      (hopt c hcpos) (hexhaust c hcpos) hroot
    have hlt1 : q₁ < c := by
      rcases hc.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hroot
        linarith
    have hlt0 : c < q₀ := by
      rcases hc.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hroot
        linarith
    exact ⟨c, by rwa [min_eq_right hgt.le], by rwa [max_eq_left hgt.le], heqm, hclear⟩

/-- **Budget exhaustion from local nonsatiation.** A utility-maximizing bundle of a utility that is
locally nonsatiated on the nonnegative orthant costs exactly the consumer's wealth. -/
private theorem dotProduct_eq_of_locallyNonsatiated {L : Type*} [Fintype L] {u : (L → ℝ) → ℝ}
    (hu : Consumer.LocallyNonsatiated u {z | 0 ≤ z}) {p : L → ℝ} {w : ℝ} {y : L → ℝ}
    (hy : _root_.Economics.Consumer.IsMarshallianDemand u {z | 0 ≤ z} p w y) : p ⬝ᵥ y = w :=
  Consumer.dotProduct_eq_of_isMarshallianDemand hu hy

/-- **Monotone utilities are locally nonsatiated.** If on the nonnegative orthant a bundle that is
larger in every good has strictly higher utility, the utility is locally nonsatiated there: add
`ε/2` of every good. -/
theorem locallyNonsatiated_of_lt_of_forall_lt {L : Type*} [Fintype L] {u : (L → ℝ) → ℝ}
    (hmono : ∀ y y' : L → ℝ, 0 ≤ y → (∀ l, y l < y' l) → u y < u y') :
    Consumer.LocallyNonsatiated u {z | 0 ≤ z} := by
  intro y hy ε hε
  have hy' : ∀ l, 0 ≤ y l := hy
  refine ⟨y + fun _ => ε / 2, ?_, ?_, hmono y _ hy fun l => ?_⟩
  · intro l
    have := hy' l
    simp only [Pi.zero_apply, Pi.add_apply]
    linarith
  · rw [dist_pi_lt_iff hε]
    intro l
    rw [Real.dist_eq, Pi.add_apply, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  · simp only [Pi.add_apply]
    linarith

/-- **Two-good existence, source form (Osborne–Rubinstein, Proposition 10.2).** Let `E` be a
two-good preference-form exchange economy with finitely many consumers, at least one, each with a
utility locally nonsatiated on the nonnegative orthant, and let `x q i` be a selection of
utility-maximizing bundles at endowment wealth for every relative price `q > 0` (when demand is
single-valued, as in the source, this is the demand function) whose demand for good 1 is
continuous in `q` on the positive reals; continuity of the demand for good 2 is not assumed. If
at common relative prices `0 < q₀ < q₁` *every* consumer's excess demand for good 1 is strictly
positive at `q₀` and strictly negative at `q₁`, then some `c` with `q₀ < c < q₁` makes
`((c, 1), x c)` a Walrasian equilibrium in which both goods clear, and so does `(t • (c, 1), x c)`
for every `t > 0`.

Budget exhaustion is derived from local nonsatiation, and the aggregate signs of
`exists_isWalrasianEquilibrium_of_two_good_sign_change` from the individual ones by summation. -/
theorem exists_isWalrasianEquilibrium_of_individual_signs [Fintype I] [Nonempty I]
    (E : ExchangeEconomy I (Fin 2))
    (hLNS : ∀ i, Consumer.LocallyNonsatiated (E.utility i) {z | 0 ≤ z})
    (x : ℝ → I → Fin 2 → ℝ)
    (hopt : ∀ q, 0 < q → ∀ i,
      _root_.Economics.Consumer.IsMarshallianDemand (E.utility i) {z | 0 ≤ z}
        (normalizedPrice q) (normalizedPrice q ⬝ᵥ E.endowment i) (x q i))
    (hcont0 : ∀ i, ContinuousOn (fun q => x q i 0) (Set.Ioi 0))
    {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq : q₀ < q₁)
    (hlow : ∀ i, E.endowment i 0 < x q₀ i 0)
    (hhigh : ∀ i, x q₁ i 0 < E.endowment i 0) :
    ∃ c, q₀ < c ∧ c < q₁ ∧ E.IsWalrasianEquilibrium (normalizedPrice c) (x c) ∧
      ∑ i, x c i = ∑ i, E.endowment i ∧
      ∀ t : ℝ, 0 < t → E.IsWalrasianEquilibrium (t • normalizedPrice c) (x c) := by
  have hexhaust : ∀ q, 0 < q → ∀ i,
      normalizedPrice q ⬝ᵥ x q i = normalizedPrice q ⬝ᵥ E.endowment i :=
    fun q hq' i => dotProduct_eq_of_locallyNonsatiated (hLNS i) (hopt q hq' i)
  have hpos : 0 < ∑ i, (x q₀ i 0 - E.endowment i 0) := by
    have := Finset.sum_lt_sum_of_nonempty (f := fun _ : I => (0 : ℝ))
      (g := fun i => x q₀ i 0 - E.endowment i 0) Finset.univ_nonempty
      fun i _ => sub_pos.mpr (hlow i)
    simpa using this
  have hneg : ∑ i, (x q₁ i 0 - E.endowment i 0) < 0 := by
    have := Finset.sum_lt_sum_of_nonempty (g := fun _ : I => (0 : ℝ))
      (f := fun i => x q₁ i 0 - E.endowment i 0) Finset.univ_nonempty
      fun i _ => sub_neg.mpr (hhigh i)
    simpa using this
  have hcontZ : ContinuousOn (fun q => ∑ i, (x q i 0 - E.endowment i 0)) (Set.Icc q₀ q₁) := by
    apply continuousOn_finsetSum Finset.univ
    intro i _
    have hsub : Set.Icc q₀ q₁ ⊆ Set.Ioi 0 := fun q hq' => hq₀.trans_le hq'.1
    exact ((hcont0 i).mono hsub).sub continuousOn_const
  exact exists_isWalrasianEquilibrium_of_sign_change_aux E x hopt hexhaust hq₀ hq hcontZ hpos hneg

/-- **Two-good existence, source form with monotone preferences.** As
`exists_isWalrasianEquilibrium_of_individual_signs`, with local nonsatiation replaced by
monotonicity on the nonnegative orthant: a bundle larger in every good is strictly preferred
(the monotonicity assumed in Osborne and Rubinstein, §10.1, implies this). -/
theorem exists_isWalrasianEquilibrium_of_individual_signs_of_monotone [Fintype I] [Nonempty I]
    (E : ExchangeEconomy I (Fin 2))
    (hmono : ∀ i, ∀ y y' : Fin 2 → ℝ, 0 ≤ y → (∀ l, y l < y' l) →
      E.utility i y < E.utility i y')
    (x : ℝ → I → Fin 2 → ℝ)
    (hopt : ∀ q, 0 < q → ∀ i,
      _root_.Economics.Consumer.IsMarshallianDemand (E.utility i) {z | 0 ≤ z}
        (normalizedPrice q) (normalizedPrice q ⬝ᵥ E.endowment i) (x q i))
    (hcont0 : ∀ i, ContinuousOn (fun q => x q i 0) (Set.Ioi 0))
    {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq : q₀ < q₁)
    (hlow : ∀ i, E.endowment i 0 < x q₀ i 0)
    (hhigh : ∀ i, x q₁ i 0 < E.endowment i 0) :
    ∃ c, q₀ < c ∧ c < q₁ ∧ E.IsWalrasianEquilibrium (normalizedPrice c) (x c) ∧
      ∑ i, x c i = ∑ i, E.endowment i ∧
      ∀ t : ℝ, 0 < t → E.IsWalrasianEquilibrium (t • normalizedPrice c) (x c) :=
  E.exists_isWalrasianEquilibrium_of_individual_signs
    (fun i => locallyNonsatiated_of_lt_of_forall_lt (hmono i)) x hopt hcont0 hq₀ hq hlow
    hhigh

end ExchangeEconomy

end MathlibExt.Economics
