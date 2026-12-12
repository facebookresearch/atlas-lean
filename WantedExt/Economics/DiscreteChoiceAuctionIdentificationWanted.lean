/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Conditional logit and nonparametric identification of auction models

The McFadden equivalence between the conditional logit and the additive random utility model
with i.i.d. type I extreme value errors (with the Yellott converse), and the Athey–Haile and
Guerre–Perrigne–Vuong nonparametric identification results for standard auctions.
-/

@[expose] public section

namespace WantedExt.Economics.DiscreteChoiceAuctionIdentificationWanted

open MeasureTheory ProbabilityTheory Filter

/-- The type I extreme value (Gumbel) distribution function with location `η`,
`x ↦ exp(-e^{-(x - η)})`. Source: D. McFadden, Econometric analysis of qualitative response
models, Handbook of Econometrics 2 (1984), https://doi.org/10.1016/s1573-4412(84)02016-x -/
noncomputable def gumbelCDF (η x : ℝ) : ℝ :=
  Real.exp (-Real.exp (-(x - η)))

/-- Conditional logit probabilities `P_j(V) = e^{V_j} / ∑_k e^{V_k}`.
Source: https://doi.org/10.1016/s1573-4412(84)02016-x -/
noncomputable def logitProb {J : ℕ} (V : Fin J → ℝ) (j : Fin J) : ℝ :=
  Real.exp (V j) / ∑ k, Real.exp (V k)

/-- The inclusive value `I(V) = log ∑_k e^{V_k}`.
Source: https://doi.org/10.1257/aer.91.3.351 -/
noncomputable def logSumExp {J : ℕ} (V : Fin J → ℝ) : ℝ :=
  Real.log (∑ k, Real.exp (V k))

/-- ARUM choice probability `P_j(V) = Pr(V_j + ε_j > V_k + ε_k for all k ≠ j)`.
Source: https://doi.org/10.1016/s1573-4412(84)02016-x -/
noncomputable def choiceProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {J : ℕ}
    (ε : Fin J → Ω → ℝ) (V : Fin J → ℝ) (j : Fin J) : ℝ :=
  (P {ω | ∀ k, k ≠ j → V k + ε k ω < V j + ε j ω}).toReal

/-- The maximum utility `U* = max_k (V_k + ε_k)`.
Source: https://doi.org/10.1257/aer.91.3.351 -/
noncomputable def maxUtility {Ω : Type*} {J : ℕ} (ε : Fin J → Ω → ℝ) (V : Fin J → ℝ)
    (ω : Ω) : ℝ :=
  ⨆ k, V k + ε k ω

/-- **McFadden conditional logit equivalence.** For `J ≥ 2` and independent standard type I
extreme value errors: `P_j(V) = e^{V_j}/∑ e^{V_k}`, in particular the conditional logit
`P_j = e^{x_jᵀβ}/∑ e^{x_kᵀβ}` for `V_j = x_jᵀβ`, with IIA: `P_j/P_k = e^{V_j - V_k}` does not
depend on the other utilities; `U*` is integrable and Gumbel with location `I(V)`,
`E U* = I(V) + γ` (`γ = lim (H_n - log n)`), and `∂ E U*/∂V_j = P_j(V)`; and the choice of `j`
is independent of `U*`. Converse (Yellott): for `J ≥ 3` i.i.d. continuous errors whose choice
probabilities are logit for all `V`, the errors are Gumbel up to a common location `η`.
Sources: https://doi.org/10.1016/s1573-4412(84)02016-x; https://doi.org/10.1257/aer.91.3.351;
J. I. Yellott, J. Math. Psych. 15 (1977), https://doi.org/10.1016/0022-2496(77)90026-8 -/
theorem_wanted mcfadden_conditional_logit_random_utility {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {J : ℕ} (ε e : Fin J → Ω → ℝ) :
    2 ≤ J →
    ((∀ j, Measurable (ε j)) → iIndepFun ε P →
      (∀ j x, (P {ω | ε j ω ≤ x}).toReal = gumbelCDF 0 x) →
      (∀ (V : Fin J → ℝ) (j : Fin J), choiceProb P ε V j = logitProb V j) ∧
      (∀ (d : ℕ) (xa : Fin J → Fin d → ℝ) (β : Fin d → ℝ) (j : Fin J),
        choiceProb P ε (fun l => ∑ c, xa l c * β c) j =
          Real.exp (∑ c, xa j c * β c) / ∑ l, Real.exp (∑ c, xa l c * β c)) ∧
      (∀ (V U : Fin J → ℝ) (j k : Fin J), V j = U j → V k = U k →
        choiceProb P ε V j / choiceProb P ε V k = choiceProb P ε U j / choiceProb P ε U k ∧
        choiceProb P ε V j / choiceProb P ε V k = Real.exp (V j - V k)) ∧
      (∀ V : Fin J → ℝ, Integrable (maxUtility ε V) P) ∧
      (∀ (V : Fin J → ℝ) (x : ℝ),
        (P {ω | maxUtility ε V ω ≤ x}).toReal = gumbelCDF (logSumExp V) x) ∧
      (∀ V : Fin J → ℝ, Tendsto
        (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) - Real.log n) atTop
        (nhds (∫ ω, maxUtility ε V ω ∂P - logSumExp V))) ∧
      (∀ (V : Fin J → ℝ) (j : Fin J), HasDerivAt
        (fun c => ∫ ω, maxUtility ε (Function.update V j c) ω ∂P) (logitProb V j) (V j)) ∧
      ∀ (V : Fin J → ℝ) (j : Fin J) (x : ℝ),
        (P {ω | (∀ k, k ≠ j → V k + ε k ω < V j + ε j ω) ∧ maxUtility ε V ω ≤ x}).toReal =
          logitProb V j * (P {ω | maxUtility ε V ω ≤ x}).toReal) ∧
    (3 ≤ J → (∀ j, Measurable (e j)) → iIndepFun e P →
      (∀ j l, P.map (e j) = P.map (e l)) → (∀ j x, P {ω | e j ω = x} = 0) →
      (∀ (V : Fin J → ℝ) (j : Fin J), choiceProb P e V j = logitProb V j) →
      ∃ η : ℝ, ∀ j x, (P {ω | e j ω ≤ x}).toReal = gumbelCDF η x)

/-- The distribution function of the `k`-th smallest of `n` i.i.d. draws from `F`,
`∑_{i=k}^n C(n,i) F^i (1 - F)^{n-i}`. Source: S. Athey and P. A. Haile, Econometrica 70(6)
(2002), https://doi.org/10.1111/1468-0262.00371 -/
noncomputable def orderStatCDF (n k : ℕ) (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1 - k),
    (n.choose (i + k) : ℝ) * F v ^ (i + k) * (1 - F v) ^ (n - (i + k))

/-- The symmetric IPV first-price equilibrium bid
`β(v) = v - ∫_{v̲}^v F(s)^{n-1} ds / F(v)^{n-1}`. Source: E. Guerre, I. Perrigne and
Q. Vuong, Econometrica 68(3) (2000), https://doi.org/10.1111/1468-0262.00123 -/
noncomputable def firstPriceBid (n : ℕ) (F : ℝ → ℝ) (vl v : ℝ) : ℝ :=
  v - integral (volume.restrict (Set.Icc vl v)) (fun s => F s ^ (n - 1)) / F v ^ (n - 1)

/-- `f` is a regular value density on `[v̲, v̄]`: continuous and strictly positive there with
`∫_{[v̲, v̄]} f = 1`, so the value distribution has no atoms.
Source: https://doi.org/10.1111/1468-0262.00123 -/
def IsRegularValueDensity (f : ℝ → ℝ) (vl vh : ℝ) : Prop :=
  vl < vh ∧ ContinuousOn f (Set.Icc vl vh) ∧ (∀ v ∈ Set.Icc vl vh, 0 < f v) ∧
    integral (volume.restrict (Set.Icc vl vh)) f = 1

/-- The value distribution function `F(v) = ∫_{[v̲, min v v̄]} f`, which is `0` below `v̲` and
`1` from `v̄` on for a regular value density. Source: https://doi.org/10.1111/1468-0262.00123 -/
noncomputable def valueCDF (f : ℝ → ℝ) (vl vh v : ℝ) : ℝ :=
  integral (volume.restrict (Set.Icc vl (min v vh))) f

/-- `β` is a strictly increasing symmetric Bayesian Nash equilibrium of the first-price auction
with `n` bidders and value density `f` on `[v̲, v̄]`, and `G` is its bid distribution
`G(b) = Pr(β(V) ≤ b)`: for every `v ∈ [v̲, v̄]` and every bid `b`,
`(v - b) G(b)^{n-1} ≤ (v - β(v)) G(β(v))^{n-1}`.
Source: https://doi.org/10.1111/1468-0262.00123 -/
def IsSymmetricFirstPriceEquilibrium (n : ℕ) (f : ℝ → ℝ) (vl vh : ℝ) (β G : ℝ → ℝ) : Prop :=
  StrictMonoOn β (Set.Icc vl vh) ∧
    (∀ b, G b = integral (volume.restrict (Set.Icc vl vh ∩ {v | β v ≤ b})) f) ∧
    ∀ v ∈ Set.Icc vl vh, ∀ b : ℝ, (v - b) * G b ^ (n - 1) ≤ (v - β v) * G (β v) ^ (n - 1)

/-- `X` and `Y` have the same support: an open interval is null for `X` iff it is for `Y`.
Source: https://doi.org/10.1111/1468-0262.00371 -/
def SameSupport {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ a b : ℝ, P {ω | X ω ∈ Set.Ioo a b} = 0 ↔ P {ω | Y ω ∈ Set.Ioo a b} = 0

/-- The event that bidder `i` wins and the transaction price, the highest rival value, is at
most `v`. Source: https://doi.org/10.1111/1468-0262.00371 -/
def WinsAtPriceAtMost {Ω : Type*} {n : ℕ} (V : Fin n → Ω → ℝ) (i : Fin n) (v : ℝ) : Set Ω :=
  {ω | (∀ j, j ≠ i → V j ω < V i ω) ∧ ∀ j, j ≠ i → V j ω ≤ v}

/-- The second-highest coordinate of `x`, `sup {v | at least two coordinates are ≥ v}`.
Source: https://doi.org/10.1111/1468-0262.00371 -/
noncomputable def secondHighest {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sSup {v : ℝ | 2 ≤ (Finset.univ.filter fun i => v ≤ x i).card}

/-- The law `μ_f(A) = ∫_A f dλ` with Lebesgue density `f` on `ℝⁿ`.
Source: https://doi.org/10.1111/1468-0262.00371 -/
noncomputable def densityLaw {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

/-- `f` is an affiliated probability density on `ℝⁿ`: measurable, nonnegative, total mass
one, and log-supermodular, `f(x) f(y) ≤ f(x ⊔ y) f(x ⊓ y)`.
Source: https://doi.org/10.1111/1468-0262.00371 -/
def IsAffiliatedDensity {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ densityLaw f Set.univ = 1 ∧
    ∀ x y, f x * f y ≤ f (x ⊔ y) * f (x ⊓ y)

/-- The `k`-th highest coordinate of `x`, `sup {v | at least k coordinates are ≥ v}`.
Source: https://doi.org/10.1111/1468-0262.00371 -/
noncomputable def kthHighest {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  sSup {v : ℝ | k ≤ (Finset.univ.filter fun i => v ≤ x i).card}

/-- A symmetric common-value payoff `u(x)`, the value of the object given the signal profile
`x`: symmetric in all signals and strictly increasing, `x < y → u x < u y`.
Source: https://doi.org/10.1111/1468-0262.00371 -/
def IsCommonValuePayoff {n : ℕ} (u : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), u (x ∘ σ) = u x) ∧ StrictMono u

/-- The symmetric ascending-auction transaction price, the dropout of the bidder with the
second-highest signal: `u(x_(2), x_(2), x_(3), …, x_(n))`.
Source: https://doi.org/10.1111/1468-0262.00371 -/
noncomputable def ascendingPrice {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  u fun i => if i.val ≤ 1 then kthHighest x 2 else kthHighest x (i.val + 1)

/-- **Athey–Haile / Guerre–Perrigne–Vuong identification.** With `n ≥ 2` bidders:
(1) in symmetric IPV, `Pr(V_{(k:n)} ≤ v)` is the order-statistic transform of `F_V`, which is
injective on `[0,1]`-valued `F`, and for prices `G_{n-1:n} = φ_n(F_V)` with
`φ_n(s) = n s^{n-1} - (n-1) s^n` strictly increasing on `[0,1]`;
(2) in first-price auctions with all bids observed, if `β` is the strictly increasing symmetric
equilibrium for a continuous positive value density, with bid distribution `G`, then for
`v̲ < v ≤ v̄`, `β(v) = v - ∫_{v̲}^v F^{n-1} / F(v)^{n-1}`, each interior bid `b = β(v)` satisfies
`v = ξ(b) = b + G(b)/((n-1) g(b))` and `F_V(ξ(b)) = G(b)`, and two value densities with the
same equilibrium bid distribution have the same `F_V`; (3) prices from `n` and `n2` bidders
generated by one `F_V` recover the same `F_V`; (4) in asymmetric IPV with continuous values
and identical supports, the joint law of price and winner identity determines every `F_i`;
(5) the affiliated private values model is not identified from the price law, and for `n ≥ 3`
and one symmetric affiliated signal density on `[0,1]ⁿ`, two symmetric, strictly increasing
common-value payoffs that differ with positive probability induce the same ascending-auction
price law, `u(x_(2), x_(2), x_(3), …)`.
Sources: https://doi.org/10.1111/1468-0262.00371; https://doi.org/10.1111/1468-0262.00123 -/
theorem_wanted athey_haile_gpv_auction_identification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    2 ≤ n →
    (∀ (V : Fin n → Ω → ℝ) (F : ℝ → ℝ), (∀ i, Measurable (V i)) → iIndepFun V P →
      (∀ i x, (P {ω | V i ω ≤ x}).toReal = F x) → ∀ k v, 1 ≤ k → k ≤ n →
        (P {ω | k ≤ (Finset.univ.filter fun i => V i ω ≤ v).card}).toReal =
          orderStatCDF n k F v) ∧
    (∀ k, 1 ≤ k → k ≤ n → ∀ F1 F2 : ℝ → ℝ, (∀ v, F1 v ∈ Set.Icc (0 : ℝ) 1) →
      (∀ v, F2 v ∈ Set.Icc (0 : ℝ) 1) → orderStatCDF n k F1 = orderStatCDF n k F2 →
      F1 = F2) ∧
    (∀ (F : ℝ → ℝ) (v : ℝ), orderStatCDF n (n - 1) F v =
      n * F v ^ (n - 1) - ((n : ℝ) - 1) * F v ^ n) ∧
    StrictMonoOn (fun s : ℝ => n * s ^ (n - 1) - ((n : ℝ) - 1) * s ^ n) (Set.Icc 0 1) ∧
    (∀ (f β G : ℝ → ℝ) (vl vh : ℝ), IsRegularValueDensity f vl vh →
      IsSymmetricFirstPriceEquilibrium n f vl vh β G →
      (∀ v ∈ Set.Ioc vl vh, β v = firstPriceBid n (valueCDF f vl vh) vl v) ∧
      ∀ v ∈ Set.Ioo vl vh, ∃ g : ℝ, 0 < g ∧ HasDerivAt G g (β v) ∧
        v = β v + G (β v) / (((n : ℝ) - 1) * g) ∧ valueCDF f vl vh v = G (β v)) ∧
    (∀ (f1 f2 β1 β2 G : ℝ → ℝ) (vl vh : ℝ), IsRegularValueDensity f1 vl vh →
      IsRegularValueDensity f2 vl vh → IsSymmetricFirstPriceEquilibrium n f1 vl vh β1 G →
      IsSymmetricFirstPriceEquilibrium n f2 vl vh β2 G →
      ∀ v ∈ Set.Icc vl vh, valueCDF f1 vl vh v = valueCDF f2 vl vh v) ∧
    (∀ n2, 2 ≤ n2 → ∀ F F1 F2 : ℝ → ℝ, (∀ v, F v ∈ Set.Icc (0 : ℝ) 1) →
      (∀ v, F1 v ∈ Set.Icc (0 : ℝ) 1) → (∀ v, F2 v ∈ Set.Icc (0 : ℝ) 1) →
      orderStatCDF n (n - 1) F1 = orderStatCDF n (n - 1) F →
      orderStatCDF n2 (n2 - 1) F2 = orderStatCDF n2 (n2 - 1) F → F1 = F2) ∧
    (∀ V U : Fin n → Ω → ℝ, (∀ i, Measurable (V i)) → (∀ i, Measurable (U i)) →
      iIndepFun V P → iIndepFun U P →
      (∀ i x, P {ω | V i ω = x} = 0) → (∀ i x, P {ω | U i ω = x} = 0) →
      (∀ i j, SameSupport P (V i) (V j)) → (∀ i j, SameSupport P (U i) (U j)) →
      (∀ i v, P (WinsAtPriceAtMost V i v) = P (WinsAtPriceAtMost U i v)) →
      ∀ i x, P {ω | V i ω ≤ x} = P {ω | U i ω ≤ x}) ∧
    (∃ f1 f2 : (Fin n → ℝ) → ℝ, IsAffiliatedDensity f1 ∧ IsAffiliatedDensity f2 ∧
      densityLaw f1 ≠ densityLaw f2 ∧
      ∀ v : ℝ, densityLaw f1 {x | secondHighest x ≤ v} =
        densityLaw f2 {x | secondHighest x ≤ v}) ∧
    (3 ≤ n → ∃ (f u1 u2 : (Fin n → ℝ) → ℝ),
      IsAffiliatedDensity f ∧ (∀ x, f x ≠ 0 → ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), f (x ∘ σ) = f x) ∧
      IsCommonValuePayoff u1 ∧ IsCommonValuePayoff u2 ∧
      0 < densityLaw f {x | u1 x ≠ u2 x} ∧
      ∀ v : ℝ, densityLaw f {x | ascendingPrice u1 x ≤ v} =
        densityLaw f {x | ascendingPrice u2 x ≤ v})

end WantedExt.Economics.DiscreteChoiceAuctionIdentificationWanted
