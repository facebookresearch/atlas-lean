/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.NashCorrelatedBridge
import MathlibExt.GameTheory.MixedNashSupport
import MathlibExt.GameTheory.MixedPayoffComputations

@[expose] public section

/-! # Price of anarchy and price of stability

For a finite strategic game in cost form (players `ι`, strategies `S i`, costs `cost i s`) the
social cost of a profile is `C(s) = ∑ᵢ costᵢ(s)` (`NoRegretDynamics.socialCost`) and the optimal
social cost is `OPT = min_s C(s)` (`optCost`). For a class `E` of equilibria, viewed as
probability distributions on profiles, the *price of anarchy* is `sup_{μ ∈ E} E_μ[C] / OPT` and
the *price of stability* is `inf_{μ ∈ E} E_μ[C] / OPT`.

Both measures are undefined when `OPT ≤ 0`, when the class is empty, or when a member of
`E` is not a distribution, so they are stated as
relations, without division: `IsPriceOfAnarchy cost E ρ` says that `0 < OPT` and that `ρ · OPT`
is the least upper bound of the expected social costs of the members of `E`. Since `ℝ` has no
least element, no `ρ` satisfies it for an empty class (`IsPriceOfAnarchy.nonempty`); for a
nonempty class of distributions with `0 < OPT` exactly one does (`exists_isPriceOfAnarchy`,
`IsPriceOfAnarchy.unique`). `IsPriceOfStability` uses the greatest lower bound instead.

The four classes are the pure Nash equilibria (as point masses), the mixed Nash equilibria of
the payoffs `-cost` (as product distributions), the correlated equilibria and the coarse
correlated equilibria. Each is contained in the next, so their prices of anarchy increase along
the chain; in a `(λ, μ)`-smooth game with `μ < 1` they are all at most `λ / (1 - μ)`.

## Main definitions

* `optCost`: the optimal social cost.
* `pureNashEquilibria`, `mixedNashEquilibria`, `correlatedEquilibria`,
  `coarseCorrelatedEquilibria`: the four equilibrium classes, as sets of distributions.
* `IsPriceOfAnarchy`, `IsPriceOfStability`: `ρ` is the price of anarchy, resp. of stability, of
  a class.

## Main results

* `isPriceOfAnarchy_iff`, `isPriceOfStability_iff`: the relations are the supremum and the
  infimum of the ratios `E_μ[C] / OPT`.
* `exists_isPriceOfAnarchy`, `IsPriceOfAnarchy.unique`, `IsPriceOfAnarchy.nonempty`,
  `IsPriceOfAnarchy.one_le`, `IsPriceOfAnarchy.mono`, and their price-of-stability analogues.
* `IsSmooth.socialCost_le_of_isPureNash`: the smoothness bound for pure Nash equilibria.
* `IsSmooth.isPriceOfAnarchy_le`: in a `(λ, μ)`-smooth game with `μ < 1`, any price of anarchy
  of a class of coarse correlated equilibria is at most `λ / (1 - μ)`.
* `exists_isPriceOfAnarchy_chain`, `exists_isPriceOfAnarchy_mixed_chain`,
  `IsSmooth.exists_isPriceOfAnarchy_chain_le`: equilibrium classes order the prices of anarchy.

## References

* E. Koutsoupias and C. Papadimitriou, "Worst-case equilibria", STACS 1999, LNCS 1563,
  404–413.
* E. Anshelevich, A. Dasgupta, J. Kleinberg, É. Tardos, T. Wexler and T. Roughgarden,
  "The price of stability for network design with fair cost allocation", SIAM J. Comput.
  38(4) (2008), 1602–1623.
* T. Roughgarden, "Intrinsic robustness of the price of anarchy", J. ACM 62(5) (2015),
  Article 32, §1, Definition 2.1, inequalities (3)–(5) and Theorem 3.2.
-/

namespace MathlibExt.GameTheory.PriceOfAnarchy

open Finset Convexity
open MathlibExt.GameTheory.NoRegretDynamics (IsDistribution IsCoarseCorrelatedEq socialCost
  IsSmooth)
open MathlibExt.GameTheory.PotentialGame (IsPureNash)
open MathlibExt.GameTheory.CorrelatedEquilibrium (IsCorrelatedEq productDist)
open MathlibExt.GameTheory.MixedNashExistence (IsMixedNash)

variable {ι : Type*} [Fintype ι] {S : ι → Type*}

/-! ### The optimal social cost -/

/-- The **optimal social cost** `OPT = min_s C(s)` of the game with costs `cost`; the minimum is
attained when every strategy set is finite and nonempty (`isLeast_optCost`). With no profiles
the infimum is `0`, and neither measure below is defined. -/
noncomputable def optCost (cost : ι → (∀ i, S i) → ℝ) : ℝ :=
  ⨅ s, socialCost cost s

/-- `OPT` is at most the social cost of every profile. -/
theorem optCost_le_socialCost [∀ i, Finite (S i)] (cost : ι → (∀ i, S i) → ℝ) (s : ∀ i, S i) :
    optCost cost ≤ socialCost cost s := by
  unfold optCost
  exact ciInf_le (Set.finite_range _).bddBelow s

/-- With nonempty strategy sets, `OPT` is the least social cost of a profile. -/
theorem isLeast_optCost [∀ i, Finite (S i)] [∀ i, Nonempty (S i)] (cost : ι → (∀ i, S i) → ℝ) :
    IsLeast (Set.range (socialCost cost)) (optCost cost) := by
  obtain ⟨s₀, hs₀⟩ := Finite.exists_min (socialCost cost)
  have heq : optCost cost = socialCost cost s₀ :=
    le_antisymm (optCost_le_socialCost cost s₀) (le_ciInf hs₀)
  rw [heq]
  refine ⟨Set.mem_range_self s₀, fun x hx => ?_⟩
  obtain ⟨s, rfl⟩ := hx
  exact hs₀ s

/-- The expected social cost of a distribution on profiles is at least `OPT`. -/
theorem optCost_le_sum_mul_socialCost [DecidableEq ι] [∀ i, Fintype (S i)]
    {cost : ι → (∀ i, S i) → ℝ} {μ : (∀ i, S i) → ℝ}
    (hμ : IsDistribution μ) : optCost cost ≤ ∑ s, μ s * socialCost cost s := by
  have h1 : ∀ s, optCost cost ≤ socialCost cost s := fun s => optCost_le_socialCost cost s
  calc optCost cost = ∑ s, μ s * optCost cost := by
        rw [← Finset.sum_mul, hμ.2, one_mul]
    _ ≤ ∑ s, μ s * socialCost cost s :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (hμ.1 s)

/-! ### The four equilibrium classes -/

/-- The **pure Nash equilibria** (`PotentialGame.IsPureNash`), as the point masses at those
profiles. -/
def pureNashEquilibria [DecidableEq ι] [∀ i, DecidableEq (S i)] (cost : ι → (∀ i, S i) → ℝ) :
    Set ((∀ i, S i) → ℝ) :=
  {μ | ∃ s, IsPureNash cost s ∧ μ = fun t => if t = s then 1 else 0}

/-- The **mixed Nash equilibria** for the payoffs `-cost` (`MixedNashExistence.IsMixedNash`), as
the product distributions `s ↦ ∏ᵢ σᵢ(sᵢ)` of their mixed strategies. -/
def mixedNashEquilibria [DecidableEq ι] [∀ i, Fintype (S i)] (cost : ι → (∀ i, S i) → ℝ) :
    Set ((∀ i, S i) → ℝ) :=
  {μ | ∃ σ : ∀ i, StdSimplex ℝ (S i), IsMixedNash (fun i s => -cost i s) σ ∧
    μ = productDist fun i => (σ i).weights}

/-- The **correlated equilibria** (`CorrelatedEquilibrium.IsCorrelatedEq` with `ε = 0`). -/
def correlatedEquilibria [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (cost : ι → (∀ i, S i) → ℝ) : Set ((∀ i, S i) → ℝ) :=
  {μ | IsCorrelatedEq cost μ 0}

/-- The **coarse correlated equilibria** (`NoRegretDynamics.IsCoarseCorrelatedEq` with
`ε = 0`). -/
def coarseCorrelatedEquilibria [DecidableEq ι] [∀ i, Fintype (S i)]
    (cost : ι → (∀ i, S i) → ℝ) : Set ((∀ i, S i) → ℝ) :=
  {μ | IsCoarseCorrelatedEq cost μ 0}

/-- The expected social cost of a pure Nash equilibrium is its social cost. -/
theorem image_pureNashEquilibria [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (cost : ι → (∀ i, S i) → ℝ) :
    (fun μ => ∑ s, μ s * socialCost cost s) '' pureNashEquilibria cost =
      socialCost cost '' {s | IsPureNash cost s} := by
  have hdirac : ∀ s : ∀ i, S i,
      ∑ t, (if t = s then (1 : ℝ) else 0) * socialCost cost t = socialCost cost s := by
    intro s
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext x
  constructor
  · rintro ⟨μ, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, (hdirac s).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hdirac s⟩

/-- The pure Nash class is nonempty exactly when the game has a pure Nash equilibrium. -/
theorem pureNashEquilibria_nonempty_iff [DecidableEq ι] [∀ i, DecidableEq (S i)]
    (cost : ι → (∀ i, S i) → ℝ) :
    (pureNashEquilibria cost).Nonempty ↔ ∃ s, IsPureNash cost s := by
  constructor
  · rintro ⟨μ, s, hs, _⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨_, s, hs, rfl⟩

/-- **Nash's theorem**: with nonempty strategy sets the mixed Nash class is nonempty. -/
theorem mixedNashEquilibria_nonempty [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (cost : ι → (∀ i, S i) → ℝ) :
    (mixedNashEquilibria cost).Nonempty := by
  obtain ⟨σ, hσ⟩ :=
    MathlibExt.GameTheory.MixedNashExistence.exists_isMixedNash (fun i s => -cost i s)
  exact ⟨_, σ, hσ, rfl⟩

/-- A pure Nash equilibrium is a mixed Nash equilibrium in which every player plays the point
mass at its strategy; the product of these point masses is the point mass at the profile. -/
theorem pureNashEquilibria_subset_mixedNashEquilibria [DecidableEq ι] [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] (cost : ι → (∀ i, S i) → ℝ) :
    pureNashEquilibria cost ⊆ mixedNashEquilibria cost := by
  intro μ hμ
  obtain ⟨s, hs, rfl⟩ := hμ
  refine ⟨fun i => (StdSimplex.single (s i) : StdSimplex ℝ (S i)), ?_, ?_⟩
  · rw [MathlibExt.GameTheory.MixedNashExistence.isMixedNash_iff_forall_pureExpectedPayoff_le]
    intro i a
    have hσ : Function.update (fun j => (StdSimplex.single (s j) : StdSimplex ℝ (S j))) i
        (StdSimplex.single a) =
        fun j => StdSimplex.single ((Function.update s i a) j) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
      · have h1 : Function.update (fun j => (StdSimplex.single (s j) : StdSimplex ℝ (S j))) i
            (StdSimplex.single a) j = StdSimplex.single (s j) :=
            Function.update_of_ne hj _ _
        have h2 : (Function.update s i a) j = s j := Function.update_of_ne hj _ _
        rw [h1, h2]
    rw [MathlibExt.GameTheory.MixedNashExistence.pureExpectedPayoff, hσ,
      MathlibExt.GameTheory.MixedNashExistence.expectedPayoff_single,
      MathlibExt.GameTheory.MixedNashExistence.expectedPayoff_single]
    exact neg_le_neg (hs i a)
  · funext t
    simp only [productDist, StdSimplex.weights_single, Finsupp.single_apply]
    by_cases ht : t = s
    · subst ht
      simp
    · simp only [ht, ite_false]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp ht
      have hfactor : (fun i => if s i = t i then (1 : ℝ) else 0) j = 0 := by
        simp [Ne.symm hj]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) hfactor).symm

/-- Mixed Nash equilibria are correlated equilibria (`NashCorrelatedBridge`). -/
theorem mixedNashEquilibria_subset_correlatedEquilibria [DecidableEq ι] [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] (cost : ι → (∀ i, S i) → ℝ) :
    mixedNashEquilibria cost ⊆ correlatedEquilibria cost := by
  intro μ hμ
  obtain ⟨σ, hσ, rfl⟩ := hμ
  have h :=
    MathlibExt.GameTheory.NashCorrelatedBridge.isCorrelatedEq_productDist_of_isMixedNash hσ
  have heq : (fun i s => - -cost i s) = cost := by
    funext i s
    exact neg_neg _
  rw [← heq]
  exact h

/-- Correlated equilibria are coarse correlated equilibria. -/
theorem correlatedEquilibria_subset_coarseCorrelatedEquilibria [DecidableEq ι]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (cost : ι → (∀ i, S i) → ℝ) :
    correlatedEquilibria cost ⊆ coarseCorrelatedEquilibria cost := by
  intro μ hμ
  exact hμ.isCoarseCorrelatedEq (fun i => by simp)

/-- Coarse correlated equilibria, hence the members of all four classes, are distributions. -/
theorem isDistribution_of_mem_coarseCorrelatedEquilibria [DecidableEq ι] [∀ i, Fintype (S i)]
    {cost : ι → (∀ i, S i) → ℝ}
    {μ : (∀ i, S i) → ℝ} (hμ : μ ∈ coarseCorrelatedEquilibria cost) : IsDistribution μ := by
  exact hμ.1

/-! ### Price of anarchy and price of stability -/

/-- `ρ` is the **price of anarchy** of the class `E` of distributions on profiles: the optimal
social cost `OPT` is positive and `ρ · OPT` is the least upper bound of the expected social costs
`∑ₛ μ(s) C(s)` of the members `μ` of `E`, that is, `ρ = sup_{μ ∈ E} E_μ[C] / OPT`
(Koutsoupias and Papadimitriou 1999; Roughgarden 2015, §1). No `ρ` qualifies when `E` is empty
(`IsPriceOfAnarchy.nonempty`), when `OPT ≤ 0`, or when a member of `E` is not a distribution:
the price of anarchy is then undefined. -/
def IsPriceOfAnarchy [DecidableEq ι] [∀ i, Fintype (S i)] (cost : ι → (∀ i, S i) → ℝ)
    (E : Set ((∀ i, S i) → ℝ)) (ρ : ℝ) : Prop :=
  (∀ μ ∈ E, IsDistribution μ) ∧ 0 < optCost cost ∧
    IsLUB ((fun μ => ∑ s, μ s * socialCost cost s) '' E) (ρ * optCost cost)

/-- `ρ` is the **price of stability** of the class `E` of distributions: `OPT` is positive and
`ρ · OPT` is the
greatest lower bound of the expected social costs of the members of `E`, that is,
`ρ = inf_{μ ∈ E} E_μ[C] / OPT` (Anshelevich et al. 2008). It is undefined when `E` is empty
(`IsPriceOfStability.nonempty`), when `OPT ≤ 0`, or when a member of `E` is not a
distribution. -/
def IsPriceOfStability [DecidableEq ι] [∀ i, Fintype (S i)] (cost : ι → (∀ i, S i) → ℝ)
    (E : Set ((∀ i, S i) → ℝ)) (ρ : ℝ) : Prop :=
  (∀ μ ∈ E, IsDistribution μ) ∧ 0 < optCost cost ∧
    IsGLB ((fun μ => ∑ s, μ s * socialCost cost s) '' E) (ρ * optCost cost)

section Measures

variable [DecidableEq ι] [∀ i, Fintype (S i)] {cost : ι → (∀ i, S i) → ℝ}
  {E E' : Set ((∀ i, S i) → ℝ)} {ρ ρ' r : ℝ}

/-- The price of anarchy is the least upper bound of the ratios `E_μ[C] / OPT` over the class
of distributions, with `OPT > 0`. -/
theorem isPriceOfAnarchy_iff : IsPriceOfAnarchy cost E ρ ↔ (∀ μ ∈ E, IsDistribution μ) ∧
    0 < optCost cost ∧
    IsLUB ((fun μ => (∑ s, μ s * socialCost cost s) / optCost cost) '' E) ρ := by
  constructor
  · rintro ⟨hdist, hopt, hlub⟩
    refine ⟨hdist, hopt, ?_, ?_⟩
    · rintro y ⟨μ, hμ, rfl⟩
      rw [div_le_iff₀ hopt]
      exact hlub.1 (Set.mem_image_of_mem _ hμ)
    · intro b hb
      have hub : b * optCost cost ∈
          upperBounds ((fun μ => ∑ s, μ s * socialCost cost s) '' E) := by
        rintro x ⟨μ, hμ, rfl⟩
        have h := hb (Set.mem_image_of_mem
          (fun μ => (∑ s, μ s * socialCost cost s) / optCost cost) hμ)
        rwa [div_le_iff₀ hopt] at h
      have hle : ρ * optCost cost ≤ b * optCost cost := hlub.2 hub
      exact le_of_mul_le_mul_right hle hopt
  · rintro ⟨hdist, hopt, hlub⟩
    refine ⟨hdist, hopt, ?_, ?_⟩
    · rintro x ⟨μ, hμ, rfl⟩
      have h := hlub.1 (Set.mem_image_of_mem
        (fun μ => (∑ s, μ s * socialCost cost s) / optCost cost) hμ)
      rwa [div_le_iff₀ hopt] at h
    · intro b hb
      have hub : b / optCost cost ∈
          upperBounds ((fun μ => (∑ s, μ s * socialCost cost s) / optCost cost) '' E) := by
        rintro y ⟨μ, hμ, rfl⟩
        have h := hb (Set.mem_image_of_mem _ hμ)
        exact (div_le_div_iff_of_pos_right hopt).mpr h
      have hle : ρ ≤ b / optCost cost := hlub.2 hub
      rwa [le_div_iff₀ hopt] at hle

/-- The price of stability is the greatest lower bound of the ratios `E_μ[C] / OPT` over the
class of distributions, with `OPT > 0`. -/
theorem isPriceOfStability_iff : IsPriceOfStability cost E ρ ↔ (∀ μ ∈ E, IsDistribution μ) ∧
    0 < optCost cost ∧
    IsGLB ((fun μ => (∑ s, μ s * socialCost cost s) / optCost cost) '' E) ρ := by
  constructor
  · rintro ⟨hdist, hopt, hglb⟩
    refine ⟨hdist, hopt, ?_, ?_⟩
    · rintro y ⟨μ, hμ, rfl⟩
      rw [le_div_iff₀ hopt]
      exact hglb.1 (Set.mem_image_of_mem _ hμ)
    · intro b hb
      have hlow : b * optCost cost ∈
          lowerBounds ((fun μ => ∑ s, μ s * socialCost cost s) '' E) := by
        rintro x ⟨μ, hμ, rfl⟩
        have h := hb (Set.mem_image_of_mem
          (fun μ => (∑ s, μ s * socialCost cost s) / optCost cost) hμ)
        rwa [le_div_iff₀ hopt] at h
      have hle : b * optCost cost ≤ ρ * optCost cost := hglb.2 hlow
      exact le_of_mul_le_mul_right hle hopt
  · rintro ⟨hdist, hopt, hglb⟩
    refine ⟨hdist, hopt, ?_, ?_⟩
    · rintro x ⟨μ, hμ, rfl⟩
      have h := hglb.1 (Set.mem_image_of_mem
        (fun μ => (∑ s, μ s * socialCost cost s) / optCost cost) hμ)
      rwa [le_div_iff₀ hopt] at h
    · intro b hb
      have hlow : b / optCost cost ∈
          lowerBounds ((fun μ => (∑ s, μ s * socialCost cost s) / optCost cost) '' E) := by
        rintro y ⟨μ, hμ, rfl⟩
        have h := hb (Set.mem_image_of_mem _ hμ)
        exact (div_le_div_iff_of_pos_right hopt).mpr h
      have hle : b / optCost cost ≤ ρ := hglb.2 hlow
      rwa [div_le_iff₀ hopt] at hle

/-- A class with a price of anarchy is nonempty. -/
theorem IsPriceOfAnarchy.nonempty (h : IsPriceOfAnarchy cost E ρ) : E.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  obtain ⟨_, hopt, hlub⟩ := h
  rw [hempty, Set.image_empty] at hlub
  have hmem : ∀ b : ℝ, b ∈ upperBounds (∅ : Set ℝ) := fun b x hx =>
    absurd hx (Set.notMem_empty x)
  have hle := hlub.2 (hmem (ρ * optCost cost - 1))
  linarith

/-- The price of anarchy of a class is unique. -/
theorem IsPriceOfAnarchy.unique (h : IsPriceOfAnarchy cost E ρ)
    (h' : IsPriceOfAnarchy cost E ρ') : ρ = ρ' := by
  obtain ⟨_, hopt, hlub⟩ := h
  obtain ⟨_, _, hlub'⟩ := h'
  have heq : ρ * optCost cost = ρ' * optCost cost := hlub.unique hlub'
  exact mul_right_cancel₀ hopt.ne' heq

/-- Bounds on the price of anarchy are ratio-free: `ρ ≤ r` exactly when every member of `E` has
expected social cost at most `r · OPT`. -/
theorem IsPriceOfAnarchy.le_iff (h : IsPriceOfAnarchy cost E ρ) :
    ρ ≤ r ↔ ∀ μ ∈ E, ∑ s, μ s * socialCost cost s ≤ r * optCost cost := by
  obtain ⟨_, hopt, hlub⟩ := h
  constructor
  · intro hle μ hμ
    have h1 : ∑ s, μ s * socialCost cost s ≤ ρ * optCost cost :=
      hlub.1 (Set.mem_image_of_mem _ hμ)
    have h2 : ρ * optCost cost ≤ r * optCost cost :=
      mul_le_mul_of_nonneg_right hle hopt.le
    exact le_trans h1 h2
  · intro hall
    have hub : r * optCost cost ∈
        upperBounds ((fun μ => ∑ s, μ s * socialCost cost s) '' E) := by
      rintro x ⟨μ, hμ, rfl⟩
      exact hall μ hμ
    have hle : ρ * optCost cost ≤ r * optCost cost := hlub.2 hub
    exact le_of_mul_le_mul_right hle hopt

/-- A nonempty class of distributions has a price of anarchy when `OPT > 0`. -/
theorem exists_isPriceOfAnarchy (hopt : 0 < optCost cost) (hne : E.Nonempty)
    (hE : ∀ μ ∈ E, IsDistribution μ) : ∃ ρ, IsPriceOfAnarchy cost E ρ := by
  have hSne : ((fun μ => ∑ s, μ s * socialCost cost s) '' E).Nonempty :=
    hne.image _
  have hBdd : BddAbove ((fun μ => ∑ s, μ s * socialCost cost s) '' E) := by
    refine ⟨∑ s, |socialCost cost s|, ?_⟩
    rintro x ⟨μ, hμ, rfl⟩
    have hμd := hE μ hμ
    have hle1 : ∀ s, μ s ≤ 1 := fun s => by
      have h := Finset.single_le_sum (fun t _ => hμd.1 t) (Finset.mem_univ s)
      rwa [hμd.2] at h
    calc ∑ s, μ s * socialCost cost s ≤ ∑ s, μ s * |socialCost cost s| :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hμd.1 s)
      _ ≤ ∑ s, |socialCost cost s| := Finset.sum_le_sum fun s _ => by
          calc μ s * |socialCost cost s| ≤ 1 * |socialCost cost s| :=
                mul_le_mul_of_nonneg_right (hle1 s) (abs_nonneg _)
            _ = |socialCost cost s| := one_mul _
  have hlub : IsLUB ((fun μ => ∑ s, μ s * socialCost cost s) '' E)
      (sSup ((fun μ => ∑ s, μ s * socialCost cost s) '' E)) :=
    isLUB_csSup hSne hBdd
  refine ⟨sSup ((fun μ => ∑ s, μ s * socialCost cost s) '' E) / optCost cost, hE, hopt, ?_⟩
  have heq : sSup ((fun μ => ∑ s, μ s * socialCost cost s) '' E) / optCost cost *
      optCost cost = sSup ((fun μ => ∑ s, μ s * socialCost cost s) '' E) :=
    div_mul_cancel₀ _ hopt.ne'
  rw [heq]
  exact hlub

/-- The price of anarchy of a class of distributions is at least `1`. -/
theorem IsPriceOfAnarchy.one_le (h : IsPriceOfAnarchy cost E ρ) : 1 ≤ ρ := by
  obtain ⟨hE, hopt, hlub⟩ := h
  obtain ⟨μ0, hμ0⟩ := IsPriceOfAnarchy.nonempty ⟨hE, hopt, hlub⟩
  have h1 : optCost cost ≤ ∑ s, μ0 s * socialCost cost s :=
    optCost_le_sum_mul_socialCost (hE μ0 hμ0)
  have h2 : ∑ s, μ0 s * socialCost cost s ≤ ρ * optCost cost :=
    hlub.1 (Set.mem_image_of_mem _ hμ0)
  have h3 : 1 * optCost cost ≤ ρ * optCost cost := by
    calc 1 * optCost cost = optCost cost := one_mul _
      _ ≤ ∑ s, μ0 s * socialCost cost s := h1
      _ ≤ ρ * optCost cost := h2
  exact le_of_mul_le_mul_right h3 hopt

/-- The price of anarchy is monotone in the class. -/
theorem IsPriceOfAnarchy.mono (h : IsPriceOfAnarchy cost E ρ)
    (h' : IsPriceOfAnarchy cost E' ρ') (hE : E ⊆ E') : ρ ≤ ρ' := by
  obtain ⟨_, hopt, hlub⟩ := h
  obtain ⟨_, _, hlub'⟩ := h'
  have hsub : (fun μ => ∑ s, μ s * socialCost cost s) '' E ⊆
      (fun μ => ∑ s, μ s * socialCost cost s) '' E' :=
    Set.image_mono hE
  have hub : ρ' * optCost cost ∈
      upperBounds ((fun μ => ∑ s, μ s * socialCost cost s) '' E) := fun x hx =>
    hlub'.1 (hsub hx)
  have hle : ρ * optCost cost ≤ ρ' * optCost cost := hlub.2 hub
  exact le_of_mul_le_mul_right hle hopt

/-- A class with a price of stability is nonempty. -/
theorem IsPriceOfStability.nonempty (h : IsPriceOfStability cost E ρ) : E.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  obtain ⟨_, hopt, hglb⟩ := h
  rw [hempty, Set.image_empty] at hglb
  have hmem : ∀ b : ℝ, b ∈ lowerBounds (∅ : Set ℝ) := fun b x hx =>
    absurd hx (Set.notMem_empty x)
  have hle := hglb.2 (hmem (ρ * optCost cost + 1))
  linarith

/-- The price of stability of a class is unique. -/
theorem IsPriceOfStability.unique (h : IsPriceOfStability cost E ρ)
    (h' : IsPriceOfStability cost E ρ') : ρ = ρ' := by
  obtain ⟨_, hopt, hglb⟩ := h
  obtain ⟨_, _, hglb'⟩ := h'
  have heq : ρ * optCost cost = ρ' * optCost cost := hglb.unique hglb'
  exact mul_right_cancel₀ hopt.ne' heq

/-- Lower bounds on the price of stability are ratio-free: `r ≤ ρ` exactly when every member of
`E` has expected social cost at least `r · OPT`. -/
theorem IsPriceOfStability.le_iff (h : IsPriceOfStability cost E ρ) :
    r ≤ ρ ↔ ∀ μ ∈ E, r * optCost cost ≤ ∑ s, μ s * socialCost cost s := by
  obtain ⟨_, hopt, hglb⟩ := h
  constructor
  · intro hle μ hμ
    have h1 : ρ * optCost cost ≤ ∑ s, μ s * socialCost cost s :=
      hglb.1 (Set.mem_image_of_mem _ hμ)
    have h2 : r * optCost cost ≤ ρ * optCost cost :=
      mul_le_mul_of_nonneg_right hle hopt.le
    exact le_trans h2 h1
  · intro hall
    have hlow : r * optCost cost ∈
        lowerBounds ((fun μ => ∑ s, μ s * socialCost cost s) '' E) := by
      rintro x ⟨μ, hμ, rfl⟩
      exact hall μ hμ
    have hle : r * optCost cost ≤ ρ * optCost cost := hglb.2 hlow
    exact le_of_mul_le_mul_right hle hopt

/-- A nonempty class of distributions has a price of stability when `OPT > 0`. -/
theorem exists_isPriceOfStability (hopt : 0 < optCost cost) (hne : E.Nonempty)
    (hE : ∀ μ ∈ E, IsDistribution μ) : ∃ ρ, IsPriceOfStability cost E ρ := by
  have hSne : ((fun μ => ∑ s, μ s * socialCost cost s) '' E).Nonempty :=
    hne.image _
  have hBdd : BddBelow ((fun μ => ∑ s, μ s * socialCost cost s) '' E) := by
    refine ⟨-(∑ s, |socialCost cost s|), ?_⟩
    rintro x ⟨μ, hμ, rfl⟩
    have hμd := hE μ hμ
    have hle1 : ∀ s, μ s ≤ 1 := fun s => by
      have h := Finset.single_le_sum (fun t _ => hμd.1 t) (Finset.mem_univ s)
      rwa [hμd.2] at h
    have h1 : ∀ s, -|socialCost cost s| ≤ μ s * socialCost cost s := fun s => by
      have hC : -|socialCost cost s| ≤ socialCost cost s := neg_abs_le _
      have h2 : μ s * (-|socialCost cost s|) ≤ μ s * socialCost cost s :=
        mul_le_mul_of_nonneg_left hC (hμd.1 s)
      have hμ1 : μ s * |socialCost cost s| ≤ |socialCost cost s| := by
        calc μ s * |socialCost cost s| ≤ 1 * |socialCost cost s| :=
              mul_le_mul_of_nonneg_right (hle1 s) (abs_nonneg _)
          _ = |socialCost cost s| := one_mul _
      have heq : μ s * (-|socialCost cost s|) = -(μ s * |socialCost cost s|) := by ring
      have h3 : -|socialCost cost s| ≤ μ s * (-|socialCost cost s|) := by
        rw [heq]
        exact neg_le_neg hμ1
      exact le_trans h3 h2
    have hsum : ∑ s, -|socialCost cost s| ≤ ∑ s, μ s * socialCost cost s :=
      Finset.sum_le_sum fun s _ => h1 s
    have heq : ∑ s, -|socialCost cost s| = -(∑ s, |socialCost cost s|) :=
      Finset.sum_neg_distrib _
    rw [heq] at hsum
    exact hsum
  have hglb : IsGLB ((fun μ => ∑ s, μ s * socialCost cost s) '' E)
      (sInf ((fun μ => ∑ s, μ s * socialCost cost s) '' E)) :=
    isGLB_csInf hSne hBdd
  refine ⟨sInf ((fun μ => ∑ s, μ s * socialCost cost s) '' E) / optCost cost, hE, hopt, ?_⟩
  have heq : sInf ((fun μ => ∑ s, μ s * socialCost cost s) '' E) / optCost cost *
      optCost cost = sInf ((fun μ => ∑ s, μ s * socialCost cost s) '' E) :=
    div_mul_cancel₀ _ hopt.ne'
  rw [heq]
  exact hglb

/-- The price of stability of a class of distributions is at least `1`. -/
theorem IsPriceOfStability.one_le (h : IsPriceOfStability cost E ρ) : 1 ≤ ρ := by
  obtain ⟨hE, hopt, hglb⟩ := h
  have hlow : 1 * optCost cost ∈
      lowerBounds ((fun μ => ∑ s, μ s * socialCost cost s) '' E) := by
    rintro x ⟨μ, hμ, rfl⟩
    rw [one_mul]
    exact optCost_le_sum_mul_socialCost (hE μ hμ)
  have hle : 1 * optCost cost ≤ ρ * optCost cost := hglb.2 hlow
  exact le_of_mul_le_mul_right hle hopt

/-- The price of stability is antitone in the class. -/
theorem IsPriceOfStability.mono (h : IsPriceOfStability cost E ρ)
    (h' : IsPriceOfStability cost E' ρ') (hE : E ⊆ E') : ρ' ≤ ρ := by
  obtain ⟨_, hopt, hglb⟩ := h
  obtain ⟨_, _, hglb'⟩ := h'
  have hsub : (fun μ => ∑ s, μ s * socialCost cost s) '' E ⊆
      (fun μ => ∑ s, μ s * socialCost cost s) '' E' :=
    Set.image_mono hE
  have hlow : ρ' * optCost cost ∈
      lowerBounds ((fun μ => ∑ s, μ s * socialCost cost s) '' E) := fun x hx =>
    hglb'.1 (hsub hx)
  have hle : ρ' * optCost cost ≤ ρ * optCost cost := hglb.2 hlow
  exact le_of_mul_le_mul_right hle hopt

/-- The price of stability of a class is at most its price of anarchy. -/
theorem IsPriceOfStability.le_isPriceOfAnarchy (h : IsPriceOfStability cost E ρ)
    (h' : IsPriceOfAnarchy cost E ρ') : ρ ≤ ρ' := by
  obtain ⟨hdist, hopt, hglb⟩ := h
  obtain ⟨_, _, hlub⟩ := h'
  obtain ⟨μ0, hμ0⟩ := IsPriceOfStability.nonempty ⟨hdist, hopt, hglb⟩
  have h1 : ρ * optCost cost ≤ ∑ s, μ0 s * socialCost cost s :=
    hglb.1 (Set.mem_image_of_mem _ hμ0)
  have h2 : ∑ s, μ0 s * socialCost cost s ≤ ρ' * optCost cost :=
    hlub.1 (Set.mem_image_of_mem _ hμ0)
  have hle : ρ * optCost cost ≤ ρ' * optCost cost := le_trans h1 h2
  exact le_of_mul_le_mul_right hle hopt

end Measures

/-! ### Smoothness bounds -/

/-- **Smoothness bounds pure Nash equilibria** (Roughgarden 2015, inequalities (3)–(5)): in a
`(λ, μ)`-smooth game every pure Nash equilibrium `s` satisfies `(1 - μ) C(s) ≤ λ C(t)` for
every profile `t`. -/
theorem _root_.MathlibExt.GameTheory.NoRegretDynamics.IsSmooth.socialCost_le_of_isPureNash
    [DecidableEq ι] {cost : ι → (∀ i, S i) → ℝ} {lam mu : ℝ} (hsm : IsSmooth cost lam mu)
    {s : ∀ i, S i} (hs : IsPureNash cost s) (t : ∀ i, S i) :
    (1 - mu) * socialCost cost s ≤ lam * socialCost cost t := by
  have h1 : socialCost cost s ≤ ∑ i, cost i (Function.update s i (t i)) := by
    unfold socialCost
    exact Finset.sum_le_sum fun i _ => hs i (t i)
  have h2 := hsm s t
  linarith

/-- **Smoothness bounds the price of anarchy** (Roughgarden 2015, Theorem 3.2): in a
`(λ, μ)`-smooth game with `μ < 1`, a class of coarse correlated equilibria has price of anarchy
at most `λ / (1 - μ)`. -/
theorem _root_.MathlibExt.GameTheory.NoRegretDynamics.IsSmooth.isPriceOfAnarchy_le
    [DecidableEq ι] [∀ i, Fintype (S i)] {cost : ι → (∀ i, S i) → ℝ} {lam mu ρ : ℝ}
    {E : Set ((∀ i, S i) → ℝ)}
    (hsm : IsSmooth cost lam mu) (hmu : mu < 1) (hE : E ⊆ coarseCorrelatedEquilibria cost)
    (h : IsPriceOfAnarchy cost E ρ) : ρ ≤ lam / (1 - mu) := by
  have hopt : 0 < optCost cost := h.2.1
  have h1mu : 0 < 1 - mu := sub_pos.mpr hmu
  rw [IsPriceOfAnarchy.le_iff h]
  obtain ⟨μ0, hμ0E⟩ := IsPriceOfAnarchy.nonempty h
  have hμ0CCE : μ0 ∈ coarseCorrelatedEquilibria cost := hE hμ0E
  have hdist0 : IsDistribution μ0 := isDistribution_of_mem_coarseCorrelatedEquilibria hμ0CCE
  have hne_prof : Nonempty (∀ i, S i) := by
    rw [← Finset.univ_nonempty_iff]
    by_contra hemp
    have hempty : (Finset.univ : Finset (∀ i, S i)) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hemp
    have hsum0 : ∑ s : ∀ i, S i, μ0 s = 0 := by simp [hempty]
    rw [hdist0.2] at hsum0
    exact one_ne_zero hsum0
  obtain ⟨t0, ht0⟩ := @Finite.exists_min (∀ i, S i) ℝ _ hne_prof _ (socialCost cost)
  have hopt_eq : optCost cost = socialCost cost t0 :=
    le_antisymm (optCost_le_socialCost cost t0) (@le_ciInf ℝ (∀ i, S i) _ hne_prof _ _ ht0)
  intro μ hμE
  have hCCE : IsCoarseCorrelatedEq cost μ 0 := hE hμE
  have hbound := hsm.expected_socialCost_le hCCE t0
  rw [← hopt_eq, mul_zero, add_zero] at hbound
  have hgoal : ∑ s, μ s * socialCost cost s ≤ lam * optCost cost / (1 - mu) := by
    rw [le_div_iff₀ h1mu]
    rw [mul_comm]
    exact hbound
  rwa [← div_mul_eq_mul_div] at hgoal

/-! ### Equilibrium classes order the prices of anarchy -/

/-- **Equilibrium classes order the prices of anarchy, with a pure Nash equilibrium**
(Roughgarden 2015, §1): if `OPT > 0` and the game has a pure Nash equilibrium, then the pure,
mixed, correlated and coarse correlated equilibria all have prices of anarchy
`ρ_pure ≤ ρ_mixed ≤ ρ_CE ≤ ρ_CCE`, and `1 ≤ ρ_pure`. -/
theorem exists_isPriceOfAnarchy_chain [DecidableEq ι] [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] {cost : ι → (∀ i, S i) → ℝ} (hopt : 0 < optCost cost)
    (hpure : ∃ s, IsPureNash cost s) :
    ∃ ρp ρm ρc ρcc : ℝ, IsPriceOfAnarchy cost (pureNashEquilibria cost) ρp ∧
      IsPriceOfAnarchy cost (mixedNashEquilibria cost) ρm ∧
      IsPriceOfAnarchy cost (correlatedEquilibria cost) ρc ∧
      IsPriceOfAnarchy cost (coarseCorrelatedEquilibria cost) ρcc ∧
      1 ≤ ρp ∧ ρp ≤ ρm ∧ ρm ≤ ρc ∧ ρc ≤ ρcc := by
  have hpm := pureNashEquilibria_subset_mixedNashEquilibria cost
  have hmc := mixedNashEquilibria_subset_correlatedEquilibria cost
  have hcc := correlatedEquilibria_subset_coarseCorrelatedEquilibria cost
  have hmc_coarse : mixedNashEquilibria cost ⊆ coarseCorrelatedEquilibria cost :=
    hmc.trans hcc
  have hpm_coarse : pureNashEquilibria cost ⊆ coarseCorrelatedEquilibria cost :=
    hpm.trans hmc_coarse
  have hne_pure : (pureNashEquilibria cost).Nonempty :=
    (pureNashEquilibria_nonempty_iff cost).mpr hpure
  have hne_mixed : (mixedNashEquilibria cost).Nonempty := by
    obtain ⟨μ, hμ⟩ := hne_pure
    exact ⟨μ, hpm hμ⟩
  have hne_corr : (correlatedEquilibria cost).Nonempty := by
    obtain ⟨μ, hμ⟩ := hne_mixed
    exact ⟨μ, hmc hμ⟩
  have hne_coarse : (coarseCorrelatedEquilibria cost).Nonempty := by
    obtain ⟨μ, hμ⟩ := hne_corr
    exact ⟨μ, hcc hμ⟩
  have hdist_coarse : ∀ μ ∈ coarseCorrelatedEquilibria cost, IsDistribution μ :=
    fun μ hμ => isDistribution_of_mem_coarseCorrelatedEquilibria hμ
  have hdist_pure : ∀ μ ∈ pureNashEquilibria cost, IsDistribution μ :=
    fun μ hμ => hdist_coarse μ (hpm_coarse hμ)
  have hdist_mixed : ∀ μ ∈ mixedNashEquilibria cost, IsDistribution μ :=
    fun μ hμ => hdist_coarse μ (hmc_coarse hμ)
  have hdist_corr : ∀ μ ∈ correlatedEquilibria cost, IsDistribution μ :=
    fun μ hμ => hdist_coarse μ (hcc hμ)
  obtain ⟨ρp, hρp⟩ := exists_isPriceOfAnarchy hopt hne_pure hdist_pure
  obtain ⟨ρm, hρm⟩ := exists_isPriceOfAnarchy hopt hne_mixed hdist_mixed
  obtain ⟨ρc, hρc⟩ := exists_isPriceOfAnarchy hopt hne_corr hdist_corr
  obtain ⟨ρcc, hρcc⟩ := exists_isPriceOfAnarchy hopt hne_coarse hdist_coarse
  have h1 : 1 ≤ ρp := IsPriceOfAnarchy.one_le hρp
  have hpm_le : ρp ≤ ρm := IsPriceOfAnarchy.mono hρp hρm hpm
  have hmc_le : ρm ≤ ρc := IsPriceOfAnarchy.mono hρm hρc hmc
  have hcc_le : ρc ≤ ρcc := IsPriceOfAnarchy.mono hρc hρcc hcc
  exact ⟨ρp, ρm, ρc, ρcc, hρp, hρm, hρc, hρcc, h1, hpm_le, hmc_le, hcc_le⟩

/-- **Equilibrium classes order the prices of anarchy** (Roughgarden 2015, §1 and Theorem 3.2).
If every strategy set is nonempty and `OPT > 0`, the mixed Nash, correlated and coarse correlated
equilibria have prices of anarchy `1 ≤ ρ_mixed ≤ ρ_CE ≤ ρ_CCE`; the mixed class is nonempty by
Nash's theorem. If the game has a pure Nash equilibrium, the pure class has a price of anarchy
`ρ_pure ≤ ρ_mixed`. If the game is `(λ, μ)`-smooth with `μ < 1`, then `ρ_CCE ≤ λ / (1 - μ)`, so
each of these prices of anarchy is at most `λ / (1 - μ)`. -/
theorem exists_isPriceOfAnarchy_mixed_chain [DecidableEq ι] [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)] {cost : ι → (∀ i, S i) → ℝ}
    (hopt : 0 < optCost cost) :
    ∃ ρm ρc ρcc : ℝ, IsPriceOfAnarchy cost (mixedNashEquilibria cost) ρm ∧
      IsPriceOfAnarchy cost (correlatedEquilibria cost) ρc ∧
      IsPriceOfAnarchy cost (coarseCorrelatedEquilibria cost) ρcc ∧
      1 ≤ ρm ∧ ρm ≤ ρc ∧ ρc ≤ ρcc ∧
      ((∃ s, IsPureNash cost s) →
        ∃ ρp, IsPriceOfAnarchy cost (pureNashEquilibria cost) ρp ∧ ρp ≤ ρm) ∧
      ∀ lam mu : ℝ, IsSmooth cost lam mu → mu < 1 → ρcc ≤ lam / (1 - mu) := by
  have hmc := mixedNashEquilibria_subset_correlatedEquilibria cost
  have hcc := correlatedEquilibria_subset_coarseCorrelatedEquilibria cost
  have hmc_coarse : mixedNashEquilibria cost ⊆ coarseCorrelatedEquilibria cost :=
    hmc.trans hcc
  have hne_mixed : (mixedNashEquilibria cost).Nonempty := mixedNashEquilibria_nonempty cost
  have hne_corr : (correlatedEquilibria cost).Nonempty := by
    obtain ⟨μ, hμ⟩ := hne_mixed
    exact ⟨μ, hmc hμ⟩
  have hne_coarse : (coarseCorrelatedEquilibria cost).Nonempty := by
    obtain ⟨μ, hμ⟩ := hne_corr
    exact ⟨μ, hcc hμ⟩
  have hdist_coarse : ∀ μ ∈ coarseCorrelatedEquilibria cost, IsDistribution μ :=
    fun μ hμ => isDistribution_of_mem_coarseCorrelatedEquilibria hμ
  have hdist_mixed : ∀ μ ∈ mixedNashEquilibria cost, IsDistribution μ :=
    fun μ hμ => hdist_coarse μ (hmc_coarse hμ)
  have hdist_corr : ∀ μ ∈ correlatedEquilibria cost, IsDistribution μ :=
    fun μ hμ => hdist_coarse μ (hcc hμ)
  obtain ⟨ρm, hρm⟩ := exists_isPriceOfAnarchy hopt hne_mixed hdist_mixed
  obtain ⟨ρc, hρc⟩ := exists_isPriceOfAnarchy hopt hne_corr hdist_corr
  obtain ⟨ρcc, hρcc⟩ := exists_isPriceOfAnarchy hopt hne_coarse hdist_coarse
  have h1 : 1 ≤ ρm := IsPriceOfAnarchy.one_le hρm
  have hmc_le : ρm ≤ ρc := IsPriceOfAnarchy.mono hρm hρc hmc
  have hcc_le : ρc ≤ ρcc := IsPriceOfAnarchy.mono hρc hρcc hcc
  refine ⟨ρm, ρc, ρcc, hρm, hρc, hρcc, h1, hmc_le, hcc_le, ?_, ?_⟩
  · intro hpure
    have hpm := pureNashEquilibria_subset_mixedNashEquilibria cost
    have hne_pure : (pureNashEquilibria cost).Nonempty :=
      (pureNashEquilibria_nonempty_iff cost).mpr hpure
    have hdist_pure : ∀ μ ∈ pureNashEquilibria cost, IsDistribution μ :=
      fun μ hμ => hdist_coarse μ ((hpm.trans hmc_coarse) hμ)
    obtain ⟨ρp, hρp⟩ := exists_isPriceOfAnarchy hopt hne_pure hdist_pure
    exact ⟨ρp, hρp, IsPriceOfAnarchy.mono hρp hρm hpm⟩
  · intro lam mu hsm hmu
    exact hsm.isPriceOfAnarchy_le hmu Set.Subset.rfl hρcc

/-- **Robust price of anarchy along the equilibrium chain** (Roughgarden 2015, §1 and
Theorem 3.2): in a `(λ, μ)`-smooth game with `μ < 1`, `OPT > 0` and a pure Nash equilibrium,
`1 ≤ ρ_pure ≤ ρ_mixed ≤ ρ_CE ≤ ρ_CCE ≤ λ / (1 - μ)`. -/
theorem _root_.MathlibExt.GameTheory.NoRegretDynamics.IsSmooth.exists_isPriceOfAnarchy_chain_le
    [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {cost : ι → (∀ i, S i) → ℝ}
    {lam mu : ℝ} (hsm : IsSmooth cost lam mu) (hmu : mu < 1)
    (hopt : 0 < optCost cost) (hpure : ∃ s, IsPureNash cost s) :
    ∃ ρp ρm ρc ρcc : ℝ, IsPriceOfAnarchy cost (pureNashEquilibria cost) ρp ∧
      IsPriceOfAnarchy cost (mixedNashEquilibria cost) ρm ∧
      IsPriceOfAnarchy cost (correlatedEquilibria cost) ρc ∧
      IsPriceOfAnarchy cost (coarseCorrelatedEquilibria cost) ρcc ∧
      1 ≤ ρp ∧ ρp ≤ ρm ∧ ρm ≤ ρc ∧ ρc ≤ ρcc ∧ ρcc ≤ lam / (1 - mu) := by
  obtain ⟨ρp, ρm, ρc, ρcc, hρp, hρm, hρc, hρcc, h1, hpm, hmc, hcc⟩ :=
    exists_isPriceOfAnarchy_chain hopt hpure
  have hle : ρcc ≤ lam / (1 - mu) := hsm.isPriceOfAnarchy_le hmu Set.Subset.rfl hρcc
  exact ⟨ρp, ρm, ρc, ρcc, hρp, hρm, hρc, hρcc, h1, hpm, hmc, hcc, hle⟩

end MathlibExt.GameTheory.PriceOfAnarchy
