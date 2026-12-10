/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.CanningsKingman
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import MathlibExt.Probability.Process.IteratedRandomMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Order.Hom.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Cadlag

/-!
# Kingman limit of the neutral serial-transfer Cannings model
-/

@[expose] public section

namespace WantedExt.Biology.SerialTransferKingmanWanted

open Filter Topology
open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.CanningsKingman
open MathlibExt.Biology.PopulationGenetics.Coalescent.Cannings
open scoped ENNReal

/-- The deterministic intraday stopping time `σ = log γ / r`: the time at which a Yule process
with reproduction rate `r`, started from `N` founders, reaches expected size `γ * N`. It does
not depend on `N`. At this time each founder's family size is geometric with parameter
`exp (-r * σ)` (Lemma A.3 of González Casanova, Kurt, Wakolbinger and Yuan 2016, arXiv:1505.01751
numbering), and `exp (-r * σ) = 1 / γ`. -/
noncomputable def serialTransferStop (r γ : ℝ) : ℝ := Real.log γ / r

/-- The one-day family-size mass of a single founder: `p * (1 - p) ^ (k - 1)` for `k ≥ 1`
(and `0` at `0`), where `p = exp (-r * σ)` is the Yule parameter at the stopping time. This is
the geometric law with mean `γ` of Lemma A.3 of González Casanova, Kurt, Wakolbinger and Yuan
2016 (arXiv:1505.01751 numbering) under its stopping rule 2. The
source's end-of-day size is the sum of `N` independent copies, hence negative binomial with
parameters `N` and `1 / γ`. -/
noncomputable def yuleFamilyMass (r γ : ℝ) (k : ℕ) : ℝ :=
  let p := Real.exp (-r * serialTransferStop r γ)
  if k = 0 then 0 else p * (1 - p) ^ (k - 1)

/-- The multivariate-hypergeometric mass of drawing the offspring-count vector `ν` when sampling
`N` founders uniformly without replacement from family sizes `K₀`: the product of the binomial
terms `C(K₀ i, ν i)` over the total `(∑ i, K₀ i).choose N` when `∑ i, ν i = N`, else `0`. Real
division is totalized at `(∑ i, K₀ i).choose N = 0` (in particular when the total is below `N`,
where sampling is impossible); such family sizes carry zero mixture weight since some founder
has size `0`. -/
noncomputable def sampleCountMass {N : ℕ} (K₀ ν : Fin N → ℕ) : ℝ :=
  if ∑ i, ν i = N then (∏ i, ((K₀ i).choose (ν i) : ℝ)) / ((∑ i, K₀ i).choose N : ℝ)
  else 0

/-- The mass of the offspring-count vector `ν` under a Cannings one-day law: the total real mass
of the parent maps `f` whose offspring numbers `(offspring f i)ᵢ` equal `ν`. -/
noncomputable def offspringLawMass {N : ℕ} (M : CanningsModel N) (ν : Fin N → ℕ) : ℝ :=
  ∑ f, (M.law f).toReal * (if (fun i => CanningsModel.offspring f i) = ν then 1 else 0)

/-- The coalescent time-scale constant `2 * (1 - 1 / γ)` of the serial-transfer model: the
denominator of the rescaled observation generations `⌊N * t / (2 * (1 - 1 / γ))⌋`. Positive
for `γ > 1`. In González Casanova, Kurt, Wakolbinger and Yuan 2016 (proof of Theorem 2.5,
arXiv:1505.01751 numbering) `N * c_{γ,N} → 2 * (1 - 1 / γ)`; this is the
third conclusion of `tendsto_serialTransfer_kingman`, not proved here. -/
noncomputable def serialTransferScale (γ : ℝ) : ℝ := 2 * (1 - 1 / γ)

/-- The coalescent effective population size `N_e = 1 / c_N` of a Cannings one-day law, in
generations (days in the serial-transfer model). Real division is totalized at `c_N = 0`. -/
noncomputable def coalEffectiveSize {N : ℕ} (M : CanningsModel N) : ℝ :=
  1 / M.pairCoalescence

/-- Discrete 0-1 extended distance on sample partitions: distinct partitions are at distance
`1`. It induces the discrete topology, matching the discrete σ-algebra on
`SamplePartition n`. -/
noncomputable instance instPseudoEMetricSpaceSamplePartition (n : ℕ) :
    PseudoEMetricSpace (SamplePartition n) where
  edist x y := if x = y then 0 else 1
  edist_self x := by
    show (if x = x then (0 : ℝ≥0∞) else 1) = 0
    exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
  edist_comm x y := by
    by_cases h : x = y
    · subst h
      rfl
    · show (if x = y then (0 : ℝ≥0∞) else 1) = if y = x then 0 else 1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h))]
  edist_triangle x y z := by
    show (if x = z then (0 : ℝ≥0∞) else 1) ≤
      (if x = y then 0 else 1) + (if y = z then 0 else 1)
    by_cases hxz : x = z
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxz)]
      exact zero_le
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxz)]
      by_cases hxy : x = y
      · have hyz : y ≠ z := fun h => hxz (hxy.trans h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hyz)]
        exact le_add_self
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
        exact le_self_add

/-- Skorokhod J1 extended distance between partition-valued paths on `[0, T]`: the infimum
over increasing bijections `φ` of `[0, T]` of
`max (sup_t edist (φ t) t) (sup_t edist (f t) (g (φ t)))`, with the discrete 0-1 distance on
partitions. Same formula as the real J1 distance of
`MathlibExt.Probability.Martingale.FunctionalCLT`, for finite-state paths. -/
noncomputable def skorokhodPartitionEDist {n : ℕ} {T : ℝ}
    (f g : Set.Icc (0 : ℝ) T → SamplePartition n) : ℝ≥0∞ :=
  ⨅ φ : Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T,
    max (⨆ t, edist (φ t) t) (⨆ t, edist (f t) (g (φ t)))

/-- The J1 distance from a partition path to itself is `0`. -/
theorem skorokhodPartitionEDist_self {n : ℕ} {T : ℝ}
    (f : Set.Icc (0 : ℝ) T → SamplePartition n) :
    skorokhodPartitionEDist f f = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le (OrderIso.refl _) ?_
  simp

/-- The J1 distance on partition paths is symmetric. -/
theorem skorokhodPartitionEDist_comm {n : ℕ} {T : ℝ}
    (f g : Set.Icc (0 : ℝ) T → SamplePartition n) :
    skorokhodPartitionEDist f g = skorokhodPartitionEDist g f := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ψ => iInf_le_of_le ψ.symm ?_
    refine max_le_max (iSup_le fun t => ?_) (iSup_le fun t => ?_)
    · refine le_iSup_of_le (ψ.symm t) ?_
      rw [ψ.apply_symm_apply, edist_comm]
    · refine le_iSup_of_le (ψ.symm t) ?_
      rw [ψ.apply_symm_apply, edist_comm]
  · refine le_iInf fun ψ => iInf_le_of_le ψ.symm ?_
    refine max_le_max (iSup_le fun t => ?_) (iSup_le fun t => ?_)
    · refine le_iSup_of_le (ψ.symm t) ?_
      rw [ψ.apply_symm_apply, edist_comm]
    · refine le_iSup_of_le (ψ.symm t) ?_
      rw [ψ.apply_symm_apply, edist_comm]

/-- Triangle inequality for the J1 distance on partition paths. -/
theorem skorokhodPartitionEDist_triangle {n : ℕ} {T : ℝ}
    (f g h : Set.Icc (0 : ℝ) T → SamplePartition n) :
    skorokhodPartitionEDist f h ≤
      skorokhodPartitionEDist f g + skorokhodPartitionEDist g h := by
  refine ENNReal.le_iInf_add_iInf fun φ₁ φ₂ => iInf_le_of_le (φ₁.trans φ₂) ?_
  refine max_le (iSup_le fun t => ?_) (iSup_le fun t => ?_)
  · calc edist ((φ₁.trans φ₂) t) t
        ≤ edist (φ₂ (φ₁ t)) (φ₁ t) + edist (φ₁ t) t := edist_triangle _ _ _
      _ ≤ (⨆ s, edist (φ₁ s) s) + ⨆ s, edist (φ₂ s) s := by
          exact add_le_add (le_iSup (fun s => edist (φ₂ s) s) (φ₁ t))
            (le_iSup (fun s => edist (φ₁ s) s) t) |>.trans_eq (add_comm _ _)
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc edist (f t) (h ((φ₁.trans φ₂) t))
        ≤ edist (f t) (g (φ₁ t)) + edist (g (φ₁ t)) (h (φ₂ (φ₁ t))) :=
          edist_triangle _ _ _
      _ ≤ (⨆ s, edist (f s) (g (φ₁ s))) + ⨆ s, edist (g s) (h (φ₂ s)) :=
          add_le_add (le_iSup (fun s => edist (f s) (g (φ₁ s))) t)
            (le_iSup (fun s => edist (g s) (h (φ₂ s))) (φ₁ t))
      _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Skorokhod space of partition-valued càdlàg paths on `[0, T]`: functions
`Set.Icc 0 T → SamplePartition n` that are right-continuous with left limits
(Mathlib's `IsCadlag`, for the discrete topology on partitions), with the J1 extended
pseudo-metric and its Borel σ-algebra. -/
def SkorokhodPartitionSpace (n : ℕ) (T : ℝ) : Type :=
  {f : Set.Icc (0 : ℝ) T → SamplePartition n // IsCadlag f}

namespace SkorokhodPartitionSpace

instance coeFun {n : ℕ} {T : ℝ} :
    CoeFun (SkorokhodPartitionSpace n T)
      (fun _ => Set.Icc (0 : ℝ) T → SamplePartition n) :=
  ⟨fun f => f.1⟩

noncomputable instance pseudoEMetricSpace {n : ℕ} {T : ℝ} :
    PseudoEMetricSpace (SkorokhodPartitionSpace n T) where
  edist f g := skorokhodPartitionEDist f.1 g.1
  edist_self f := skorokhodPartitionEDist_self f.1
  edist_comm f g := skorokhodPartitionEDist_comm f.1 g.1
  edist_triangle f g h := skorokhodPartitionEDist_triangle f.1 g.1 h.1

noncomputable instance measurableSpace {n : ℕ} {T : ℝ} :
    MeasurableSpace (SkorokhodPartitionSpace n T) :=
  borel _

instance borelSpace {n : ℕ} {T : ℝ} : BorelSpace (SkorokhodPartitionSpace n T) :=
  ⟨rfl⟩

end SkorokhodPartitionSpace

/-- Constant singleton path in Skorokhod space, used as the fallback where a rescaled or
limit path is not càdlàg. -/
noncomputable def constBotPath (n : ℕ) (T : ℝ) : SkorokhodPartitionSpace n T :=
  ⟨fun _ => ⊥, IsCadlag.const⟩

/-- One generation of the ancestral process, totalized at `n > N`: where the partition has
more blocks than the population (so `step` is undefined), it stays put, matching the identity
rows of `ancestralMatrix`. -/
noncomputable def ancestralStep {N n : ℕ} (ξ : SamplePartition n)
    (f : Fin N → Fin N) : SamplePartition n :=
  if h : ξ.parts.card ≤ N then step ξ h f else ξ

/-- Ancestral partition after `g` generations, from singletons, driven by the parent-map
sequence `ω` (one map per generation): iteration of `ancestralStep` via
`IteratedRandomMap.run`. -/
noncomputable def ancestralChain {N n : ℕ} (ω : ℕ → (Fin N → Fin N)) (g : ℕ) :
    SamplePartition n :=
  ProbabilityTheory.IteratedRandomMap.run (fun ξ f => ancestralStep ξ f) ⊥ ω g

/-- Rescaled ancestral path as a plain function on `[0, T]`: at time `t` the ancestral
partition after `⌊N * t / s⌋₊` generations, where `s` is the time-scale constant. -/
noncomputable def rescaledAncestralFun {N n : ℕ} (s : ℝ)
    (ω : ℕ → (Fin N → Fin N)) (T : ℝ) (t : Set.Icc (0 : ℝ) T) :
    SamplePartition n :=
  ancestralChain ω ⌊(N : ℝ) * (t : ℝ) / s⌋₊

open scoped Classical in
/-- Rescaled ancestral process as a Skorokhod-space-valued random variable: the plain
rescaled path wrapped with its càdlàg proof, or the constant singleton path where it is not
càdlàg. For each `N`, `ω` is drawn from the i.i.d. parent-map law
`pathMeasure (W N).law.toMeasure`. -/
noncomputable def rescaledAncestralPath {N n : ℕ} (s : ℝ) (T : ℝ)
    (ω : ℕ → (Fin N → Fin N)) : SkorokhodPartitionSpace n T :=
  if h : IsCadlag (rescaledAncestralFun (N := N) (n := n) s ω T) then ⟨_, h⟩
  else constBotPath n T

/-- Kingman `n`-coalescent path as a plain function on `[0, T]`: the continuous-time Markov
chain with generator `partitionRate n` started from singletons, via the `ctmcPath`
jump-chain construction, evaluated at `t`. -/
noncomputable def kingmanPathFun (n : ℕ) (T : ℝ)
    (ω : ℕ → (SamplePartition n → SamplePartition n) × ℝ)
    (t : Set.Icc (0 : ℝ) T) : SamplePartition n :=
  ctmcPath (partitionRate n) ⊥ ω ⟨(t : ℝ), t.property.1⟩

open scoped Classical in
/-- Kingman `n`-coalescent as a Skorokhod-space-valued random variable: the plain CTMC path
wrapped with its càdlàg proof, or the constant singleton path where it is not càdlàg. `ω` is
drawn from
`ctmcInputMeasure isRateMatrix_partitionRate`. -/
noncomputable def kingmanPath (n : ℕ) (T : ℝ)
    (ω : ℕ → (SamplePartition n → SamplePartition n) × ℝ) :
    SkorokhodPartitionSpace n T :=
  if h : IsCadlag (kingmanPathFun n T ω) then ⟨_, h⟩ else constBotPath n T

/-- **Serial-transfer ancestral partitions converge to Kingman's coalescent** (González Casanova,
Kurt, Wakolbinger and Yuan 2016, Theorem 2.5). Fix `r > 0` and `γ > 1`. Each day starts with `N`
founders whose Yule(`r`) families are stopped at the deterministic time `σ = log γ / r`, and the
next day's `N` founders are a uniform sample of the end-of-day population; the daily
offspring-count vectors are i.i.d. and exchangeable with sum `N`, so days form the Cannings
model `W N`. The mechanism hypothesis states its one-day law: family sizes are i.i.d. with the
Yule mass at `σ` (Lemma A.3; geometric with mean `γ`), and conditional on the sizes the
offspring counts are multivariate hypergeometric (uniform sampling). Then for every sample size
`n` and every `T > 0`, the rescaled ancestral partition process
`t ↦ B^{(N,n)}_{⌊N t / (2(1-1/γ))⌋}` on `[0, T]` converges weakly in the Skorokhod J1 topology
to Kingman's `n`-coalescent started from singletons: convergence in distribution of the
`SkorokhodPartitionSpace`-valued variables `rescaledAncestralPath` to `kingmanPath`, for the
i.i.d. parent-map laws and the CTMC input law. At times `0 ≤ t 0 ≤ … ≤ t k`, the
finite-dimensional distributions converge to `kingmanFDD` (stated as a consequence). Moreover, the pair-coalescence probability per
day satisfies `N * c_{γ,N} → 2 * (1 - 1 / γ)`, and the coalescent effective size satisfies
`N_e * 2 * (1 - 1 / γ) / N → 1`, i.e. `N_e ~ N / (2 * (1 - 1 / γ))` days. The source samples
`n ≤ N` individuals; for fixed `n` this holds eventually, and the ancestral chain uses identity
steps where `n > N`.

Source: A. González Casanova, N. Kurt, A. Wakolbinger and L. Yuan, "An individual-based model
for the Lenski experiment, and the deceleration of the relative fitness", Stochastic Process.
Appl. 126 (2016), 2211–2252, https://doi.org/10.1016/j.spa.2016.01.009. Numbering of the
preprint arXiv:1505.01751: neutral model Definition 2.1, sampling rule Definition 2.3, ancestral
process Definition 2.4, Theorem 2.5, proof in Appendix A. -/
theorem_wanted tendsto_serialTransfer_kingman
    (r γ : ℝ) (hr : 0 < r) (hγ : 1 < γ)
    (W : (N : ℕ) → CanningsModel N)
    (hMech : ∀ (N : ℕ) (ν : Fin N → ℕ), offspringLawMass (W N) ν
      = ∑' K₀ : Fin N → ℕ, (∏ i, yuleFamilyMass r γ (K₀ i)) * sampleCountMass K₀ ν)
    (n : ℕ) (T : ℝ) (hT : 0 < T)
    {k : ℕ} (t : Fin (k + 1) → ℝ) (ht0 : 0 ≤ t 0) (ht : Monotone t)
    (x : Fin (k + 1) → SamplePartition n) :
    TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → (Fin N → Fin N)) =>
        rescaledAncestralPath (N := N) (n := n) (serialTransferScale γ) T ω)
      atTop (kingmanPath n T)
      (fun N => ProbabilityTheory.IteratedRandomMap.pathMeasure (W N).law.toMeasure)
      (ctmcInputMeasure (Q := partitionRate n)
        (isRateMatrix_partitionRate (n := n)))
    ∧ Tendsto (fun N => chainFDD (ancestralMatrix (W N) n) ⊥
        (fun i => ⌊(N : ℝ) * t i / serialTransferScale γ⌋₊) x) atTop
      (𝓝 (kingmanFDD n t x))
    ∧ Tendsto (fun N => (W N).pairCoalescence * (N : ℝ)) atTop
      (𝓝 (serialTransferScale γ))
    ∧ Tendsto (fun N => coalEffectiveSize (W N) * serialTransferScale γ / (N : ℝ)) atTop
      (𝓝 1)

end WantedExt.Biology.SerialTransferKingmanWanted
