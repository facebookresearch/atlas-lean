/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Cadlag
public import MathlibExt.Probability.KolmogorovCycleNecessity
public import MathlibExt.Probability.MarkovChainConstruction
public import MathlibExt.Probability.Process.PoissonPointProcess

/-!
# Large-sample limit of coalescent cost functionals

The finite chain is Kingman's event chain conditioned on the observed type counts. For the
ordered sampling law `q`, the conditional sampling probability of type `j` given counts `z` is
`q (z + eⱼ) / q z`. Substituting this in Favero–Koskela's Eq. (2.2) gives `eventMass`.
Mutation labels are kept even when they leave the counts unchanged: the displacement `0` alone
cannot distinguish the different diagonal marks in Definition 2.5. Costs still depend on the
displacement, not on the mark.

The limit is a joint càdlàg path with a deterministic frequency ray and a finite marked
Poisson point process. The same Skorokhod time change acts on costs, counts, and all marks.

## Reference

M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under the
coalescent*, Stochastic Processes and their Applications 195 (2026), 104894,
doi:10.1016/j.spa.2026.104894. See Theorem 3.3 of arXiv:2412.06004v2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace WantedExt.Biology.PopulationGenetics.Coalescent.CostFunctionalLimit

variable {d : ℕ}

/-- There are `d + 1` possible types, including types absent from the current sample. -/
abbrev Allele (d : ℕ) := Fin (d + 1)

/-- The counts of ancestral lineages of each type. -/
abbrev Counts (d : ℕ) := Allele d → ℕ

/-- Coalescence at type `j` is `Sum.inl j`; `Sum.inr (i, j)` is a mutation from type `i`
to type `j` in forward time (so backwards it removes a `j` and adds an `i`). -/
abbrev Event (d : ℕ) := Allele d ⊕ (Allele d × Allele d)

/-- Add one lineage of type `i` when added to a count or displacement vector. -/
def typeUnit {R : Type*} [Zero R] [One R] (i : Allele d) : Allele d → R :=
  fun j ↦ if j = i then 1 else 0

/-- The counts before the event minus the counts afterwards, as a signed vector. -/
def Event.displacement : Event d → Allele d → ℤ
  | .inl j => typeUnit j
  | .inr (i, j) => typeUnit j - typeUnit i

/-- The predecessor counts of an event with positive probability. Subtraction in the
impossible case of a missing lineage is truncated. -/
def predecessor (x : Counts d) : Event d → Counts d
  | .inl j => x - typeUnit j
  | .inr (i, j) => (x - typeUnit j) + typeUnit i

/-- The total number of lineages. -/
def size (x : Counts d) : ℕ := ∑ j, x j

/-- Unnormalized mass of a backward event from `x` under the ordered sampling law `q`.
Common factors of `1/2` in the Kingman and mutation clocks cancel. -/
def eventWeight (θ : ℝ) (P : StochasticMatrix d) (q : Counts d → ℝ) (x : Counts d) :
    Event d → ℝ
  | .inl j => (x j : ℝ) * (x j - 1 : ℕ) * q (predecessor x (.inl j))
  | .inr (i, j) => θ * x j * P.prob i j * q (predecessor x (.inr (i, j)))

/-- The ordered sampling probabilities for the stationary finite-alleles Kingman model.
For a singleton the probability is the stationary mass of its type. At larger sizes the
sampling recursion is the sum over all coalescence and mutation events (including the diagonal),
with denominator `m (m - 1 + θ)` for a configuration of size `m`. The value at the empty
configuration is `1`. -/
structure IsOrderedSamplingLaw (θ : ℝ) (P : StochasticMatrix d) (q : Counts d → ℝ) : Prop where
  stationary : ∃ π : StochasticMatrix.Distribution d, P.IsStationary π ∧
    ∀ i, q (typeUnit i) = π.val i
  empty : q 0 = 1
  positive : ∀ x, 0 < q x
  bounded : ∀ x, q x ≤ 1
  recursion : ∀ x, 2 ≤ size x →
    (∑ e, eventWeight θ P q x e) = (size x : ℝ) * ((size x : ℝ) - 1 + θ) * q x

/-- Counts paired with the most recent event; a separate summand records no event. -/
abbrev MarkedState (d : ℕ) := Counts d × (Unit ⊕ Event d)

-- The sum of discrete measurable spaces is discrete. Install this only on the state space.
instance (d : ℕ) : MeasurableSingletonClass (MarkedState d) where
  measurableSet_singleton z := by
    have hs : MeasurableSet ({z.2} : Set (Unit ⊕ Event d)) := by
      rcases z.2 with _ | (j | ij)
      · simp [measurableSet_sum_iff, Set.preimage]
      · simp [measurableSet_sum_iff, Set.preimage]
      · simp [measurableSet_sum_iff, Set.preimage]
    rw [← Set.singleton_prod_singleton]
    exact (measurableSet_singleton z.1).prod hs

/-- Backward probability per event at a configuration with at least two lineages. -/
def eventMass (θ : ℝ) (P : StochasticMatrix d) (q : Counts d → ℝ) (x : Counts d)
    (e : Event d) : ℝ :=
  eventWeight θ P q x e / ((size x : ℝ) * ((size x : ℝ) - 1 + θ) * q x)

private lemma eventWeight_nonneg {θ : ℝ} (hθ : 0 < θ) {P : StochasticMatrix d}
    {q : Counts d → ℝ} (hq : IsOrderedSamplingLaw θ P q) (x : Counts d) (e : Event d) :
    0 ≤ eventWeight θ P q x e := by
  rcases e with j | ⟨i, j⟩
  · exact mul_nonneg (by positivity) (hq.positive _).le
  · exact mul_nonneg (mul_nonneg (by positivity) (P.nonneg i j)) (hq.positive _).le

private lemma eventDenom_pos {θ : ℝ} (hθ : 0 < θ) {P : StochasticMatrix d}
    {q : Counts d → ℝ} (hq : IsOrderedSamplingLaw θ P q) {x : Counts d} (hx : 2 ≤ size x) :
    0 < (size x : ℝ) * ((size x : ℝ) - 1 + θ) * q x := by
  have hm : (2 : ℝ) ≤ size x := by exact_mod_cast hx
  exact mul_pos (mul_pos (by linarith) (by linarith)) (hq.positive x)

/-- The one-step kernel of the marked event chain (holding without a mark at the root). -/
def eventKernel (θ : ℝ) (P : StochasticMatrix d) (q : Counts d → ℝ) :
    Kernel (MarkedState d) (MarkedState d) :=
  Kernel.ofFunOfCountable fun z ↦
    if 2 ≤ size z.1 then
      ∑ e, ENNReal.ofReal (eventMass θ P q z.1 e) • Measure.dirac (predecessor z.1 e, .inr e)
    else Measure.dirac (z.1, .inl ())

lemma isMarkovKernel_eventKernel {θ : ℝ} (hθ : 0 < θ) {P : StochasticMatrix d}
    {q : Counts d → ℝ} (hq : IsOrderedSamplingLaw θ P q) :
    IsMarkovKernel (eventKernel θ P q) where
  isProbabilityMeasure z := by
    constructor
    unfold eventKernel
    change (if 2 ≤ size z.1 then
      ∑ e, ENNReal.ofReal (eventMass θ P q z.1 e) •
        Measure.dirac ((predecessor z.1 e, .inr e) : MarkedState d)
      else Measure.dirac ((z.1, .inl ()) : MarkedState d)) univ = 1
    split_ifs with hz
    · simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      unfold eventMass
      rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ div_nonneg
        (eventWeight_nonneg hθ hq z.1 e) (eventDenom_pos hθ hq hz).le)]
      simp only [← Finset.sum_div, hq.recursion _ hz,
        div_self (eventDenom_pos hθ hq hz).ne', ENNReal.ofReal_one]
    · simp

/-- Law of the backward event chain started at `x`. Each nonterminal step draws a marked
predecessor with probability given by the sampling recursion divided by its left-hand side.
The initial state has no mark. At one lineage (or at the empty configuration) the chain is
extended by holding the counts and recording no further marks. -/
def markedChainLaw {θ : ℝ} (hθ : 0 < θ) {P : StochasticMatrix d} {q : Counts d → ℝ}
    (hq : IsOrderedSamplingLaw θ P q) (x : Counts d) : Measure (ℕ → MarkedState d) :=
  letI := isMarkovKernel_eventKernel hθ hq
  MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure (eventKernel θ P q)
    (Measure.dirac (x, .inl ()))

instance {θ : ℝ} (hθ : 0 < θ) {P : StochasticMatrix d} {q : Counts d → ℝ}
    (hq : IsOrderedSamplingLaw θ P q) (x : Counts d) :
    IsProbabilityMeasure (markedChainLaw hθ hq x) := by
  have := isMarkovKernel_eventKernel hθ hq
  unfold markedChainLaw
  infer_instance

/-- The count vector in units of the asymptotic scale `n`. -/
def scaled (n : ℕ) (x : Counts d) : Allele d → ℝ := fun i ↦ (x i : ℝ) / n

/-- A one-step cost as a function of the scale, displacement, and pre-event state. -/
abbrev OneStepCost (d : ℕ) := ℕ → (Allele d → ℤ) → (Allele d → ℝ) → ℝ

/-- The strictly positive orthant in the space of type frequencies. -/
def positiveOrthant (d : ℕ) : Set (Allele d → ℝ) := {y | ∀ i, 0 < y i}

/-- The one-step costs are positive. For each `δ > 0`, uniformly over the scaled count
lattice with all coordinates at least `δ`, `n (c⁽ⁿ⁾ - 1)` for a coalescence tends to `a`,
and `c⁽ⁿ⁾` for each mutation tends to `b`. The limits are continuous in the positive orthant,
and the mutation limits there are at least one. -/
structure HasCostAsymptotics (c : OneStepCost d) (a : Allele d → (Allele d → ℝ) → ℝ)
    (b : Allele d × Allele d → (Allele d → ℝ) → ℝ) : Prop where
  positive : ∀ n, 0 < n → ∀ x, 0 < size x → ∀ e : Event d,
    0 < c n e.displacement (scaled n x)
  continuous_coalescence : ∀ j, ContinuousOn (a j) (positiveOrthant d)
  continuous_mutation : ∀ ij, ContinuousOn (b ij) (positiveOrthant d)
  mutation_ge_one : ∀ ij y, y ∈ positiveOrthant d → 1 ≤ b ij y
  uniform_coalescence : ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ x, (∀ i, δ ≤ scaled n x i) → ∀ j,
      |(n : ℝ) * (c n (Event.displacement (.inl j)) (scaled n x) - 1) - a j (scaled n x)| < ε
  uniform_mutation : ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ x, (∀ i, δ ≤ scaled n x i) → ∀ ij,
      |c n (Event.displacement (.inr ij)) (scaled n x) - b ij (scaled n x)| < ε

/-- The closed time interval on which paths are compared. -/
abbrev ClosedTime (T : ℝ) := Set.Icc (0 : ℝ) T

/-- The joint J1 extended distance, generalizing the real-path distance in
`MathlibExt.Probability.Martingale.skorokhodEDist`. -/
def j1EDist {T : ℝ} {E : Type*} [PseudoEMetricSpace E]
    (f g : ClosedTime T → E) : ℝ≥0∞ :=
  ⨅ φ : ClosedTime T ≃o ClosedTime T,
    max (⨆ s, edist (φ s) s) (⨆ s, edist (f s) (g (φ s)))

theorem j1EDist_self {T : ℝ} {E : Type*} [PseudoEMetricSpace E] (f : ClosedTime T → E) :
    j1EDist f f = 0 := by
  refine le_antisymm (iInf_le_of_le (OrderIso.refl _) ?_) bot_le
  simp

theorem j1EDist_comm_le {T : ℝ} {E : Type*} [PseudoEMetricSpace E]
    (f g : ClosedTime T → E) : j1EDist f g ≤ j1EDist g f := by
  refine le_iInf fun φ ↦ iInf_le_of_le φ.symm (max_le_max (iSup_le fun s ↦ ?_) (iSup_le fun s ↦ ?_))
  · exact le_iSup_of_le (φ.symm s) (by rw [φ.apply_symm_apply, edist_comm])
  · exact le_iSup_of_le (φ.symm s) (by rw [φ.apply_symm_apply, edist_comm])

theorem j1EDist_triangle {T : ℝ} {E : Type*} [PseudoEMetricSpace E]
    (f g h : ClosedTime T → E) : j1EDist f h ≤ j1EDist f g + j1EDist g h := by
  refine ENNReal.le_iInf_add_iInf fun φ ψ ↦ iInf_le_of_le (φ.trans ψ) ?_
  refine max_le (iSup_le fun s ↦ ?_) (iSup_le fun s ↦ ?_)
  · calc
      edist ((φ.trans ψ) s) s ≤ edist (ψ (φ s)) (φ s) + edist (φ s) s :=
        edist_triangle _ _ _
      _ ≤ (⨆ t, edist (φ t) t) + ⨆ t, edist (ψ t) t := by
        rw [add_comm (edist (ψ (φ s)) (φ s))]
        exact add_le_add (le_iSup (fun t ↦ edist (φ t) t) s)
          (le_iSup (fun t ↦ edist (ψ t) t) (φ s))
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
  · exact (edist_triangle _ (g (φ s)) _).trans (add_le_add
      ((le_iSup (fun t ↦ edist (f t) (g (φ t))) s).trans (le_max_right _ _))
      ((le_iSup (fun t ↦ edist (g t) (h (ψ t))) (φ s)).trans (le_max_right _ _)))

/-- Càdlàg paths on `[0,T]` with the joint Skorokhod J1 topology. One common time change
acts on the entire value in `E`, rather than separately on its coordinates. -/
def JointPath (T : ℝ) (E : Type*) [TopologicalSpace E] :=
  {f : ClosedTime T → E // IsCadlag f}

instance {T : ℝ} {E : Type*} [PseudoEMetricSpace E] :
    PseudoEMetricSpace (JointPath T E) where
  edist f g := j1EDist f.1 g.1
  edist_self f := j1EDist_self f.1
  edist_comm f g := le_antisymm (j1EDist_comm_le f.1 g.1) (j1EDist_comm_le g.1 f.1)
  edist_triangle f g h := j1EDist_triangle f.1 g.1 h.1

instance {T : ℝ} {E : Type*} [PseudoEMetricSpace E] : MeasurableSpace (JointPath T E) :=
  borel _

instance {T : ℝ} {E : Type*} [PseudoEMetricSpace E] : BorelSpace (JointPath T E) := ⟨rfl⟩

/-- The cost, scaled type counts, and integer-valued cumulative mutation counts. The cost
and scaled type counts are viewed in an ambient real product with its usual topology. -/
abbrev Value (d : ℕ) := ℝ × (Allele d → ℝ) × (Allele d × Allele d → ℕ)

/-- Read out cost, scaled types, and cumulative mutation marks after `k` events. -/
def finiteValue (c : OneStepCost d) (n : ℕ) (w : ℕ → MarkedState d) (k : ℕ) : Value d :=
  (∏ l ∈ Finset.range k, (w (l + 1)).2.elim (fun _ ↦ 1) (fun e ↦
    c n e.displacement (scaled n (w l).1)),
    scaled n (w k).1,
    fun ij ↦ ∑ l ∈ Finset.range k, if (w (l + 1)).2 = .inr (.inr ij) then 1 else 0)

/-- The deterministic trajectory of the limiting scaled counts. -/
def ray (y₀ : Allele d → ℝ) (s : ℝ) : Allele d → ℝ := fun i ↦ y₀ i * (1 - s)

/-- A time and the forward type pair of a mutation event. -/
abbrev Point (d : ℕ) := ℝ × (Allele d × Allele d)

/-- The finite marked intensity on `(0,T]`. Pushing the clock interval
`(0,-log(1-T)]` forward by `u ↦ 1-exp(-u)` gives the time density `1/(1-s)`.
The weight of mark `(i,j)` is `θ * Pᵢⱼ * y₀ᵢ`. -/
def mutationIntensity (θ : ℝ) (P : StochasticMatrix d) (y₀ : Allele d → ℝ) (T : ℝ) :
    Measure (Point d) :=
  ∑ ij : Allele d × Allele d, ENNReal.ofReal (θ * P.prob ij.1 ij.2 * y₀ ij.1) •
    (volume.restrict (Ioc 0 (-Real.log (1 - T)))).map (fun u ↦ (1 - Real.exp (-u), ij))

instance (θ : ℝ) (P : StochasticMatrix d) (y₀ : Allele d → ℝ) (T : ℝ) :
    IsFiniteMeasure (mutationIntensity θ P y₀ T) := by
  constructor
  rw [mutationIntensity, FunLike.coe_sum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.2 fun ij _ ↦ ?_
  have := Measure.isFiniteMeasure_map (volume.restrict (Ioc 0 (-Real.log (1 - T))))
    (fun u : ℝ ↦ (1 - Real.exp (-u), ij))
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The limiting value at `s`: deterministic state, cumulative marks and accumulated cost
obtained by adding the drift and the sum of log-costs of mutations in `(0,s]`. -/
def limitingValue (a : Allele d → (Allele d → ℝ) → ℝ)
    (b : Allele d × Allele d → (Allele d → ℝ) → ℝ) (y₀ : Allele d → ℝ)
    (η : Measure (Point d)) (s : ℝ) : Value d :=
  let drift := ∑ i, y₀ i * (∫ u in 0..s, a i (ray y₀ u))
  let jumpCost := ∫ p in {p : Point d | p.1 ∈ Ioc 0 s}, Real.log (b p.2 (ray y₀ p.1)) ∂η
  (Real.exp (drift + jumpCost), ray y₀ s, fun ij ↦ ⌊η.real (Ioc 0 s ×ˢ {ij})⌋₊)

open MathlibExt.Probability.PoissonPointProcess in
/-- **Large-sample limit of coalescent cost functionals** (Favero–Koskela, Theorem 3.3).
Let `θ > 0` and let `P` be irreducible. The true backward event law `markedChainLaw` uses
`q`, the stationary ordered sampling probabilities specified by `IsOrderedSamplingLaw`.
This is a finite-sample condition, independent of the costs and the limit. For example, with
one type, `P₀₀ = 1` and `q x = 1`: at size `m ≥ 2` the recursion is
`m (m - 1) + θ m = m (m - 1 + θ)`.

Let the initial count vector divided by `n` tend to `y₀`, with positive entries summing to
one. Under `HasCostAsymptotics`, the joint step process at event index `⌊ns⌋` converges weakly
on `D([0,T])` with the joint J1 topology, for `0 ≤ T < 1`. Since the initial total divided by
`n` tends to one and each event removes at most one lineage, for all sufficiently large `n`
the observation window ends before one lineage remains. The absorbing extension does not
enter the limit.

The limit has deterministic state `y₀ (1-s)`. The mutation counts count points of independent
inhomogeneous Poisson processes, one for each mark `(i,j)`, with intensity
`θ Pᵢⱼ y₀ᵢ / (1-s)` (including `i = j`). The cost is the exponential of the integrated
coalescence drift `∑ i, y₀ i * ∫₀ˢ a i (y₀ (1-u)) du`, multiplied by `b (i,j) (y₀ (1-u))`
for each point `(u,(i,j))` by time `s`. In `limitingValue` this product is expressed as the
exponential of the integral of `log b` against the finite counting measure. -/
theorem_wanted tendstoInDistribution_cost_state_mutations
    (θ : ℝ) (hθ : 0 < θ) (P : StochasticMatrix d) (hP : P.IsIrreducible)
    (q : Counts d → ℝ) (hq : IsOrderedSamplingLaw θ P q)
    (initial : ℕ → Counts d) (y₀ : Allele d → ℝ) (hy₀ : ∀ i, 0 < y₀ i)
    (hsum : ∑ i, y₀ i = 1) (hinitial : Tendsto (fun n ↦ scaled n (initial n)) atTop (𝓝 y₀))
    (c : OneStepCost d) (a : Allele d → (Allele d → ℝ) → ℝ)
    (b : Allele d × Allele d → (Allele d → ℝ) → ℝ) (hcost : HasCostAsymptotics c a b)
    (T : ℝ) (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    ∃ (X : ℕ → (ℕ → MarkedState d) → JointPath T (Value d))
      (Z : Measure (Point d) → JointPath T (Value d)),
      (∀ n w s, (X n w).1 s = finiteValue c n w (Nat.floor ((n : ℝ) * s.1))) ∧
      (∀ᵐ η ∂poissonPointProcess (mutationIntensity θ P y₀ T),
        ∀ s, (Z η).1 s = limitingValue a b y₀ η s.1) ∧
      TendstoInDistribution X atTop Z (fun n ↦ markedChainLaw hθ hq (initial n))
        (poissonPointProcess (mutationIntensity θ P y₀ T))

end WantedExt.Biology.PopulationGenetics.Coalescent.CostFunctionalLimit
