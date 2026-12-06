/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.NeuropercolationMeanField
public import MathlibExt.Probability.MarkovChainConstruction
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Interval.Set.ProjIcc

@[expose] public section

namespace WantedExt.Biology.NeuropercolationPhaseTransitionWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology unitInterval

/-- Lattice distance from the origin on the torus with `N²` distinct vertices. -/
def torusDistance (N : ℕ) (v : Fin N × Fin N) : ℕ :=
  min v.1.val (N - v.1.val) + min v.2.val (N - v.2.val)

/-- Long-edge probability at a displacement `v` of the torus: `c / (N d)` clamped to `[0, 1]`
when the torus distance `d` of `v` exceeds `1`, and `0` otherwise. -/
noncomputable def longEdgeProbability (c : ℝ≥0) (N : ℕ) (v : Fin N × Fin N) : I :=
  if 1 < torusDistance N v then
    projIcc 0 1 (by norm_num) ((c : ℝ) / ((N : ℝ) * torusDistance N v))
  else 0

/-- Number of active neighbours in the finite mean-field model: four independent local
activity trials of probability `x`, and independent long-edge activity trials of probability
`p_d x`. The center is excluded here and is conditioned on in `activationProbability`. -/
noncomputable def activeNeighbourLaw (c : ℝ≥0) (N : ℕ) (x : I) : Measure ℕ :=
  (Measure.pi (fun i : Fin 4 ⊕ (Fin N × Fin N) =>
    bernoulliMeasure (1 : ℕ) 0
      (Sum.elim (fun _ => x) (fun v => longEdgeProbability c N v * x) i))).map
    (fun a => ∑ i, a i)

instance activeNeighbourLaw_isProbabilityMeasure (c : ℝ≥0) (N : ℕ) (x : I) :
    IsProbabilityMeasure (activeNeighbourLaw c N x) := by
  unfold activeNeighbourLaw
  infer_instance

/-- Probability that at least `k` vertices of the closed neighbourhood are active when the four
lattice neighbours are independently active with probability `x`, each long-edge neighbour at
displacement `v` is independently present and active with probability `p_v x`, and the center is
active (`f⁺`, equation (5.2) of Janson et al.) or inactive (`f⁻`, equation (5.3)). This is the
mass of `activeNeighbourLaw` on `[k − 1, ∞)` or `[k, ∞)`, with natural subtraction, so threshold
zero gives probability one in both cases. -/
noncomputable def activationProbability (c : ℝ≥0) (N k : ℕ) (active : Bool) (x : I) : I :=
  ⟨(activeNeighbourLaw c N x).real (Ici (k - if active then 1 else 0)),
    measureReal_nonneg, measureReal_le_one⟩

/-- Source equation (5.1): independent binomial updates of the active and inactive centers.
From count `m`, the next count is `Bin(m, f⁺(m/N²)) + Bin(N² − m, f⁻(m/N²))`, taken in
`Fin (N² + 1)` by `Fin.ofNat`. For `N = 0`, density is extended by zero. -/
noncomputable def countTransition (c : ℝ≥0) (N k : ℕ) :
    Kernel (Fin (N ^ 2 + 1)) (Fin (N ^ 2 + 1)) :=
  Kernel.ofFunOfCountable fun m =>
    let x : I := projIcc 0 1 (by norm_num) ((m.val : ℝ) / (N : ℝ) ^ 2)
    ((binomial m.val (activationProbability c N k true x)).prod
      (binomial (N ^ 2 - m.val) (activationProbability c N k false x))).map
      (fun a => Fin.ofNat (N ^ 2 + 1) (a.1 + a.2))

instance countTransition_isMarkovKernel (c : ℝ≥0) (N k : ℕ) :
    IsMarkovKernel (countTransition c N k) := by
  constructor
  intro m
  change IsProbabilityMeasure (Measure.map _ (Measure.prod _ _))
  infer_instance

/-- Canonical count-process path law, with independent Bernoulli initialization of `N²`
vertices at probability `p₀`, hence binomial initial count. -/
noncomputable def meanFieldPathLaw (c : ℝ≥0) (N k : ℕ) (p₀ : I) :
    Measure (ℕ → Fin (N ^ 2 + 1)) :=
  MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure (countTransition c N k)
    ((binomial (N ^ 2) p₀).map (Fin.ofNat (N ^ 2 + 1)))

/-- Count paths equal to `a` from some time on; the time may depend on the sample path and the
population size. -/
def eventuallyAt (N a : ℕ) : Set (ℕ → Fin (N ^ 2 + 1)) :=
  {ω | ∃ t : ℕ, ∀ s : ℕ, t ≤ s → (ω s).val = a}

/-- **Mean-field phase transition for neuropercolation with long-range axons.** Fix the
long-edge constant `c ≥ 0`, intensity `λ = 4 c log 2`, and threshold `k ≤ 5`. For every fixed
initial probability strictly above the critical value, eventual full activation has probability
tending to one as `N → ∞`; strictly below it, eventual complete inactivity does. No conclusion
is asserted at the critical initial probability. The critical value is zero for `k ≤ 1`, the
unique interior fixed point of the existing Poisson mean-field map for `k = 2,3,4` and for
`k = 5` with `λ > log 5`, and one for `k = 5` with `λ ≤ log 5`.

The finite process uses the finite torus long-edge law, not its Poisson approximation.
Clipping the long-edge probabilities affects only finitely many sizes for fixed `c` (no
clipping once `N ≥ c`) and hence no limit. The degenerate case `c = λ = 0` has no long edges.
These conclusions concern the resampled mean-field count process, not the activation process on
a fixed random graph.

Sources: S. Janson, R. Kozma, M. Ruszinkó and Y. Sokolov, "A modified bootstrap percolation on a
random graph coupled with a lattice", Discrete Applied Mathematics 258 (2019), 152–165,
equations (1.2), (5.1)–(5.3), (5.11), Proposition 2 and Theorem 2,
https://arxiv.org/abs/1507.07997; R. Kozma, B. J. Baars and N. Geld, "Evolutionary advantages of
stimulus-driven EEG phase transitions in the upper cortical layers", Frontiers in Systems
Neuroscience 15 (2021), 784404, §3.1, Proposition 6,
https://doi.org/10.3389/fnsys.2021.784404. -/
public theorem_wanted exists_criticalProbability (c r : ℝ≥0) (k : ℕ)
    (hr : (r : ℝ) = 4 * (c : ℝ) * Real.log 2) (hk : k ≤ 5) :
    ∃ pc : I,
      (∀ p₀ : I, (pc : ℝ) < p₀ →
        Tendsto (fun N : ℕ => (meanFieldPathLaw c N k p₀).real (eventuallyAt N (N ^ 2)))
          atTop (𝓝 1)) ∧
      (∀ p₀ : I, (p₀ : ℝ) < pc →
        Tendsto (fun N : ℕ => (meanFieldPathLaw c N k p₀).real (eventuallyAt N 0))
          atTop (𝓝 1)) ∧
      (k ≤ 1 → (pc : ℝ) = 0) ∧
      ((k = 2 ∨ k = 3 ∨ k = 4 ∨ (k = 5 ∧ Real.log 5 < (r : ℝ))) →
        (pc : ℝ) ∈ Ioo 0 1 ∧
        Domains.Biology.Neuroscience.NeuropercolationMeanField.step r k pc = pc ∧
        ∀ x : ℝ, x ∈ Ioo 0 1 →
          Domains.Biology.Neuroscience.NeuropercolationMeanField.step r k x = x → x = pc) ∧
      (k = 5 → (r : ℝ) ≤ Real.log 5 → (pc : ℝ) = 1)

end WantedExt.Biology.NeuropercolationPhaseTransitionWanted
