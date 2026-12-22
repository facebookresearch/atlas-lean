/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.BernoulliFactoryDuality
public import MathlibExt.Probability.Martingale.FunctionalCLT

/-!
# The Bernoulli factory duality

The page's three statements for the model of
`Domains.Biology.PopulationGenetics.BernoulliFactoryDuality`: the rescaled frequency of the
factory-driven Wright–Fisher model converges in the Skorokhod space to the diffusion
`dY = σ(f(Y) - Y) dt + √(Y(1-Y)) dW`; the limiting ancestral process of a sample is the
branching–coalescing chain with generator `ancestralGenerator`; and the diffusion and the
process of Bernstein coefficient vectors are dual for the Bernstein pairing.

## References

* J. Koskela, K. Łatuszyński and D. Spanò, "Bernoulli factories and duality in
  Wright–Fisher and Allen–Cahn models of population genetics", *Theoretical Population
  Biology* 156 (2024), 40–45, <https://doi.org/10.1016/j.tpb.2024.01.002>; numbering of
  arXiv:2306.03539v3: Theorem 1 with (3), Theorem 2 with (4), Theorem 3 with (7)–(9).
* M. S. Keane and G. L. O'Brien, "A Bernoulli factory", *ACM Transactions on Modeling and
  Computer Simulation* 4 (1994), 213–219, <https://doi.org/10.1145/175007.175019>.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

open Domains.Biology.PopulationGenetics.BernoulliFactoryDuality
open MathlibExt.Probability.Martingale (SkorokhodSpace)

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.BernoulliFactoryDualityWanted

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The frequency chain of the factory-driven model.** Each of the `N` offspring copies a
uniform parent with probability `1 - σ/N`, and otherwise runs the factory on parents sampled
with replacement, so conditionally on the past it is of type `A` with probability
`(1 - σ/N) y + (σ/N) f(y)` at current frequency `y`, independently of the others: the next
count is binomial with that success probability.

Source: J. Koskela, K. Łatuszyński and D. Spanò, "Bernoulli factories and duality in
Wright–Fisher and Allen–Cahn models of population genetics", *Theoretical Population Biology*
156 (2024), 40–45, https://doi.org/10.1016/j.tpb.2024.01.002; numbering of
arXiv:2306.03539v3, (2) and Theorem 1. -/
def IsFactoryChain (N : ℕ) (σ : ℝ) (F : Factory) (prob : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) : Prop :=
  Adapted ℱ X ∧ (∀ g ω, X g ω ∈ Icc (0 : ℝ) 1) ∧
    (∀ g ω, ∃ j : ℕ, j ≤ N ∧ X g ω = j / N) ∧
    ∀ g : ℕ, ∀ j ≤ N,
      prob[Set.indicator {ω | X (g + 1) ω = j / N} (fun _ => (1 : ℝ)) | ℱ g] =ᵐ[prob]
        fun ω =>
          (N.choose j : ℝ) *
            ((1 - σ / N) * X g ω + σ / N * F.f (X g ω)) ^ j *
            (1 - ((1 - σ / N) * X g ω + σ / N * F.f (X g ω))) ^ (N - j)

/-- **The diffusion limit.** For an admissible factory and converging initial frequencies, the
rescaled frequency processes converge in law in the Skorokhod space to the diffusion with
generator `generator σ F`.

The chains are required only for `N > σ`, where the per-offspring probability
`(1 - σ/N) y + (σ/N) f(y)` lies in `[0,1]`.

The convergence is tested against the bounded continuous functionals of the Skorokhod space
`MathlibExt.Probability.Martingale.SkorokhodSpace` (the J1 topology), and the paths are the
given càdlàg representatives of the chains and of the limit. As the page records, the source
states the convergence "subject to appropriate initial conditions"; the hypothesis here is
the convergence in law of the initial frequencies, without which the conclusion fails.

Source: J. Koskela, K. Łatuszyński and D. Spanò, "Bernoulli factories and duality in
Wright–Fisher and Allen–Cahn models of population genetics", *Theoretical Population Biology*
156 (2024), 40–45, https://doi.org/10.1016/j.tpb.2024.01.002; numbering of
arXiv:2306.03539v3, Theorem 1 with (3). -/
theorem_wanted tendsto_frequency_of_isFactoryChain {σ : ℝ} (hσ : 0 ≤ σ) {F : Factory}
    (hF : F.IsAdmissible) {T : ℝ} (hT : 0 < T) (prob : Measure Ω) [IsProbabilityMeasure prob]
    {ℱd : ℕ → Filtration ℕ mΩ} {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ N : ℕ, σ < N → IsFactoryChain N σ F prob (ℱd N) (X N))
    {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ} (hY : IsDiffusion σ F ℱ prob Y)
    {pathN : ℕ → Ω → SkorokhodSpace T} {pathY : Ω → SkorokhodSpace T}
    (hpathN : ∀ N : ℕ, σ < N → ∀ ω (t : Icc (0 : ℝ) T),
      pathN N ω t = X N ⌊(N : ℝ) * (t : ℝ)⌋₊ ω)
    (hpathY : ∀ ω (t : Icc (0 : ℝ) T), pathY ω t = Y (Real.toNNReal (t : ℝ)) ω)
    (hmeas : (∀ N, Measurable (pathN N)) ∧ Measurable pathY)
    (hinit : ∀ G : ℝ → ℝ, Continuous G → (∃ C, ∀ y, |G y| ≤ C) →
      Tendsto (fun N => ∫ ω, G (X N 0 ω) ∂prob) atTop (𝓝 (∫ ω, G (Y 0 ω) ∂prob))) :
    ∀ G : SkorokhodSpace T → ℝ, Continuous G → (∃ C : ℝ, ∀ x, |G x| ≤ C) →
      Tendsto (fun N => ∫ ω, G (pathN N ω) ∂prob) atTop (𝓝 (∫ ω, G (pathY ω) ∂prob))

/-- **The limiting ancestral process.** There is a branching–coalescing Markov chain, with
right-constant `ℕ`-valued paths having finitely many jumps on compact intervals, started from
`n` and solving the martingale problem for `ancestralGenerator σ F` against the finitely
supported test functions — the standard form, since the coalescence rate grows quadratically
in the number of lineages: it coalesces at rate `C(n,2)` and, at level `k`, branches at rate
`σ n (3/4)^{k-1}(1/4)` by adding `η(f,k) - 1` lineages.

As the page records, this is the generator of the **limiting** ancestral count, not of the
finite-population chain, which can have simultaneous and multiple mergers. That the
population's ancestral counts `A^{(N)}_{⌊Nt⌋}` converge to this chain is the source's
Theorem 2 and is not stated here; only the existence of the limiting chain is.

The chain can explode. For instance the factory with `η(f, 1) = 1`, `f_1 = id` and, for
`k ≥ 2`, `η(f, k) = 2^{2^k}`, `f_k ≡ 0` (target `p/4`) is admissible, and for `σ > 0` the
number of lineages started from `n ≥ 1` reaches infinity in finite time almost surely, so no
process with finitely many jumps on compacts exists. The summability hypothesis `hη`, which
says `E log η(f, L) < ∞` for `L ∼ Geo(1/4)`, rules that out by the Lyapunov function
`log(n + 1)`; a doubling `η(f, k) = 2^k` satisfies it. The source does not state this
condition.

Source: J. Koskela, K. Łatuszyński and D. Spanò, "Bernoulli factories and duality in
Wright–Fisher and Allen–Cahn models of population genetics", *Theoretical Population Biology*
156 (2024), 40–45, https://doi.org/10.1016/j.tpb.2024.01.002; numbering of
arXiv:2306.03539v3, Theorem 2 with (4). -/
theorem_wanted exists_ancestralProcess {σ : ℝ} (hσ : 0 ≤ σ) {F : Factory}
    (hF : F.IsAdmissible)
    (hη : Summable fun k : ℕ => (3 / 4 : ℝ) ^ k * Real.log (F.η (k + 1))) (n : ℕ) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (prob : Measure Ω')
      (ℱ : @Filtration Ω' ℝ≥0 _ mΩ') (A : ℝ≥0 → Ω' → ℕ),
      IsProbabilityMeasure prob ∧ (∀ᵐ ω ∂prob, A 0 ω = n) ∧
      (∀ ω, ∀ t : ℝ≥0, ∃ ε > 0, ∀ s : ℝ≥0, (t : ℝ) ≤ s → (s : ℝ) < t + ε → A s ω = A t ω) ∧
      (∀ ω, ∀ T : ℝ≥0, {t : ℝ≥0 | t ≤ T ∧ ∃ s < t, ∀ u : ℝ≥0, s < u → u < t →
        A u ω = A s ω ∧ A t ω ≠ A s ω}.Finite) ∧
      Adapted ℱ (fun t ω => (A t ω : ℝ)) ∧
      ∀ h : ℕ → ℝ, (Function.support h).Finite →
        Martingale (fun t ω => h (A t ω) - h (A 0 ω) -
          ∫ s in (0 : ℝ)..(t : ℝ), ancestralGenerator σ F h (A (Real.toNNReal s) ω)) ℱ prob

/-- **The duality.** For the diffusion `Y` and the Bernstein coefficient process `V`, the
Bernstein pairing is the duality function: starting `Y` at `y` and `V` at a vector `v` of
degree `n`,

`E[⟨B_n(Y_t), v⟩ | Y_0 = y] = E[⟨B_{dim V_t}(y), V_t⟩ | V_0 = v]`.

(The source also identifies the degree of `V_t` with the ancestral process started at `n`;
that identification is not part of this statement.)

The hypothesis `_hη` is the one of `exists_ancestralProcess`. It is not needed here, since
`hV` already asks the dual process to have finitely many jumps on compact intervals; it
records which factories admit such a process, because for `σ > 0` the dual of an exploding
factory has none. The source does not state it.

Source: J. Koskela, K. Łatuszyński and D. Spanò, "Bernoulli factories and duality in
Wright–Fisher and Allen–Cahn models of population genetics", *Theoretical Population Biology*
156 (2024), 40–45, https://doi.org/10.1016/j.tpb.2024.01.002; numbering of
arXiv:2306.03539v3, Theorem 3 with (7)–(9). -/
theorem_wanted duality_pairing_bernsteinVec {σ : ℝ} (hσ : 0 ≤ σ) {F : Factory}
    (hF : F.IsAdmissible)
    (_hη : Summable fun k : ℕ => (3 / 4 : ℝ) ^ k * Real.log (F.η (k + 1))) {probY probV :
    Measure Ω} [IsProbabilityMeasure probY]
    [IsProbabilityMeasure probV] {ℱY ℱV : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → Coeffs}
    (hY : IsDiffusion σ F ℱY probY Y) (hV : IsDualProcess σ F ℱV probV V)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {n : ℕ} {v : ℕ → ℝ}
    (hY0 : ∀ᵐ ω ∂probY, Y 0 ω = y) (hV0 : ∀ᵐ ω ∂probV, V 0 ω = ⟨n, v⟩) (t : ℝ≥0) :
    ∫ ω, pairing n (bernsteinVec n (Y t ω)) v ∂probY =
      ∫ ω, pairing (V t ω).dim (bernsteinVec (V t ω).dim y) (V t ω).coeff ∂probV

end WantedExt.Biology.PopulationGenetics.BernoulliFactoryDualityWanted
