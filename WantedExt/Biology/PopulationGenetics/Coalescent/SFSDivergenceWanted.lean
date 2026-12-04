/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Divergence of one-site frequency laws for neutral size histories

Terhorst and Song, *Fundamental limits on the accuracy of demographic inference based on the
sample frequency spectrum*, PNAS 112 (2015), 7677–7682, doi:10.1073/pnas.1503717112.
Numbering: arXiv:1505.04228v1, §§2–3 and proofs in §5. The paper fixes equal finite
post-bottleneck durations in §3.2. The bounds below use the fixed increasing grid of the
roadmap: Lemma 2 uses only monotonicity of the cumulative rate and the shared bottleneck.
In §5 the total-length estimate sums the first-wait estimates with the same coefficients
and uses the minimum size for its denominator; neither step uses equal spacings or an order
between the two histories. Theorem 3 then uses the one-site comparison (changing size values
at a single endpoint does not change the clock). Imposing `BottleneckFamily.EquallySpaced`
recovers the paper's convention. Both KL bounds use Mathlib's directed measure divergence in
nats. Comparing in the extended reals preserves infinity on the left and the sign of the real
upper bound on the right.
-/

@[expose] public section

open MeasureTheory Finset InformationTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open VariableSFS
open Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
open Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence

namespace WantedExt.Biology.PopulationGenetics.Coalescent.SFSDivergenceWanted

/-- Equation (1): for an admissible `η` and `m ≥ 2`,
`firstCoalMean η m = ∫_{t>0} t (a_m / η(t)) exp(−a_m Rη(t)) dt`, with `a_m = C(m,2)` and
`Rη = cumRate η`: the survival integral is the mean of the time-changed first-coalescence
density, in physical time. -/
theorem_wanted firstCoalMean_eq_density {η : ℝ → ℝ} (hη : Admissible η) {m : ℕ} (hm : 2 ≤ m) :
    firstCoalMean η m = ∫ t in Set.Ioi 0, t * ((m.choose 2 : ℝ) / η t) *
      Real.exp (-(m.choose 2 : ℝ) * cumRate η t)

/-- Equations (2)–(3): for an admissible `η` and `n ≥ 2`, every class length is positive,
`0 < L[n,b]` with `L[n,b] = classLength η n b` for `1 ≤ b < n`, and
`L[n,b] = ⟨c, W[n,b]⟩ = pairSum n c (classWeight n b)` with `c_m = firstCoalMean η m`. The
total is `Lₙ(η) = ⟨c, Vₙ⟩ = pairSum n c (treeWeight n)` and
`Lₙ(η) = ∑_{k=2}^{n} k * epochMean η n k`. -/
theorem_wanted classLength_representation {η : ℝ → ℝ} (hη : Admissible η) {n : ℕ} (hn : 2 ≤ n) :
    (∀ b : Fin (n - 1), 0 < classLength η n (b.val + 1) ∧
      classLength η n (b.val + 1) = pairSum n (firstCoalMean η) (classWeight n (b.val + 1))) ∧
    totalLength η n = pairSum n (firstCoalMean η) (treeWeight n) ∧
    totalLength η n = ∑ k ∈ Icc 2 n, k * epochMean η n k

/-- Theorem 1, equation (6): let `η` and `ζ` be admissible histories that coincide on
`[0, cut]`, with `η(t) ≤ ζ(u)` for every pair `t, u > cut` (not merely at equal times). Then
for every `n ≥ 2`, `D(q^η ‖ q^ζ) ≤ ⟨c^ζ − c^η, Vₙ⟩ / Lₙ(η)`, where the right side is
`relativeFirstWaitLength η ζ n` and `D` is `siteDivergence`, taken from the first one-site
law to the second: the relative change of the first-wait total length. -/
theorem_wanted klDiv_siteLaw_le_relativeLength {η ζ : ℝ → ℝ} (hη : Admissible η)
    (hζ : Admissible ζ) {n : ℕ} (hn : 2 ≤ n) {cut : ℝ} (hc : 0 ≤ cut)
    (hpre : Set.EqOn η ζ (Set.Icc 0 cut)) (htail : ∀ t > cut, ∀ u > cut, η t ≤ ζ u) :
    siteDivergence η ζ n ≤ (relativeFirstWaitLength η ζ n : EReal)

/-- Equations (4) and (5) at constant size `N > 0` and `n ≥ 2`:
`classLength (fun _ => N) n b = 2N/b` for `1 ≤ b < n`, and
`totalLength (fun _ => N) n = 2N H_{n-1}` with `H_{n-1} = tajimaA1 n`. Neither expression is a
class probability. -/
theorem_wanted constant_lengths {N : ℝ} (hN : 0 < N) {n : ℕ} (hn : 2 ≤ n) :
    (∀ b : Fin (n - 1), classLength (fun _ => N) n (b.val + 1) = 2 * N / (b.val + 1 : ℕ)) ∧
      totalLength (fun _ => N) n = 2 * N * tajimaA1 n

/-- Equation (16) and the denominator estimate in the proof of Theorem 3: for any members
`x, y` of the family and every `n ≥ 2`, with `Lₙ = totalLength` and `H_{n-1} = tajimaA1 n`,
`Lₙ(y) − Lₙ(x) ≤ 2 J δ exp(−τ_B/ε) H_{n-1}` and `Lₙ(x) ≥ 2 ε H_{n-1}`. The same harmonic factor
appears in both bounds. -/
theorem_wanted bottleneck_length_bounds {I J : ℕ} (F : BottleneckFamily I J) (x y : Fin J → Bool)
    {n : ℕ} (hn : 2 ≤ n) :
    totalLength (F.history y).sizeFn n - totalLength (F.history x).sizeFn n ≤
      (J * F.delta * Real.exp (-F.duration / F.epsilon)) * (2 * tajimaA1 n) ∧
    2 * F.epsilon * tajimaA1 n ≤ totalLength (F.history x).sizeFn n

/-- Theorem 3, equation (12): if every size of member `x` at times `t ≥ start I` is at most
every size of member `y` at times `u ≥ start I`, the cut included, then for every `n ≥ 2`,
`D(qˣ ‖ qʸ) ≤ J (δ/ε) exp(−τ_B/ε)`, with `D = siteDivergence` from the one-site law of `x` to
that of `y`, `ε` the bottleneck size and `τ_B` its duration. The bound does not depend on `n`. -/
theorem_wanted klDiv_siteLaw_bottleneck_le {I J : ℕ} (F : BottleneckFamily I J)
    (x y : Fin J → Bool)
    (htail : ∀ t ≥ F.start I, ∀ u ≥ F.start I, (F.history x).sizeFn t ≤ (F.history y).sizeFn u) :
    ∀ n : ℕ, 2 ≤ n →
      siteDivergence (F.history x).sizeFn (F.history y).sizeFn n ≤
        ((J * (F.delta / F.epsilon) * Real.exp (-F.duration / F.epsilon) : ℝ) : EReal)

end WantedExt.Biology.PopulationGenetics.Coalescent.SFSDivergenceWanted
