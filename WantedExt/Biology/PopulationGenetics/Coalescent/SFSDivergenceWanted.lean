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
and uses the minimum size for its denominator; neither step uses equal spacings. Theorem 3
then uses the one-site comparison (changing size values at a single endpoint does not change
the clock). Imposing `BottleneckFamily.EquallySpaced` recovers the paper's convention.
Both KL bounds use Mathlib's directed
measure divergence in nats. Comparing in the extended reals preserves infinity on the left
and the sign of the real upper bound on the right.
-/

@[expose] public section

open MeasureTheory Finset InformationTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open VariableSFS
open Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence

namespace WantedExt.Biology.PopulationGenetics.Coalescent.SFSDivergenceWanted

/-- Equation (1): the first-coalescence survival integral is the first moment of the
time-changed density `a_m / η(t) * exp(-a_m Rη(t))`, for a finite-mean history. -/
theorem_wanted firstCoalMean_eq_density {η : ℝ → ℝ} (hη : Admissible η) {m : ℕ} (hm : 2 ≤ m) :
    firstCoalMean η m = ∫ t in Set.Ioi 0, t * ((m.choose 2 : ℝ) / η t) *
      Real.exp (-(m.choose 2 : ℝ) * cumRate η t)

/-- Equations (2)–(3): expected class lengths are positive and are linear combinations of
first-coalescence means with the history-independent class coefficients. Their sum is the
expected tree length in either the first-coalescence basis or the occupation-time basis. -/
theorem_wanted classLength_representation {η : ℝ → ℝ} (hη : Admissible η) {n : ℕ} (hn : 2 ≤ n) :
    (∀ b : Fin (n - 1), 0 < classLength η n (b.val + 1) ∧
      classLength η n (b.val + 1) = pairSum n (firstCoalMean η) (classWeight n (b.val + 1))) ∧
    totalLength η n = pairSum n (firstCoalMean η) (treeWeight n) ∧
    totalLength η n = ∑ k ∈ Icc 2 n, k * epochMean η n k

/-- Theorem 1, equation (6). The histories coincide through `cut` (inclusive). Beyond it,
*every* size of the first history is at most *every* size of the second, not merely the
size at the same time. KL is taken from the first segregating-site law to the second. -/
theorem_wanted klDiv_siteLaw_le_relativeLength {η ζ : ℝ → ℝ} (hη : Admissible η)
    (hζ : Admissible ζ) {n : ℕ} (hn : 2 ≤ n) {cut : ℝ} (hc : 0 ≤ cut)
    (hpre : Set.EqOn η ζ (Set.Icc 0 cut)) (htail : ∀ t > cut, ∀ u > cut, η t ≤ ζ u) :
    siteDivergence η ζ n ≤ (relativeFirstWaitLength η ζ n : EReal)

/-- Equations (4) and (5) at constant size `N`: the unfolded raw length in class `b` is
`2N/b`, and the total is `2N H_{n-1}`. Neither expression is a class probability. -/
theorem_wanted constant_lengths {N : ℝ} (hN : 0 < N) {n : ℕ} (hn : 2 ≤ n) :
    (∀ b : Fin (n - 1), classLength (fun _ => N) n (b.val + 1) = 2 * N / (b.val + 1 : ℕ)) ∧
      totalLength (fun _ => N) n = 2 * N * tajimaA1 n

/-- Equation (16) and the denominator estimate in the proof of Theorem 3. The same harmonic
factor multiplies the upper bound on the total-length difference and the lower bound on
the first total length. The family is ordered across the entire closed tail. -/
theorem_wanted bottleneck_length_bounds {I J : ℕ} (F : BottleneckFamily I J) (x y : Fin J → Bool)
    (htail : ∀ t ≥ F.start I, ∀ u ≥ F.start I, (F.history x).sizeFn t ≤ (F.history y).sizeFn u)
    {n : ℕ} (hn : 2 ≤ n) :
    totalLength (F.history y).sizeFn n - totalLength (F.history x).sizeFn n ≤
      (J * F.delta * Real.exp (-F.duration / F.epsilon)) * (2 * tajimaA1 n) ∧
    2 * F.epsilon * tajimaA1 n ≤ totalLength (F.history x).sizeFn n

/-- Theorem 3, equation (12). All post-bottleneck sizes of the first history are below or
equal to all such sizes of the second, **including** the cut. The very same upper bound
works for every sample size `n ≥ 2`, for a single segregating site. -/
theorem_wanted klDiv_siteLaw_bottleneck_le {I J : ℕ} (F : BottleneckFamily I J)
    (x y : Fin J → Bool)
    (htail : ∀ t ≥ F.start I, ∀ u ≥ F.start I, (F.history x).sizeFn t ≤ (F.history y).sizeFn u) :
    ∀ n : ℕ, 2 ≤ n →
      siteDivergence (F.history x).sizeFn (F.history y).sizeFn n ≤
        ((J * (F.delta / F.epsilon) * Real.exp (-F.duration / F.epsilon) : ℝ) : EReal)

end WantedExt.Biology.PopulationGenetics.Coalescent.SFSDivergenceWanted
