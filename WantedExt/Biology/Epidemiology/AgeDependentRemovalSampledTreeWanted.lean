/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Sampled epidemic trees with age-dependent removal

An epidemic is a splitting tree in which infectives transmit at rate `b`. At the end of an
infectious lifetime, an individual either recovers without being sampled, with probability `c1`
and lifetime law `V1`, or is removed and sampled, with probability `c2` and lifetime law `V2`.
The lifetime laws live on `ℝ≥0∞`, so they can put mass at `∞`; their support condition excludes
only `0`.

The plane splitting tree is represented explicitly by its jumping chronological contour process.
An input is an i.i.d. sequence of contour waiting times, outcome marks and lifetimes. The contour
drifts downward at unit speed between events, jumps by the next lifetime, is reflected below the
observation horizon and is killed when it reaches zero. A sampled tip is a marked jump ending at
or below the horizon. Its sampling time is the post-jump height, and the coalescence time of two
successive sampled tips is the smallest pre-jump height between them. Thus `contourSampleTime`
and `contourCoalescenceTime` are the source's `Sᵢ` and `Rᵢ`, not abstract state variables.

For the scale function `W` of the unmarked contour, `C` and `U` are the convolution and its
primitive used by Lambert, Alexander and Stadler. The wanted theorem says that the actual
contour-derived finite-dimensional laws factor through a killed Markov kernel, and gives the
initial law, transition tails, killing probability and densities. The two products below are the
likelihood conditional on at least one sample and its version with every transition conditioned
on continuation.

Source: A. Lambert, H. K. Alexander and T. Stadler, "Phylogenetic analysis accounting for
age-dependent death and sampling with applications to epidemics", arXiv:1306.3427 (2013),
Sections 3–6, Theorem 6.3 and Corollary 6.4, https://doi.org/10.48550/arXiv.1306.3427.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AgeDependentRemovalSampledTreeWanted

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-- Parameters of the age-dependent removal model. The probability laws `V1` and `V2` are
supported on `(0, ∞]`; an atom at `∞` represents an infectious period that never ends. -/
structure Model where
  /-- Transmission rate. -/
  b : ℝ
  /-- Probability of recovery without sampling. -/
  c1 : ℝ
  /-- Probability of removal with sampling. -/
  c2 : ℝ
  /-- Observation horizon. -/
  t : ℝ
  /-- Infectious-lifetime law conditional on recovery without sampling. -/
  V1 : Measure ℝ≥0∞
  /-- Infectious-lifetime law conditional on removal with sampling. -/
  V2 : Measure ℝ≥0∞
  /-- The transmission rate is positive. -/
  b_pos : 0 < b
  /-- The first outcome probability is nonnegative. -/
  c1_nonneg : 0 ≤ c1
  /-- The second outcome probability is nonnegative. -/
  c2_nonneg : 0 ≤ c2
  /-- Recovery without sampling and removal with sampling exhaust the outcomes. -/
  c1_add_c2 : c1 + c2 = 1
  /-- The observation horizon is positive. -/
  t_pos : 0 < t
  /-- `V1` is a probability measure. -/
  V1_univ : V1 univ = 1
  /-- `V2` is a probability measure. -/
  V2_univ : V2 univ = 1
  /-- `V1` assigns full mass to `(0, ∞]`. -/
  V1_support : V1 (Ioc 0 ⊤) = 1
  /-- `V2` assigns full mass to `(0, ∞]`. -/
  V2_support : V2 (Ioc 0 ⊤) = 1

/-- The killing rate `q = b c₂` of the contour process between sampled jumps. -/
def q (M : Model) : ℝ := M.b * M.c2

/-- `e^{-λr}` on the extended half-line, with the source's convention `e^{-λ∞} = 0`. -/
noncomputable def expNegExtended (lam : ℝ) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 0 else Real.exp (-lam * r.toReal)

/-- The Laplace exponent
`ψ₁(λ) = λ - b c₁ ∫ (1 - e^{-λr}) P(V₁ ∈ dr)` of the contour process containing only
unsampled infectious lifetimes. -/
noncomputable def psi1 (M : Model) (lam : ℝ) : ℝ :=
  lam - M.b * M.c1 * ∫ r, (1 - expNegExtended lam r) ∂M.V1

/-- The finite, positive part of a lifetime law on `(0, ∞]`, pushed to real time. Its missing mass
is precisely the atom at `∞`. -/
noncomputable def finiteLifetimeLaw (V : Measure ℝ≥0∞) : Measure ℝ :=
  (V.restrict (Ioo 0 ⊤)).map ENNReal.toReal

/-- `W` is the `q`-scale function of the unsampled contour process (Lambert, Alexander and Stadler,
Section 5, equation (5)): it is nonnegative and nondecreasing, satisfies `W(0)=1`, and its Laplace
transform is `1 / (ψ₁(λ)-q)` for positive `λ` above the inverse root `φ(q)`, equivalently for
`0 < λ` and `q < ψ₁(λ)`. Continuity on `[0,∞)` fixes the pointwise version needed for convolution
against lifetime laws with atoms. No everywhere-differentiability assumption is made: atoms in
`V₁` can produce nondifferentiability points of the canonical scale function. -/
def IsScaleFunction (M : Model) (W : ℝ → ℝ) : Prop :=
  Measurable W ∧ (∀ x < 0, W x = 0) ∧ (∀ x, 0 ≤ W x) ∧ Monotone W ∧ W 0 = 1 ∧
    ContinuousOn W (Ici 0) ∧
      ∀ lam, 0 < lam → q M < psi1 M lam →
        IntegrableOn (fun x => Real.exp (-lam * x) * W x) (Ioi 0) ∧
          ∫ x in Ioi 0, Real.exp (-lam * x) * W x = 1 / (psi1 M lam - q M)

/-- One event of the contour construction: exploration waiting time, sampled-outcome mark and
infectious lifetime. -/
abbrev ContourEvent := ℝ × (Bool × ℝ≥0∞)

/-- The i.i.d. event stream from which the jumping chronological contour is constructed. Coordinate
zero supplies the progenitor's outcome and lifetime; its otherwise unused waiting time has the
same exponential law as the later inter-event waiting times. -/
abbrev ContourInput := ℕ → ContourEvent

/-- The joint law of outcome and lifetime: unsampled recovery with mass `c₁` and law `V₁`, or
sampled removal with mass `c₂` and law `V₂`. -/
noncomputable def markedLifetimeLaw (M : Model) : Measure (Bool × ℝ≥0∞) :=
  ENNReal.ofReal M.c1 • (Measure.dirac false).prod M.V1 +
    ENNReal.ofReal M.c2 • (Measure.dirac true).prod M.V2

/-- The law of one contour event: an exponential waiting time of rate `b`, independent of the
outcome and its lifetime. Thinning its marks gives the two independent jump rates `bc₁` and
`bc₂` of the source. -/
noncomputable def contourEventLaw (M : Model) : Measure ContourEvent :=
  (expMeasure M.b).prod (markedLifetimeLaw M)

/-- Waiting time before contour event `n`. Coordinate zero is unused. -/
def contourWait (ω : ContourInput) (n : ℕ) : ℝ := (ω n).1

/-- Whether event `n` is removal with sampling. -/
def contourMarked (ω : ContourInput) (n : ℕ) : Bool := (ω n).2.1

/-- Infectious lifetime carried by contour event `n`. -/
def contourLifetime (ω : ContourInput) (n : ℕ) : ℝ≥0∞ := (ω n).2.2

/-- The raw post-jump height. An infinite lifetime necessarily overshoots the finite horizon. -/
noncomputable def rawJumpEnd (M : Model) (pre : ℝ) (life : ℝ≥0∞) : ℝ :=
  if life = ⊤ then M.t + 1 else pre + life.toReal

/-- Pre- and post-jump heights of the reflected, killed jumping chronological contour. The
progenitor is event zero. Later events occur after their waiting time only if downward unit drift
has not yet reached zero; jump endpoints above `t` are reflected to `t`. -/
noncomputable def contourHeights (M : Model) (ω : ContourInput) : ℕ → ℝ × ℝ
  | 0 => (0, min M.t (rawJumpEnd M 0 (contourLifetime ω 0)))
  | n + 1 =>
      let pre := max 0 ((contourHeights M ω n).2 - contourWait ω (n + 1))
      let post := if pre = 0 then 0 else min M.t (rawJumpEnd M pre (contourLifetime ω (n + 1)))
      (pre, post)

/-- Event `k` is a sampled tip before the horizon: its marked jump occurs before killing and ends
at or below `t` (marked jumps overshooting `t` are reflections, not observed samples). -/
def IsAcceptedSample (M : Model) (ω : ContourInput) (k : ℕ) : Prop :=
  contourMarked ω k = true ∧ rawJumpEnd M (contourHeights M ω k).1 (contourLifetime ω k) ≤ M.t ∧
    (k = 0 ∨ 0 < (contourHeights M ω k).1)

/-- Event `k` is the `i`-th sampled tip in left-to-right contour order (zero-indexed). -/
noncomputable def IsSampleIndex (M : Model) (ω : ContourInput) (i k : ℕ) : Prop := by
  classical
  exact IsAcceptedSample M ω k ∧
    ((Finset.range k).filter fun j => IsAcceptedSample M ω j).card = i

/-- Index of the `i`-th sampled tip, if it exists. -/
noncomputable def contourSampleIndex (M : Model) (ω : ContourInput) (i : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ k, IsSampleIndex M ω i k then some (Nat.find h) else none

/-- Sampling time `Sᵢ`: the post-jump contour height of the `i`-th sampled tip. -/
noncomputable def contourSampleTime (M : Model) (ω : ContourInput) (i : ℕ) : Option ℝ :=
  (contourSampleIndex M ω i).map fun k => (contourHeights M ω k).2

/-- The smallest contour height between accepted event indices `i < j`, computed from the pre-jump
heights at events `i+1,…,j`. -/
noncomputable def contourMinimumBetween (M : Model) (ω : ContourInput) (i j : ℕ) : ℝ :=
  if h : (Finset.Ioc i j).Nonempty then
    (Finset.Ioc i j).inf' h fun k => (contourHeights M ω k).1
  else 0

/-- Coalescence time `Rᵢ₊₁`: the infimum of the contour between sampled tips `i` and `i+1`. -/
noncomputable def contourCoalescenceTime (M : Model) (ω : ContourInput) (i : ℕ) : Option ℝ :=
  match contourSampleIndex M ω i, contourSampleIndex M ω (i + 1) with
  | some k, some l => some (contourMinimumBetween M ω k l)
  | _, _ => none

/-- A path of `n+1` sampled tips: their sampling times and the `n` intervening coalescence times. -/
abbrev SampledPath (n : ℕ) := (Fin (n + 1) → ℝ) × (Fin n → ℝ)

/-- The first `n+1` sampling times and `n` coalescence times extracted from one contour input.
Values after killing are filled with zero, but are removed by `contourPathLaw` before mapping. -/
noncomputable def contourPath (M : Model) (n : ℕ) (ω : ContourInput) : SampledPath n :=
  (fun i => (contourSampleTime M ω i).getD 0,
    fun i => (contourCoalescenceTime M ω i).getD 0)

/-- The subprobability law of the first `n+1` sampled tips of the epidemic contour. Its mass is the
probability that those samples exist. -/
noncomputable def contourPathLaw (M : Model) (P : Measure ContourInput) (n : ℕ) :
    Measure (SampledPath n) :=
  (P.restrict {ω | (contourSampleTime M ω n).isSome}).map (contourPath M n)

/-- The subprobability law of an epidemic contour having exactly `n+1` sampled tips, with the
sampling and coalescence times retained. -/
noncomputable def exactContourPathLaw (M : Model) (P : Measure ContourInput) (n : ℕ) :
    Measure (SampledPath n) :=
  (P.restrict {ω | (contourSampleTime M ω n).isSome ∧
    (contourSampleTime M ω (n + 1)).isNone}).map (contourPath M n)

/-- `C₁⁽q⁾(z) = q ∫₀ᶻ W₁⁽q⁾(z-u) P(V₂ ∈ du)`. -/
noncomputable def C (M : Model) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  q M * ∫ u in Ioc 0 z, W (z - u) ∂finiteLifetimeLaw M.V2

/-- `U₁⁽q⁾(z) = 1 + ∫₀ᶻ C₁⁽q⁾(s) ds`. -/
noncomputable def U (M : Model) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  1 + ∫ s in (0 : ℝ)..z, C M W s

/-- The probability `k(x) = U(t-x) / U(t)` that the sampled-tree chain is killed after a sample
at time `x`. -/
noncomputable def killProb (M : Model) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  U M W (M.t - x) / U M W M.t

/-- The probability `p = C(t) / (b U(t))` that at least one infective is sampled by time `t`. -/
noncomputable def nonemptyProb (M : Model) (W : ℝ → ℝ) : ℝ :=
  C M W M.t / (M.b * U M W M.t)

/-- The continuous part of the first-sampling-time law in Theorem 6.3. The other part is
`c₂ P(V₂ ∈ dz)`. -/
noncomputable def firstContinuousDensity (M : Model) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  M.c2 * ∫ u in Ioc 0 z, deriv W (z - u) ∂finiteLifetimeLaw M.V2 -
    C M W z * C M W M.t / (M.b * U M W M.t)

/-- The first-sampling-time subprobability law in Theorem 6.3. Its mass is `p`, because the sampled
sequence is empty with probability `1-p`. -/
noncomputable def firstLaw (M : Model) (W : ℝ → ℝ) : Measure ℝ :=
  ENNReal.ofReal M.c2 • (finiteLifetimeLaw M.V2).restrict (Ioc 0 M.t) +
    (volume.restrict (Ioc 0 M.t)).withDensity
      (fun z => ENNReal.ofReal (firstContinuousDensity M W z))

/-- The density in `z` of `Pₓ(R > y, S ∈ dz)`. -/
noncomputable def transitionTailDensity (M : Model) (W : ℝ → ℝ)
    (x y z : ℝ) : ℝ :=
  C M W (z - y) * U M W (M.t - x) / U M W (M.t - y) -
    if x ≤ z then C M W (z - x) else 0

/-- When `V₂` has a density, the density
`f(x;y,z) = U(t-x)/U(t-y) [C'(z-y) - C(z-y) C(t-y)/U(t-y)]` of the transition law. -/
noncomputable def transitionDensity (M : Model) (W : ℝ → ℝ)
    (x y z : ℝ) : ℝ :=
  U M W (M.t - x) / U M W (M.t - y) *
    (deriv (C M W) (z - y) - C M W (z - y) * C M W (M.t - y) / U M W (M.t - y))

/-- When `V₂` has a density, the density
`g(z) = b⁻¹ [C'(z) - C(z) C(t)/U(t)]` of the first sampling time. -/
noncomputable def firstDensity (M : Model) (W : ℝ → ℝ) (z : ℝ) : ℝ :=
  (deriv (C M W) z - C M W z * C M W M.t / U M W M.t) / M.b

/-- A sub-Markov law for the actual contour-derived sampled tree: `first` is the defective law of
`S₁`, and `step x` is the defective conditional law of the next pair `(R,S)` after a sample at
`x`. -/
structure SampledTreeLaw where
  /-- Defective law of the first sampling time. -/
  first : Measure ℝ
  /-- Defective transition law of the next coalescence and sampling times. -/
  step : ℝ → Measure (ℝ × ℝ)
  /-- The first law has mass at most one. -/
  first_subprob : first univ ≤ 1
  /-- Every transition law has mass at most one. -/
  step_subprob : ∀ x, step x univ ≤ 1
  /-- Transition probabilities are measurable in the preceding sampling time. -/
  measurable_step : ∀ A, MeasurableSet A → Measurable fun x => step x A

/-- The finite-dimensional law generated by a first law and its sub-Markov transition. -/
noncomputable def sampledChainPathLaw (L : SampledTreeLaw) :
    (n : ℕ) → Measure (SampledPath n)
  | 0 => L.first.map fun z => (fun _ => z, fun i => i.elim0)
  | n + 1 => (sampledChainPathLaw L n).bind fun p =>
      (L.step (p.1 (Fin.last n))).map fun rs =>
        (Fin.snoc (α := fun _ => ℝ) p.1 rs.2, Fin.snoc (α := fun _ => ℝ) p.2 rs.1)

/-- The transition law `L` is the law of the sampled epidemic contour when every finite path law
extracted from the contour equals the law generated by `L.first` and `L.step`. This equality is
the killed Markov property for `S₁,(R₂,S₂),(R₃,S₃),…`, including its random lifetime. -/
def IsLawOfSampledContour (M : Model) (P : Measure ContourInput) (L : SampledTreeLaw) : Prop :=
  ∀ n, contourPathLaw M P n = sampledChainPathLaw L n

/-- The transition law conditioned on the chain not being killed after state `x`. -/
noncomputable def conditionedStep (L : SampledTreeLaw) (M : Model) (W : ℝ → ℝ)
    (x : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (1 - killProb M W x))⁻¹ • L.step x

/-- The finite path law obtained after conditioning the first sample to exist and conditioning each
of the first `n` transitions on continuation. Its transition kernel is
`p(x; ·) / (1-k(x))`, the kernel in the remark following Theorem 6.3. -/
noncomputable def conditionedChainPathLaw (L : SampledTreeLaw) (M : Model) (W : ℝ → ℝ) :
    (n : ℕ) → Measure (SampledPath n)
  | 0 => ((ENNReal.ofReal (nonemptyProb M W))⁻¹ • L.first).map
      fun z => (fun _ => z, fun i => i.elim0)
  | n + 1 => (conditionedChainPathLaw L M W n).bind fun p =>
      (conditionedStep L M W (p.1 (Fin.last n))).map fun rs =>
        (Fin.snoc (α := fun _ => ℝ) p.1 rs.2, Fin.snoc (α := fun _ => ℝ) p.2 rs.1)

/-- The likelihood measure for a fixed sample count: generate the observed number of samples using
the continuation-conditioned kernel, then weight the last sample by its killing probability. -/
noncomputable def sampleCountConditionedTreeLaw (L : SampledTreeLaw) (M : Model) (W : ℝ → ℝ)
    (n : ℕ) : Measure (SampledPath n) :=
  (conditionedChainPathLaw L M W n).withDensity fun p =>
    ENNReal.ofReal (killProb M W (p.1 (Fin.last n)))

/-- The transition law written from the density `f`, supported on
`0 ≤ R < min(x,S)` and `S < t`. -/
noncomputable def transitionDensityLaw (M : Model) (W : ℝ → ℝ) (x : ℝ) :
    Measure (ℝ × ℝ) :=
  (volume.restrict {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < min x p.2 ∧ p.2 < M.t}).withDensity
    fun p => ENNReal.ofReal (transitionDensity M W x p.1 p.2)

/-- The first-time law written from the density `g`, supported on `(0,t]`. -/
noncomputable def firstDensityLaw (M : Model) (W : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 M.t)).withDensity fun z => ENNReal.ofReal (firstDensity M W z)

/-- The likelihood of an oriented sampled tree conditional on at least one sample:
`g(z₁) k(zₙ) / p · ∏ᵢ f(zᵢ₋₁; yᵢ,zᵢ)`. The argument has `n+1` samples and `n`
coalescence times, so it represents a nonempty tree. -/
noncomputable def sampledTreeLikelihood (M : Model) (W : ℝ → ℝ) {n : ℕ}
    (z : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  firstDensity M W (z 0) * killProb M W (z (Fin.last n)) / nonemptyProb M W *
    ∏ i, transitionDensity M W (z i.castSucc) (y i) (z i.succ)

/-- The likelihood after conditioning every transition on continuation, as in Corollary 6.4:
each transition density is divided by `1-k(zᵢ₋₁)`. -/
noncomputable def sampleCountConditionedLikelihood (M : Model) (W : ℝ → ℝ) {n : ℕ}
    (z : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  firstDensity M W (z 0) * killProb M W (z (Fin.last n)) / nonemptyProb M W *
    ∏ i, transitionDensity M W (z i.castSucc) (y i) (z i.succ) /
      (1 - killProb M W (z i.castSucc))

/-- The valid domain for an oriented tree with `n+1` sampled tips: sampling times lie in `(0,t]`,
and each intervening coalescence time is nonnegative and precedes both adjacent samples. -/
def IsValidSampledPath (M : Model) (n : ℕ) (p : SampledPath n) : Prop :=
  (∀ i, p.1 i ∈ Ioc 0 M.t) ∧
    ∀ i, 0 ≤ p.2 i ∧ p.2 i < min (p.1 i.castSucc) (p.1 i.succ)

/-- Lebesgue measure on valid oriented sampled-tree paths. -/
noncomputable def sampledPathVolume (M : Model) (n : ℕ) : Measure (SampledPath n) :=
  volume.restrict {p | IsValidSampledPath M n p}

/-- The conditional-on-nonempty oriented-tree likelihood `L_S` as a density measure. -/
noncomputable def sampledTreeDensityLaw (M : Model) (W : ℝ → ℝ) (n : ℕ) :
    Measure (SampledPath n) :=
  (sampledPathVolume M n).withDensity fun p =>
    ENNReal.ofReal (sampledTreeLikelihood M W p.1 p.2)

/-- The sample-count-conditioned likelihood `L_n` as a density measure. -/
noncomputable def sampleCountConditionedDensityLaw (M : Model) (W : ℝ → ℝ) (n : ℕ) :
    Measure (SampledPath n) :=
  (sampledPathVolume M n).withDensity fun p =>
    ENNReal.ofReal (sampleCountConditionedLikelihood M W p.1 p.2)

/-- **Coalescence and sampling times of the sampled epidemic tree form a killed Markov chain**
(Lambert, Alexander and Stadler 2013, Theorem 6.3 and Corollary 6.4). Let `P` carry the i.i.d.
contour events of the age-dependent splitting-tree model. Then the actual times
`contourSampleTime` and `contourCoalescenceTime` extracted from the reflected, killed jumping
chronological contour have finite-dimensional laws generated by a sub-Markov sampled-tree law.
Its first mass is the probability of any sample, its missing transition mass is the killing
probability, and its tail transitions have the displayed scale-function density. Conditioned on
continuation, its transition kernel is `conditionedStep`, namely `p(x;·)/(1-k(x))`. If the finite
part of `V₂` has a density, the exact contour path law divided by the nonempty probability has
density `sampledTreeLikelihood` (`L_S`), while the path law generated by the continuation-
conditioned chain and final killing has density `sampleCountConditionedLikelihood` (`L_n`).

Source: Lambert, Alexander and Stadler (2013), Sections 3–6, Theorem 6.3 and Corollary 6.4. -/
public theorem_wanted exists_sampledTreeLaw (M : Model) (P : Measure ContourInput)
    [IsProbabilityMeasure P]
    (hcoord : ∀ i, HasLaw (fun ω : ContourInput => ω i) (contourEventLaw M) P)
    (hindep : iIndepFun (fun i (ω : ContourInput) => ω i) P)
    (W : ℝ → ℝ) (hW : IsScaleFunction M W) :
    ∃ L : SampledTreeLaw,
      IsLawOfSampledContour M P L ∧
      L.first = firstLaw M W ∧
      L.first univ = ENNReal.ofReal (nonemptyProb M W) ∧
      (∀ x ∈ Ioc 0 M.t,
        L.step x univ = ENNReal.ofReal (1 - killProb M W x)) ∧
      (∀ x ∈ Ioc 0 M.t, ∀ y ∈ Ico 0 x, ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioo y M.t →
        L.step x (Ioi y ×ˢ A) =
          ∫⁻ z in A, ENNReal.ofReal (transitionTailDensity M W x y z) ∂volume) ∧
      ∀ v2 : ℝ → ℝ, Measurable v2 → (∀ z, 0 ≤ v2 z) →
        finiteLifetimeLaw M.V2 = volume.withDensity (fun z => ENNReal.ofReal (v2 z)) →
          L.first = firstDensityLaw M W ∧
          (∀ x ∈ Ioc 0 M.t, L.step x = transitionDensityLaw M W x) ∧
          (0 < nonemptyProb M W →
            (∀ n, (ENNReal.ofReal (nonemptyProb M W))⁻¹ • exactContourPathLaw M P n =
              sampledTreeDensityLaw M W n) ∧
            ((∀ x ∈ Ioc 0 M.t, 0 < 1 - killProb M W x) →
              (∀ x ∈ Ioc 0 M.t, conditionedStep L M W x univ = 1) ∧
              ∀ n, sampleCountConditionedTreeLaw L M W n =
                sampleCountConditionedDensityLaw M W n))

end WantedExt.Biology.Epidemiology.AgeDependentRemovalSampledTreeWanted
