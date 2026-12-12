/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace WantedExt.Biology.IndelStateDeviationCorrelationWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- Number of zeros (`false` entries) of a binary root sequence `s` of length `k`. -/
noncomputable def rootZeroCount (k : ℕ) (s : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i => s i = false)).card

/-- State deviation of a binary sequence with length `K` and `Z` zeros:
`Δ = Z - K / 2`. -/
noncomputable def stateDeviation (K Z : ℕ) : ℝ := (Z : ℝ) - (K : ℝ) / 2

/-- State deviation of a binary sequence stored as a list (`false` is state `0`). -/
noncomputable def seqDev : List Bool → ℝ :=
  fun s => stateDeviation s.length (List.count false s)

/-- Alignment-free statistic `D(a,b) = Δ_a Δ_b`: the product of the state
deviations at the leaves `a` and `b`. -/
noncomputable def corrStatistic {Ω : Type*} (Δa Δb : Ω → ℝ) : Ω → ℝ :=
  fun ω => Δa ω * Δb ω

/-- Per-edge state-deviation decay factor `e^{-(2ν+μ)t}` of an edge with
substitution rate `ν`, deletion rate `μ` and length `t`. -/
noncomputable def channelDecay (nu mu t : ℝ) : ℝ := Real.exp (-(2 * nu + mu) * t)

/-- Per-edge expected-length growth factor `e^{-(μ-λ)t}` of an edge with
deletion rate `μ`, insertion rate `λ` and length `t`. -/
noncomputable def lengthGrowth (mu lam t : ℝ) : ℝ := Real.exp (-(mu - lam) * t)

/-- Molecular-clock rate `β = 4ν+μ+λ` for shared substitution rate `ν`,
deletion rate `μ` and insertion rate `λ`. -/
noncomputable def clockRate (nu mu lam : ℝ) : ℝ := 4 * nu + mu + lam

/-- Molecular-clock scale `κ = k e^{-(μ-λ)(t_u+t)}/4` for root length `k`,
shared deletion rate `μ` and insertion rate `λ`, stem length `t_u` and
leaf time `t`. -/
noncomputable def clockScale (k : ℕ) (mu lam tu t : ℝ) : ℝ :=
  (k : ℝ) * Real.exp (-(mu - lam) * (tu + t)) / 4

/-- Noise-slice tags of the fork `r → u → (a, b)`: the root-state slice, the
stem edge, the two leaf edges, and a probe slice for the single-ancestral-site count. The
slices are laid out so that disjoint slices give independent subtrees given the parent
sequence; this is not proved here. -/
inductive ForkBranch
  | root | stem | leafA | leafB | probe

/-- Noise space of the indel fork: one unit-interval draw per
`(branch, site, heap address, event step, coordinate)` tuple. Coordinates `0`,
`1` and `2` drive the substitution, deletion and insertion clocks of one
event; coordinate `3` draws uniform states for insertions and root sites.
Each site uses its own site index. The noise is laid out so that fresh heap addresses
(`2 * addr + 1`, `2 * addr + 2`) and incremented steps keep every event's draws disjoint;
this is not proved here. -/
abbrev IndelNoise := (ForkBranch × ℕ × ℕ × ℕ × Fin 4) → unitInterval

/-- The infinite product of unit-interval volume measures over all noise
coordinates. This is the probability measure supplying independent uniforms
to the indel construction. -/
noncomputable def noiseLaw : Measure IndelNoise :=
  Measure.infinitePi
    (fun _ : ForkBranch × ℕ × ℕ × ℕ × Fin 4 => (volume : Measure unitInterval))

/-- Exponential clock of rate `r` from a uniform draw `u`, with remaining time `t_rem`: for
`r > 0` the clock is `-(log u)/r`, with `log 0` taken as `0` (so `u = 0` gives `0`); for
`r ≤ 0` it is `t_rem + 1`, beyond the remaining time, so the event never fires. -/
noncomputable def expClock (u : unitInterval) (r t_rem : ℝ) : ℝ :=
  if r ≤ 0 then t_rem + 1 else -Real.log (u : ℝ) / r

/-- Fuel-truncated descendants of one site of state `s` on an edge with rates
`(ν, μ, λ)` and remaining time `t_rem`, reading event `(addr, step)` of site
`site` on noise slice `b`. The next event is the minimum of the substitution,
deletion and insertion clocks (ties broken towards substitution, then
deletion): past the horizon the site survives as `[s]`; substitution flips the
state and continues the same lineage; deletion returns `[]`; insertion draws a
child state, `1` exactly when its draw is below `1/2`, and concatenates the parent's and the
child's descendants in order, on fresh heap addresses. Fuel `0` returns the unresolved site `[s]`;
with all rates zero every site survives unchanged. -/
noncomputable def truncatedSiteDescs (u : IndelNoise) (b : ForkBranch) (site : ℕ)
    (nu mu lam t_rem : ℝ) (s : Bool) (addr step : ℕ) : ℕ → List Bool
  | 0 => [s]
  | f + 1 =>
      let cF := expClock (u (b, site, addr, step, 0)) nu t_rem
      let cD := expClock (u (b, site, addr, step, 1)) mu t_rem
      let cB := expClock (u (b, site, addr, step, 2)) lam t_rem
      let dt := min cF (min cD cB)
      if t_rem < dt then [s]
      else if cF ≤ cD ∧ cF ≤ cB then
        truncatedSiteDescs u b site nu mu lam (t_rem - dt) (!s) addr (step + 1) f
      else if cD ≤ cB then []
      else
        let sNew : Bool := decide ((u (b, site, addr, step, 3) : ℝ) < 1 / 2)
        (truncatedSiteDescs u b site nu mu lam (t_rem - dt) s (2 * addr + 1) 0 f) ++
          (truncatedSiteDescs u b site nu mu lam (t_rem - dt) sNew (2 * addr + 2) 0 f)

/-- The eventual stabilized value of `truncatedSiteDescs` as fuel increases,
if it exists; otherwise the unresolved site `[s]`. This specifies the value on
noise without an eventual descendant list. Each present site carries its own clocks, so an
empty parent sequence stays empty. -/
noncomputable def siteDescs (u : IndelNoise) (b : ForkBranch) (site : ℕ)
    (nu mu lam t : ℝ) (s : Bool) (addr step : ℕ) : List Bool := by
  classical
  exact if hs : ∃ g, ∃ f₀ : ℕ, ∀ f ≥ f₀,
      truncatedSiteDescs u b site nu mu lam t s addr step f = g then
    hs.choose else [s]

/-- Root sequence of length `k`: site `i` takes state `1` (`true`) exactly when its draw on
the root noise slice is below `1/2`, so the root is i.i.d. uniform on `{0, 1}` under
`noiseLaw`. -/
noncomputable def rootSeq (k : ℕ) (u : IndelNoise) : Fin k → Bool :=
  fun i => decide ((u (ForkBranch.root, i.val, 0, 0, 3) : ℝ) < 1 / 2)

/-- Length and zero count of the root sequence. -/
noncomputable def rootCounts (k : ℕ) (u : IndelNoise) : ℕ × ℕ :=
  (k, rootZeroCount k (rootSeq k u))

/-- State deviation of the root sequence. -/
noncomputable def rootDev (k : ℕ) (u : IndelNoise) : ℝ :=
  stateDeviation k (rootZeroCount k (rootSeq k u))

/-- Evolution of a parental sequence along one edge with rates `(ν, μ, λ)` and
length `t`: the `j`-th site evolves independently on noise slice `(b, j)` and
the descendant lists are concatenated in order, so insertions land immediately
to their right. The empty sequence stays empty. -/
noncomputable def evolveEdge (u : IndelNoise) (b : ForkBranch) (nu mu lam t : ℝ)
    (parent : List Bool) : List Bool :=
  (List.range parent.length).flatMap fun j =>
    siteDescs u b j nu mu lam t (parent.getD j false) 0 0

/-- Sequence at the fork parent `u`: the root sequence evolved along the stem
edge. -/
noncomputable def stemSeq (k : ℕ) (u : IndelNoise) (nuU muU lamU tu : ℝ) :
    List Bool :=
  evolveEdge u ForkBranch.stem nuU muU lamU tu (List.ofFn (rootSeq k u))

/-- Sequence at leaf `a`: the `u` sequence evolved along the leaf edge. -/
noncomputable def leafSeqA (k : ℕ) (u : IndelNoise)
    (nuU muU lamU tu nuA muA lamA ta : ℝ) : List Bool :=
  evolveEdge u ForkBranch.leafA nuA muA lamA ta (stemSeq k u nuU muU lamU tu)

/-- Sequence at leaf `b`: the `u` sequence evolved along the leaf edge. -/
noncomputable def leafSeqB (k : ℕ) (u : IndelNoise)
    (nuU muU lamU tu nuB muB lamB tb : ℝ) : List Bool :=
  evolveEdge u ForkBranch.leafB nuB muB lamB tb (stemSeq k u nuU muU lamU tu)

/-- Length and zero count of the sequence at the fork parent `u`. -/
noncomputable def stemCounts (k : ℕ) (nuU muU lamU tu : ℝ) (u : IndelNoise) :
    ℕ × ℕ :=
  let s := stemSeq k u nuU muU lamU tu
  (s.length, List.count false s)

/-- State deviation of the sequence at the fork parent `u`. -/
noncomputable def stemDev (k : ℕ) (nuU muU lamU tu : ℝ) (u : IndelNoise) : ℝ :=
  seqDev (stemSeq k u nuU muU lamU tu)

/-- State deviation of the sequence at leaf `a`. -/
noncomputable def leafDevA (k : ℕ) (nuU muU lamU tu nuA muA lamA ta : ℝ)
    (u : IndelNoise) : ℝ :=
  seqDev (leafSeqA k u nuU muU lamU tu nuA muA lamA ta)

/-- State deviation of the sequence at leaf `b`. -/
noncomputable def leafDevB (k : ℕ) (nuU muU lamU tu nuB muB lamB tb : ℝ)
    (u : IndelNoise) : ℝ :=
  seqDev (leafSeqB k u nuU muU lamU tu nuB muB lamB tb)

/-- Descendant count of one ancestral site of state `s` on an edge with rates
`(ν, μ, λ)` and length `t`, on noise slice `b`: the length of `siteDescs` started from that
one site. -/
noncomputable def singleSiteCount (b : ForkBranch) (nu mu lam t : ℝ) (s : Bool)
    (u : IndelNoise) : ℕ :=
  (siteDescs u b 0 nu mu lam t s 0 0).length

/-- **Expected state-deviation correlation under an indel process.** On the fork
`r → u → (a, b)` of the two-state substitution–insertion–deletion process
(`siteDescs`, per present site, with uniform insertions and an i.i.d. uniform
root), the descendants of one ancestral site satisfy the linear birth–death
moments `E[K] = e^{-(μ-λ)t}` and
`Var[K] = (μ+λ)/(μ-λ) · (e^{-(μ-λ)t} - e^{-2(μ-λ)t})` for `μ ≠ λ`; each edge
satisfies the single-channel law `E[Δ_child | K, Z] = e^{-(2ν+μ)t} Δ_parent`
in test-function form; and the mean of the alignment-free statistic
`D(a,b) = Δ_a Δ_b` is
`e^{-(2ν_a+μ_a)t_a} e^{-(2ν_b+μ_b)t_b} e^{-(μ_u-λ_u)t_u} k/4`. Under a molecular
clock (shared rates, contemporaneous leaves) this is `e^{-(4ν+μ+λ)t} κ` with
`κ = k e^{-(μ-λ)(t_u+t)}/4`, and `-2 log E[κ⁻¹ D(a,b)] = 2βt` with
`β = 4ν+μ+λ`, an additive tree metric. Insertions are per site: each present site gives
birth to a site immediately to its right, and an empty sequence stays empty, as the source
describes after Definition 1.1 and in Remark 1.2. Edge lengths are positive and rates
nonnegative (Definition 1.1 states no range); the single-site moments use a separate edge
`(t₁; ν₁, μ₁, λ₁)` with `μ₁ ≠ λ₁`. Integrability records the finite-moment
hypotheses; the logarithmic identity assumes a nonempty root (`0 < k`).

Sources: Constantinos Daskalakis and Sebastien Roch, "Alignment-free
phylogenetic reconstruction: sample complexity via a branching process
analysis", arXiv:1109.5002 (2011), Section 1.1 (Definitions 1.1 and 1.3–1.5)
and Section 2.2 (Lemmas 2.2–2.4 and the moment formulas preceding them),
https://doi.org/10.48550/arXiv.1109.5002. Published version: The Annals of
Applied Probability 23(2) (2013), 693–721,
https://doi.org/10.1214/12-aap852; locators above refer to the arXiv version. -/
public theorem_wanted expected_deviationCorrelation
    (k : ℕ)
    (tu nuU muU lamU ta nuA muA lamA tb nuB muB lamB : ℝ)
    (t₁ nu₁ mu₁ lam₁ : ℝ)
    (htu : 0 < tu) (hta : 0 < ta) (htb : 0 < tb) (ht₁ : 0 < t₁)
    (hnuU : 0 ≤ nuU) (hmuU : 0 ≤ muU) (hlamU : 0 ≤ lamU)
    (hnuA : 0 ≤ nuA) (hmuA : 0 ≤ muA) (hlamA : 0 ≤ lamA)
    (hnuB : 0 ≤ nuB) (hmuB : 0 ≤ muB) (hlamB : 0 ≤ lamB)
    (hnu₁ : 0 ≤ nu₁) (hmu₁ : 0 ≤ mu₁) (hlam₁ : 0 ≤ lam₁)
    (hne : mu₁ ≠ lam₁)
    (hLenMean : Integrable
      (fun ω => (singleSiteCount ForkBranch.probe nu₁ mu₁ lam₁ t₁ false ω : ℝ))
      noiseLaw)
    (hLenSq : MemLp
      (fun ω => (singleSiteCount ForkBranch.probe nu₁ mu₁ lam₁ t₁ false ω : ℝ))
      2 noiseLaw)
    (hFork : Integrable
      (fun ω => leafDevA k nuU muU lamU tu nuA muA lamA ta ω *
        leafDevB k nuU muU lamU tu nuB muB lamB tb ω) noiseLaw)
    (hForkScaled : Integrable
      (fun ω => (clockScale k muA lamA tu ta)⁻¹ *
        (leafDevA k nuU muU lamU tu nuA muA lamA ta ω *
          leafDevB k nuU muU lamU tu nuB muB lamB tb ω)) noiseLaw) :
    (∫ ω, (singleSiteCount ForkBranch.probe nu₁ mu₁ lam₁ t₁ false ω : ℝ)
      ∂noiseLaw = lengthGrowth mu₁ lam₁ t₁) ∧
    (Var[(fun ω =>
        (singleSiteCount ForkBranch.probe nu₁ mu₁ lam₁ t₁ false ω : ℝ));
        noiseLaw]
      = (mu₁ + lam₁) / (mu₁ - lam₁) *
        (lengthGrowth mu₁ lam₁ t₁ - (lengthGrowth mu₁ lam₁ t₁) ^ 2)) ∧
    (∀ G : ℕ × ℕ → ℝ, Measurable G →
      (∃ C : ℝ, ∀ s, |G s| ≤ C * (1 + |stateDeviation s.1 s.2|)) →
      Integrable
        (fun ω => stemDev k nuU muU lamU tu ω * G (rootCounts k ω)) noiseLaw →
      Integrable
        (fun ω => rootDev k ω * G (rootCounts k ω)) noiseLaw →
      ∫ ω, stemDev k nuU muU lamU tu ω * G (rootCounts k ω) ∂noiseLaw =
        channelDecay nuU muU tu *
          ∫ ω, rootDev k ω * G (rootCounts k ω) ∂noiseLaw) ∧
    (∀ G : ℕ × ℕ → ℝ, Measurable G →
      (∃ C : ℝ, ∀ s, |G s| ≤ C * (1 + |stateDeviation s.1 s.2|)) →
      Integrable
        (fun ω => leafDevA k nuU muU lamU tu nuA muA lamA ta ω *
          G (stemCounts k nuU muU lamU tu ω)) noiseLaw →
      Integrable
        (fun ω => stemDev k nuU muU lamU tu ω *
          G (stemCounts k nuU muU lamU tu ω)) noiseLaw →
      ∫ ω, leafDevA k nuU muU lamU tu nuA muA lamA ta ω *
        G (stemCounts k nuU muU lamU tu ω) ∂noiseLaw =
        channelDecay nuA muA ta * ∫ ω, stemDev k nuU muU lamU tu ω *
          G (stemCounts k nuU muU lamU tu ω) ∂noiseLaw) ∧
    (∀ G : ℕ × ℕ → ℝ, Measurable G →
      (∃ C : ℝ, ∀ s, |G s| ≤ C * (1 + |stateDeviation s.1 s.2|)) →
      Integrable
        (fun ω => leafDevB k nuU muU lamU tu nuB muB lamB tb ω *
          G (stemCounts k nuU muU lamU tu ω)) noiseLaw →
      Integrable
        (fun ω => stemDev k nuU muU lamU tu ω *
          G (stemCounts k nuU muU lamU tu ω)) noiseLaw →
      ∫ ω, leafDevB k nuU muU lamU tu nuB muB lamB tb ω *
        G (stemCounts k nuU muU lamU tu ω) ∂noiseLaw =
        channelDecay nuB muB tb * ∫ ω, stemDev k nuU muU lamU tu ω *
          G (stemCounts k nuU muU lamU tu ω) ∂noiseLaw) ∧
    (∫ ω, corrStatistic
        (leafDevA k nuU muU lamU tu nuA muA lamA ta)
        (leafDevB k nuU muU lamU tu nuB muB lamB tb) ω ∂noiseLaw =
      channelDecay nuA muA ta * channelDecay nuB muB tb *
        lengthGrowth muU lamU tu * (k : ℝ) / 4) ∧
    ((nuA = nuB ∧ nuB = nuU ∧ muA = muB ∧ muB = muU ∧
      lamA = lamB ∧ lamB = lamU ∧ ta = tb) →
      ∫ ω, corrStatistic
        (leafDevA k nuU muU lamU tu nuA muA lamA ta)
        (leafDevB k nuU muU lamU tu nuB muB lamB tb) ω ∂noiseLaw =
        Real.exp (-clockRate nuA muA lamA * ta) *
          clockScale k muA lamA tu ta) ∧
    ((nuA = nuB ∧ nuB = nuU ∧ muA = muB ∧ muB = muU ∧
      lamA = lamB ∧ lamB = lamU ∧ ta = tb) →
      0 < k →
      -2 * Real.log (∫ ω, (clockScale k muA lamA tu ta)⁻¹ *
        (corrStatistic
          (leafDevA k nuU muU lamU tu nuA muA lamA ta)
          (leafDevB k nuU muU lamU tu nuB muB lamB tb) ω) ∂noiseLaw) =
        2 * clockRate nuA muA lamA * ta)

end WantedExt.Biology.IndelStateDeviationCorrelationWanted
