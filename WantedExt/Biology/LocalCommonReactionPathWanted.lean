/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators Topology

/-- Càdlàg paths in `ℝ^d` on the nonnegative half-line. -/
structure ReactionPath (d : ℕ) where
  /-- The path as a function of time. -/
  toFun : ℝ≥0 → Fin d → ℝ
  /-- Right continuity and existence of left limits. -/
  cadlag : IsCadlag toFun

instance (d : ℕ) : CoeFun (ReactionPath d) (fun _ => ℝ≥0 → Fin d → ℝ) :=
  ⟨ReactionPath.toFun⟩

/-- The standard sequential criterion for infinite-horizon J1 convergence: on every
positive compact horizon where the limit is continuous, increasing time changes converge
uniformly to the identity and the time-changed paths converge uniformly to the limit.
See Billingsley, *Convergence of Probability Measures*, second edition, §§12 and 16. -/
def J1Converges (d : ℕ) (u : ℕ → ReactionPath d) (x : ReactionPath d) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ContinuousAt x.toFun T →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ γ : Icc (0 : ℝ≥0) T ≃o Icc (0 : ℝ≥0) T,
        (∀ t, |((γ t : ℝ≥0) : ℝ) - ((t : ℝ≥0) : ℝ)| < ε) ∧
        (∀ t, dist (u n (γ t)) (x t) < ε)

/-- The J1 topology specified by its sequentially open sets. The usual Skorokhod
topology is metrizable, so its open sets are determined by the sequential criterion
`J1Converges`. A single time change acts on all spatial coordinates of a vector path. -/
instance (d : ℕ) : TopologicalSpace (ReactionPath d) :=
  TopologicalSpace.generateFrom {U | ∀ u x, J1Converges d u x → x ∈ U →
    ∀ᶠ n in atTop, u n ∈ U}

instance (d : ℕ) : MeasurableSpace (ReactionPath d) := borel _

instance (d : ℕ) : BorelSpace (ReactionPath d) := ⟨rfl⟩

/-- A partition starts at zero, is strictly increasing, and covers the entire half-line. -/
def IsPartition (s : ℕ → ℝ≥0) : Prop :=
  s 0 = 0 ∧ StrictMono s ∧ Tendsto s atTop atTop

/-- The supremum of all partition interval lengths, allowing an infinite mesh. -/
noncomputable def partitionMesh (s : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ⨆ m, ((s (m + 1) - s m : ℝ≥0) : ℝ≥0∞)

/-- Integrated nonnegative intensity between two physical times $s$ and $t$, the integral of
the intensity over $(s, t]$. The value is $0$ when $t \le s$, and also when the intensity is not
integrable on $(s, t]$. -/
noncomputable def intensityClock (a : ℝ≥0 → ℝ≥0) (s t : ℝ≥0) : ℝ≥0 :=
  (∫ v in Ioc (s : ℝ) (t : ℝ), (a v.toNNReal : ℝ)).toNNReal

/-- Finite integrated intensities on every bounded interval, almost surely: each integrated
intensity is a finite Lebesgue integral. Remark: for the Poisson time-change representation this
is non-explosion of the reaction counts. -/
def HasFiniteClocks {Ω : Type*} [MeasurableSpace Ω] (d R : ℕ) (P : Measure Ω)
    (rate : Fin R → (Fin d → ℝ) → ℝ≥0) (X : Ω → ReactionPath d) : Prop :=
  ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ k,
    IntegrableOn (fun v : ℝ => (rate k (X ω v.toNNReal) : ℝ)) (Icc 0 (T : ℝ))

/-- Independent unit-rate Poisson drivers as entire random processes, with càdlàg
counting paths: beyond the Poisson-process laws, every path is right-continuous with left
limits. -/
def IsUnitPoissonFamily {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ι → ℝ≥0 → Ω → ℕ) : Prop :=
  (∀ i, IsPoissonProcess (Y i) 1 P) ∧
  (∀ i, ∀ᵐ ω ∂P, IsCadlag (fun t => Y i t ω)) ∧
  iIndepFun (fun i ω => fun t => Y i t ω) P

/-- The rates of the split coupling for reaction $k$ at the state $x$ of $X$ and the state $z$
of $Z$, with intensities $\lambda_k$ and $\lambda'_k$: the common rate
$r_{0k}(x, z) = \min(\lambda_k(x), \lambda'_k(z))$ and the residual rates
$r_{1k}(x, z) = \lambda_k(x) - r_{0k}(x, z)$ of $X$ and
$r_{2k}(x, z) = \lambda'_k(z) - r_{0k}(x, z)$ of $Z$. -/
def splitRate (d R : ℕ) (rate rate' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (i : Fin 3) (k : Fin R) (x z : Fin d → ℝ) : ℝ≥0 :=
  let common := min (rate k x) (rate' k z)
  if i = 0 then common else if i = 1 then rate k x - common else rate' k z - common

/-- A split coupling of two reaction networks with reaction vectors $\zeta_k$ and intensities
$\lambda_k$ and $\lambda'_k$: the processes $X$ and $Z$ start at a common random initial state
$x_0$ in $\mathbb Z^d$, independent of three families $Y_{0k}$, $Y_{1k}$ and $Y_{2k}$ of
independent unit-rate Poisson processes with càdlàg paths, and almost surely, for every $t \ge 0$,

$$
X(t) = x_0 + \sum_k \Big[Y_{0k}\Big(\int_0^t r_{0k}(X(v), Z(v))\,dv\Big)
  + Y_{1k}\Big(\int_0^t r_{1k}(X(v), Z(v))\,dv\Big)\Big] \zeta_k,
$$

$$
Z(t) = x_0 + \sum_k \Big[Y_{0k}\Big(\int_0^t r_{0k}(X(v), Z(v))\,dv\Big)
  + Y_{2k}\Big(\int_0^t r_{2k}(X(v), Z(v))\,dv\Big)\Big] \zeta_k,
$$

where the $r_{ik}$ are the split rates. The shared family $Y_{0k}$ drives the common
reactions, and $Y_{1k}$ and $Y_{2k}$ drive the residual reactions of $X$ and $Z$. The
integrated intensities of $X$ and $Z$ are almost surely finite on every bounded interval, and
$x_0$, $X$ and $Z$ are measurable. -/
def IsSplitCoupling {Ω : Type*} [MeasurableSpace Ω] (d R : ℕ) (P : Measure Ω)
    (x₀ : Ω → Fin d → ℤ) (ζ : Fin R → Fin d → ℤ)
    (rate rate' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (X Z : Ω → ReactionPath d) (Y : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ) : Prop :=
  Measurable x₀ ∧ Measurable X ∧ Measurable Z ∧ IsUnitPoissonFamily P Y ∧
  IndepFun x₀ (fun ω => fun i t => Y i t ω) P ∧
  HasFiniteClocks d R P rate X ∧ HasFiniteClocks d R P rate' Z ∧
  (∀ᵐ ω ∂P, ∀ t, ∀ j,
    X ω t j = (x₀ ω j : ℝ) + ∑ k,
      ((Y (0, k) (intensityClock
          (fun v => splitRate d R rate rate' 0 k (X ω v) (Z ω v)) 0 t) ω +
        Y (1, k) (intensityClock
          (fun v => splitRate d R rate rate' 1 k (X ω v) (Z ω v)) 0 t) ω : ℕ) : ℝ) * ζ k j ∧
    Z ω t j = (x₀ ω j : ℝ) + ∑ k,
      ((Y (0, k) (intensityClock
          (fun v => splitRate d R rate rate' 0 k (X ω v) (Z ω v)) 0 t) ω +
        Y (2, k) (intensityClock
          (fun v => splitRate d R rate rate' 2 k (X ω v) (Z ω v)) 0 t) ω : ℕ) : ℝ) * ζ k j)

/-- A local common-reaction-path coupling at the times $s_0, s_1, \dots$ of two reaction
networks with reaction vectors $\zeta_k$ and intensities $\lambda_k$ and $\lambda'_k$: the
processes $X$ and $Z$ start at a common random initial state $x_0$ in $\mathbb Z^d$, independent
of a family $Y_{km}$ of independent unit-rate Poisson processes with càdlàg paths, one for each
reaction $k$ and interval $m$, and almost surely $X(0) = Z(0) = x_0$ and, for every $m$ and every
$t \in [s_m, s_{m+1}]$,

$$
X(t) = X(s_m) + \sum_k Y_{km}\Big(\int_{s_m}^t \lambda_k(X(v))\,dv\Big) \zeta_k,
$$

$$
Z(t) = Z(s_m) + \sum_k Y_{km}\Big(\int_{s_m}^t \lambda'_k(Z(v))\,dv\Big) \zeta_k.
$$

So each interval uses a fresh driver for each reaction, shared by $X$ and $Z$, with both internal
clocks restarted at its left endpoint; the equations include the right endpoint to identify the
next initial state. The integrated intensities of $X$ and $Z$ are almost surely finite on every
bounded interval, and $x_0$, $X$ and $Z$ are measurable. -/
def IsLocalCRPCoupling {Ω : Type*} [MeasurableSpace Ω] (d R : ℕ) (P : Measure Ω)
    (x₀ : Ω → Fin d → ℤ) (ζ : Fin R → Fin d → ℤ)
    (rate rate' : Fin R → (Fin d → ℝ) → ℝ≥0) (s : ℕ → ℝ≥0)
    (X Z : Ω → ReactionPath d) (Y : Fin R × ℕ → ℝ≥0 → Ω → ℕ) : Prop :=
  Measurable x₀ ∧ Measurable X ∧ Measurable Z ∧ IsUnitPoissonFamily P Y ∧
  IndepFun x₀ (fun ω => fun i t => Y i t ω) P ∧
  HasFiniteClocks d R P rate X ∧ HasFiniteClocks d R P rate' Z ∧
  (∀ᵐ ω ∂P, (∀ j, X ω 0 j = (x₀ ω j : ℝ) ∧ Z ω 0 j = (x₀ ω j : ℝ)) ∧
    ∀ m, ∀ t ∈ Icc (s m) (s (m + 1)), ∀ j,
      X ω t j = X ω (s m) j + ∑ k,
        (Y (k, m) (intensityClock (fun v => rate k (X ω v)) (s m) t) ω : ℝ) * ζ k j ∧
      Z ω t j = Z ω (s m) j + ∑ k,
        (Y (k, m) (intensityClock (fun v => rate' k (Z ω v)) (s m) t) ω : ℝ) * ζ k j)

/-- Local common-reaction-path couplings converge weakly to the split coupling as the
partition mesh tends to zero, in the product J1 Skorokhod topology on
`D_{ℝ^d}[0,∞) × D_{ℝ^d}[0,∞)`. This is convergence of the joint laws of whole paths,
tested against every bounded continuous real function on that product.

The source assumes a nonempty finite reaction family, non-explosive càdlàg processes,
and measurable nonnegative rates.
Here non-explosion is expressed by finite integrated reaction clocks; the path-valued
random variables are Borel measurable. The two components share an integer-valued initial
state, with common law `μ₀` across the couplings, independent of their Poisson drivers.
Reaction vectors are integer valued and rates are defined measurably on `ℝ^d`, as in the
source's Theorem 4.9, so the equations describe the network on `ℤ^d`. No dependence between
the two probability spaces is imposed.

David F. Anderson and Masanori Koyama, "An asymptotic relationship between coupling methods
for stochastically modeled population processes", arXiv:1403.3127 (2014), Sections 3–4,
Theorem 4.8 (the split rates are the corresponding instance of Theorem 4.9),
https://doi.org/10.48550/arXiv.1403.3127. -/
public theorem_wanted localCRP_tendsto_splitCoupling
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (d R : ℕ) (hR : 0 < R) (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (μ₀ : Measure (Fin d → ℤ)) (x₀ : Ω → Fin d → ℤ) (x₀' : Ω' → Fin d → ℤ)
    (hx₀ : HasLaw x₀ μ₀ P) (hx₀' : HasLaw x₀' μ₀ P')
    (ζ : Fin R → Fin d → ℤ) (rate rate' : Fin R → (Fin d → ℝ) → ℝ≥0)
    (hrate : ∀ k, Measurable (rate k)) (hrate' : ∀ k, Measurable (rate' k))
    (s : ℕ → ℕ → ℝ≥0) (hs : ∀ n, IsPartition (s n))
    (hmesh : Tendsto (fun n => partitionMesh (s n)) atTop (𝓝 0))
    (Xsc Zsc : Ω → ReactionPath d) (Xcrp Zcrp : ℕ → Ω' → ReactionPath d)
    (Ysc : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ)
    (Ycrp : ℕ → Fin R × ℕ → ℝ≥0 → Ω' → ℕ)
    (hsc : IsSplitCoupling d R P x₀ ζ rate rate' Xsc Zsc Ysc)
    (hcrp : ∀ n, IsLocalCRPCoupling d R P' x₀' ζ rate rate' (s n) (Xcrp n) (Zcrp n) (Ycrp n)) :
    ∀ f : ReactionPath d × ReactionPath d → ℝ,
      Continuous f → (∃ C : ℝ, ∀ p, |f p| ≤ C) →
      Tendsto (fun n => ∫ ω, f (Xcrp n ω, Zcrp n ω) ∂P') atTop
        (𝓝 (∫ ω, f (Xsc ω, Zsc ω) ∂P))

end WantedExt.Biology.LocalCommonReactionPathWanted
