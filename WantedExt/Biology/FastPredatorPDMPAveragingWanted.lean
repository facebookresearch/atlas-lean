/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.FastPredatorPDMPAveraging
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

/-!
# Joint averaging of the prey path and the predator occupation measure

Two independent exponential clocks implement the competing birth and death hazards. The
scale-zero clock construction uses the equilibrium density, hence the rates of (24).
Prey indices are shifted by one as in the proved model.
-/

@[expose] public section

namespace FastPredator

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-- The noise law is an independent sequence of pairs of independent unit exponential
variables: one integrated-hazard threshold for births and one for deaths at each jump.

Sources: M. Costa, arXiv:1503.02492v5, (2), (9), (22)–(25); competing-clock representation
of the stated jump intensities. -/
noncomputable def clockLaw : ProbabilityMeasure (ℕ → ℝ × ℝ) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact ⟨Measure.infinitePi (fun _ : ℕ => (expMeasure 1).prod (expMeasure 1)), inferInstance⟩

/-- For demographic parameters `p`, a current jump record `(t,k,h)` and two exponential
thresholds, advance by the birth waiting time unless `k>0` and the cumulative death hazard
crosses first. In that case use the first crossing time. The chosen direction changes the
prey count by one; the new density is the frozen flow at that holding time. Used at scales
`0<ε≤1` and with the separate equilibrium convention at zero.

Sources: M. Costa, arXiv:1503.02492v5, (2), (18)–(19), (24); competing-clock construction. -/
noncomputable def nextJump (p : Parameters) (ε : ℝ) (z : ℝ × ℕ × ℝ) (e : ℝ × ℝ) :
    ℝ × ℕ × ℝ :=
  let (t, k, h) := z
  let H := p.predator ε k h
  let birthTime := e.1 / p.birth k
  let hazard := fun u : ℝ => ∫ s in (0 : ℝ)..u, p.death k (H s)
  if k ≠ 0 ∧ e.2 < hazard birthTime then
    let u := sInf {s : ℝ | 0 ≤ s ∧ e.2 ≤ hazard s}
    (t + u, k - 1, H u)
  else (t + birthTime, k + 1, H birthTime)

/-- Record `(time, prey index, density at the end of the previous holding interval)` at jump
number `j`, starting at time zero from `(k,h)` (`k+1` prey). For demographic parameters `p`,
`0 < ε ≤ 1` and nonnegative density, the birth wait is the birth threshold divided by
`b(k+1)`; a death occurs first if its integrated hazard along the frozen logistic flow reaches
its independent threshold earlier. No death occurs at `k=0`. At scale zero the between-jump
density is instead `h*`. Ties go to birth; under `clockLaw` they have probability zero.

Sources: M. Costa, arXiv:1503.02492v5, (2), (4), (18)–(19), (24). -/
noncomputable def Parameters.jumpRecord (p : Parameters) (ε : ℝ) (z : ℕ × ℝ)
    (e : ℕ → ℝ × ℝ) : ℕ → ℝ × ℕ × ℝ
  | 0 => (0, z)
  | j + 1 => nextJump p ε (p.jumpRecord ε z e j) (e j)

/-- For a sequence of jump records `J` and time `t`, take the natural supremum of the
indices whose time is at most `t`. For nonexplosive, strictly increasing times starting at
zero and `t ≥ 0`, this is the last jump index; empty or unbounded sets give zero.

Sources: M. Costa, arXiv:1503.02492v5, §2.3 and the jump-interval decomposition in Thm. 4.2. -/
noncomputable def currentIndex (J : ℕ → ℝ × ℕ × ℝ) (t : ℝ) : ℕ :=
  sSup {j | (J j).1 ≤ t}

/-- With demographic parameters `p`, a nonnegative starting density, jump thresholds `e`
and time `t ≥ 0`, select the last jump by `t` and evolve its density for the elapsed time.
Return the prey *index* and the resulting density. For `0 < ε ≤ 1` this is the accelerated
community; for `ε = 0` its second coordinate is the equilibrium at the current prey count,
including immediately after each jump. The natural supremum totalizes explosive clock inputs;
nonexplosive trajectories have a last jump on every bounded interval.

Sources: M. Costa, arXiv:1503.02492v5, (2)–(5), (18)–(19), Thm. 4.2 and Cor. 4.5. -/
noncomputable def Parameters.communityAt (p : Parameters) (ε t : ℝ)
    (ω : (ℕ × ℝ) × (ℕ → ℝ × ℝ)) : ℕ × ℝ :=
  let J := p.jumpRecord ε ω.1 ω.2
  let (s, k, h) := J (currentIndex J t)
  (k, p.predator ε k h (t - s))

/-- A finite-jump prey path is recorded by its number `m` of jumps, its `m+1` successive
prey counts and its `m` jump times. Pair this record with a finite time-density measure,
equipped with the weak topology. The disjoint-union topology fixes the visited states and
number of jumps locally and varies the ordered interior jump times continuously: these are
coordinates for the discrete-state Skorokhod topology away from terminal-time jumps.

Sources: M. Costa, arXiv:1503.02492v5, §4.1, (22), Thm. 4.2; finite-jump coordinates. -/
abbrev Observation :=
  (Σ m : ℕ, (Fin (m + 1) → ℕ) × (Fin m → ℝ)) × FiniteMeasure (ℝ × ℝ)

/-- For `T > 0`, demographic parameters `p`, scale `0 < ε ≤ 1`, initial prey index and
nonnegative density, and nonexplosive clock inputs, record the successive actual prey counts
and jump times through `T`, jointly with the image of Lebesgue measure on `[0,T]` under
`t ↦ (t,H(t))`. At scale zero this image is `dt δ_{h*_{N(t)}}`. The same formulas totalize
other inputs. A jump at the fixed endpoint has probability zero under the model.

Sources: M. Costa, arXiv:1503.02492v5, (22), Thm. 4.2. -/
noncomputable def Parameters.observation (p : Parameters) (ε T : ℝ)
    (ω : (ℕ × ℝ) × (ℕ → ℝ × ℝ)) : Observation :=
  let J := p.jumpRecord ε ω.1 ω.2
  let m := currentIndex J T
  let time : FiniteMeasure ℝ := ⟨volume.restrict (Icc 0 T), inferInstance⟩
  (⟨m, (fun i => (J i.val).2.1 + 1), fun i => (J (i.val + 1)).1⟩,
    time.map (fun t => (t, (p.communityAt ε t ω).2)))

/-- Assume the demographic parameters of §2.1, `rB>D`, `T>0`, and initial probability laws
`ν ε` supported at densities at least `h*₁` for `0<ε≤1`. Suppose these laws converge weakly
to `ν₀` as `ε→0` in that interval and both initial fourth moments (actual prey count and
predator density) are uniformly bounded there. Then the joint observations are measurable
up to null sets and converge in law to the scale-zero observation starting from `ν₀`.
Weak convergence is tested against every bounded continuous function of the *pair*, not just
its marginals. The prey jumps at rates `bn` and `n(d+cn+Bh*ₙ) 𝟙_{n≥2}`; the limiting
occupation measure puts mass `dt` at `(t,h*_{N(t)})`, not at one time-independent density.
The initial state is independent of the jump thresholds under each product law.

Sources: M. Costa, “A piecewise deterministic model for a prey-predator community”, Ann. Appl.
Probab. 26 (2016), 3491–3530, doi:10.1214/16-AAP1182; arXiv:1503.02492v5, Thm. 4.2,
assumptions (20), (23), conclusion (24) and the joint occupation limit. -/
theorem_wanted joint_averaging (p : Parameters) (hp : p.D < p.r * p.B) (T : ℝ) (hT : 0 < T)
    (ν : ℝ → ProbabilityMeasure (ℕ × ℝ)) (ν₀ : ProbabilityMeasure (ℕ × ℝ))
    (hsupp : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ᵐ z ∂(ν ε : Measure (ℕ × ℝ)), p.equilibrium 0 ≤ z.2)
    (hinit : Tendsto ν (𝓝[Ioc 0 1] 0) (𝓝 ν₀))
    (hmom : ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      (∫⁻ z, ENNReal.ofReal ((z.1 + 1 : ℝ) ^ 4) ∂(ν ε : Measure (ℕ × ℝ))) ≤ K ∧
      (∫⁻ z, ENNReal.ofReal (z.2 ^ 4) ∂(ν ε : Measure (ℕ × ℝ))) ≤ K) :
    let law := fun ρ : ProbabilityMeasure (ℕ × ℝ) => ρ.toMeasure.prod clockLaw.toMeasure
    (∀ ε ∈ Ioc (0 : ℝ) 1, AEMeasurable (p.observation ε T) (law (ν ε))) ∧
      AEMeasurable (p.observation 0 T) (law ν₀) ∧
      ∀ F : BoundedContinuousFunction Observation ℝ,
        Tendsto (fun ε => ∫ ω, F (p.observation ε T ω) ∂law (ν ε)) (𝓝[Ioc 0 1] 0)
          (𝓝 (∫ ω, F (p.observation 0 T ω) ∂law ν₀))

/-- For demographic parameters `p` with `rB>D`, the averaged chain has finite mean time
from any prey count back to that count after at least one jump (an absent return has time
infinity). The averaged community has a unique stationary probability law, where stationarity
means its law is unchanged at every positive time. This law places the normalized weight of
`k+1` prey at the pair consisting of index `k` and the corresponding predator equilibrium.
Its prey marginal therefore has the same masses without the predator coordinate.

Sources: M. Costa, arXiv:1503.02492v5, Prop. 4.4 and Cor. 4.5, (33)–(34). -/
theorem_wanted averaged_stationary_law (p : Parameters) (hp : p.D < p.r * p.B) :
    (∀ k : ℕ, (∫⁻ e, (⨅ j : ℕ,
      let z := p.jumpRecord 0 (k, p.equilibrium k) e (j + 1)
      if z.2.1 = k then ENNReal.ofReal z.1 else ⊤) ∂clockLaw.toMeasure) < ⊤) ∧
    ∃ π : ProbabilityMeasure (ℕ × ℝ),
      π.toMeasure = Measure.sum (fun k : ℕ => ENNReal.ofReal (p.weight k / ∑' i, p.weight i) •
        Measure.dirac (k, p.equilibrium k)) ∧
      ∀ ρ : ProbabilityMeasure (ℕ × ℝ),
        (∀ t : ℝ, 0 < t → Measure.map (p.communityAt 0 t)
          (ρ.toMeasure.prod clockLaw.toMeasure) = ρ.toMeasure) ↔ ρ = π

end FastPredator
