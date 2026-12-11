/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Probability.Kernel.Basic

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WantedExt.Economics.DirectedSearchOnTheJobWithDynamicContractsWanted

structure Data where
  nY : ℕ
  nZ : ℕ
  y : Fin nY → ℝ
  z : Fin nZ → ℝ
  z₀ : Fin nZ
  yMax : ℝ
  zMax : ℝ
  Φy : Fin nY → Fin nY → ℝ
  Φz : Fin nZ → Fin nZ → ℝ
  matchShocks : (n : ℕ) → (Fin n → Fin nZ) → Measure (Fin n → Fin nZ)
  β : ℝ
  υ : ℝ → ℝ
  marginalLo : ℝ
  marginalHi : ℝ
  b : ℝ
  xLo : ℝ
  xHi : ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  qInv : ℝ → ℝ
  pSlope₀ : ℝ
  qSlope₀ : ℝ
  k : ℝ
  δ : ℝ
  lambdaU : ℝ
  lambdaE : ℝ

def promisedInterval (d : Data) : Set ℝ := Icc d.xLo d.xHi

structure Environment (d : Data) : Prop where
  discount : d.β ∈ Ioo 0 1
  utility_smooth : ContDiff ℝ 2 d.υ
  utility_increasing : StrictMono d.υ
  utility_concave : ConcaveOn ℝ univ d.υ
  marginal_bounds : 0 < d.marginalLo ∧ d.marginalLo ≤ d.marginalHi ∧
    ∀ w, d.marginalLo ≤ deriv d.υ w ∧ deriv d.υ w ≤ d.marginalHi
  aggregate_cardinality : 2 ≤ d.nY
  aggregate_order : StrictMono d.y
  match_order : StrictMono d.z
  aggregate_maximum : IsGreatest (range d.y) d.yMax
  match_maximum : IsGreatest (range d.z) d.zMax
  aggregate_probabilities : (∀ i j, d.Φy i j ∈ Icc 0 1) ∧
    ∀ i, ∑ j, d.Φy i j = 1
  match_probabilities : (∀ i j, d.Φz i j ∈ Icc 0 1) ∧
    ∀ i, ∑ j, d.Φz i j = 1
  match_independence : ∀ n zs, d.matchShocks n zs = Measure.pi (fun i =>
    ∑ z', ENNReal.ofReal (d.Φz (zs i) z') • Measure.dirac z')
  unemployment_output : d.b ∈ Ioo 0 (d.yMax + d.zMax)
  promised_bounds : d.xLo < d.xHi ∧
    d.xLo < d.υ d.b / (1 - d.β) ∧
    d.υ (d.yMax + d.zMax) / (1 - d.β) < d.xHi
  worker_matching : ContDiffOn ℝ 2 d.p (Ici 0) ∧
    StrictMonoOn d.p (Ici 0) ∧ StrictConcaveOn ℝ (Ici 0) d.p ∧
    d.p 0 = 0 ∧ HasDerivWithinAt d.p d.pSlope₀ (Ici 0) 0
  vacancy_matching : ContDiffOn ℝ 2 d.q (Ici 0) ∧
    StrictAntiOn d.q (Ici 0) ∧ ConvexOn ℝ (Ici 0) d.q ∧
    d.q 0 = 1 ∧ HasDerivWithinAt d.q d.qSlope₀ (Ici 0) 0 ∧ d.qSlope₀ < 0
  matching_probabilities : ∀ t ∈ Ici (0 : ℝ), d.p t ∈ Icc 0 1 ∧ d.q t ∈ Icc 0 1
  matching_ratio : ∀ t, 0 < t → d.q t = d.p t / t
  matching_inverse : (∀ t ∈ Ici (0 : ℝ), d.qInv (d.q t) = t) ∧
    (∀ a ∈ d.q '' Ici (0 : ℝ), d.qInv a ∈ Ici 0 ∧ d.q (d.qInv a) = a) ∧
    ConcaveOn ℝ (d.q '' Ici (0 : ℝ)) (d.p ∘ d.qInv)
  vacancy_cost : 0 < d.k
  separation : d.δ ∈ Ioo 0 1
  search_opportunities : d.lambdaU ∈ Ioc 0 1 ∧ d.lambdaE ∈ Ioc 0 1

abbrev Employment (d : Data) := ℝ × Fin d.nZ

structure State (d : Data) where
  y : Fin d.nY
  u : ℝ
  g : Measure (Employment d)
  unemployment_range : u ∈ Icc 0 1
  employment_mass : g univ = ENNReal.ofReal (1 - u)
  employment_support : g {e | e.1 ∉ promisedInterval d} = 0

instance stateMeasurableSpace (d : Data) : MeasurableSpace (State d) :=
  MeasurableSpace.comap (fun ψ => (ψ.y, ψ.u, ψ.g)) inferInstance

abbrev FirmState (d : Data) := State d × Fin d.nZ

structure Contract (d : Data) where
  π : Fin 2 → ℝ
  wage : Fin 2 → ℝ
  separation : Fin 2 → FirmState d → ℝ
  continuation : Fin 2 → FirmState d → ℝ

structure Candidate (d : Data) where
  θ : ℝ → State d → ℝ
  R : ℝ → State d → ℝ
  m : ℝ → State d → ℝ
  U : State d → ℝ
  J : ℝ → FirmState d → ℝ
  c : ℝ → FirmState d → Contract d
  transition : Kernel (State d) (State d)

def meeting (d : Data) (a : Candidate d) (V : ℝ) (ψ : State d) : ℝ :=
  d.p (a.θ (a.m V ψ) ψ)

def matchExpectation (d : Data) (a : Candidate d) (s : FirmState d)
    (f : FirmState d → ℝ) : ℝ :=
  ∫ ψ', ∑ z', d.Φz s.2 z' * f (ψ', z') ∂a.transition s.1

def workerContinuation (d : Data) (a : Candidate d) (c : Contract d)
    (i : Fin 2) (s' : FirmState d) : ℝ :=
  c.separation i s' * a.U s'.1 + (1 - c.separation i s') *
    (c.continuation i s' + d.lambdaE * a.R (c.continuation i s') s'.1)

def firmContinuation (d : Data) (a : Candidate d) (c : Contract d)
    (i : Fin 2) (s' : FirmState d) : ℝ :=
  (1 - c.separation i s') * (1 - d.lambdaE * meeting d a (c.continuation i s') s'.1) *
    a.J (c.continuation i s') s'

def promisedUtility (d : Data) (a : Candidate d) (s : FirmState d)
    (c : Contract d) : ℝ :=
  ∑ i, c.π i * (d.υ (c.wage i) +
    d.β * matchExpectation d a s (workerContinuation d a c i))

def contractProfit (d : Data) (a : Candidate d) (s : FirmState d)
    (c : Contract d) : ℝ :=
  ∑ i, c.π i * (d.y s.1.y + d.z s.2 - c.wage i +
    d.β * matchExpectation d a s (firmContinuation d a c i))

structure FeasibleContract (d : Data) (a : Candidate d) (V : ℝ)
    (s : FirmState d) (c : Contract d) : Prop where
  lottery : (∀ i, c.π i ∈ Icc 0 1) ∧ ∑ i, c.π i = 1
  contingent_ranges : ∀ i s', c.separation i s' ∈ Icc d.δ 1 ∧
    c.continuation i s' ∈ promisedInterval d
  contingent_measurability : ∀ i, Measurable (c.separation i) ∧ Measurable (c.continuation i)
  retention_rule : ∀ i s',
    (a.U s'.1 ≤ c.continuation i s' + d.lambdaE * a.R (c.continuation i s') s'.1 →
      c.separation i s' = d.δ) ∧
    (c.continuation i s' + d.lambdaE * a.R (c.continuation i s') s'.1 < a.U s'.1 →
      c.separation i s' = 1)
  integrable_continuations : ∀ i z',
    Integrable (fun ψ' => d.Φz s.2 z' * workerContinuation d a c i (ψ', z'))
      (a.transition s.1) ∧
    Integrable (fun ψ' => d.Φz s.2 z' * firmContinuation d a c i (ψ', z'))
      (a.transition s.1)
  promise_keeping : promisedUtility d a s c = V

structure WorkerConditions (d : Data) (a : Candidate d) : Prop where
  search_policy : ∀ V ψ, a.m V ψ ∈ promisedInterval d ∧
    a.R V ψ = meeting d a V ψ * (a.m V ψ - V) ∧
    IsGreatest ((fun x => d.p (a.θ x ψ) * (x - V)) '' promisedInterval d) (a.R V ψ)
  unemployment_integrability : ∀ ψ,
    Integrable (fun ψ' => a.U ψ' + d.lambdaU * max 0 (a.R (a.U ψ') ψ')) (a.transition ψ)
  unemployment_value : ∀ ψ, a.U ψ = d.υ d.b +
    d.β * ∫ ψ', a.U ψ' + d.lambdaU * max 0 (a.R (a.U ψ') ψ') ∂a.transition ψ

def ContractConditions (d : Data) (a : Candidate d) : Prop :=
  ∀ V ∈ promisedInterval d, ∀ s,
    FeasibleContract d a V s (a.c V s) ∧
    a.J V s = contractProfit d a s (a.c V s) ∧
    IsGreatest {v | ∃ c, FeasibleContract d a V s c ∧ v = contractProfit d a s c} (a.J V s)

def TightnessConditions (d : Data) (a : Candidate d) : Prop :=
  ∀ x ∈ promisedInterval d, ∀ ψ,
    0 ≤ a.θ x ψ ∧ d.q (a.θ x ψ) * a.J x (ψ, d.z₀) ≤ d.k ∧
    a.θ x ψ * (d.k - d.q (a.θ x ψ) * a.J x (ψ, d.z₀)) = 0

def unemployedMeeting (d : Data) (a : Candidate d) (ψ : State d) : ℝ :=
  if 0 ≤ a.R (a.U ψ) ψ then d.lambdaU * meeting d a (a.U ψ) ψ else 0

def employedUnemployment (d : Data) (a : Candidate d) (ψ ψ' : State d)
    (e : Employment d) : ℝ :=
  ∑ z', d.Φz e.2 z' * ∑ i, (a.c e.1 (ψ, e.2)).π i *
    (a.c e.1 (ψ, e.2)).separation i (ψ', z')

def employedLaw (d : Data) (a : Candidate d) (ψ ψ' : State d)
    (e : Employment d) : Measure (Employment d) :=
  ∑ z', ∑ i,
    let c := a.c e.1 (ψ, e.2)
    let V' := c.continuation i (ψ', z')
    let retained := d.Φz e.2 z' * c.π i * (1 - c.separation i (ψ', z'))
    let switching := d.lambdaE * meeting d a V' ψ'
    ENNReal.ofReal (retained * (1 - switching)) • Measure.dirac (V', z') +
      ENNReal.ofReal (retained * switching) • Measure.dirac (a.m V' ψ', d.z₀)

def populationUnemployment (d : Data) (a : Candidate d) (ψ ψ' : State d) : ℝ :=
  ψ.u * (1 - unemployedMeeting d a ψ') + ∫ e, employedUnemployment d a ψ ψ' e ∂ψ.g

def populationEmployment (d : Data) (a : Candidate d) (ψ ψ' : State d) :
    Measure (Employment d) :=
  ENNReal.ofReal (ψ.u * unemployedMeeting d a ψ') •
    Measure.dirac (a.m (a.U ψ') ψ', d.z₀) + ψ.g.bind (employedLaw d a ψ ψ')

structure TransitionConditions (d : Data) (a : Candidate d) : Prop where
  markov : IsMarkovKernel a.transition
  aggregate_shocks : ∀ ψ j, a.transition ψ {ψ' | ψ'.y = j} = ENNReal.ofReal (d.Φy ψ.y j)
  flow_measurability : ∀ ψ ψ', Measurable (employedLaw d a ψ ψ')
  flow_integrability : ∀ ψ ψ', Integrable (employedUnemployment d a ψ ψ') ψ.g
  population_consistency : ∀ ψ, ∀ᵐ ψ' ∂a.transition ψ,
    ψ'.u = populationUnemployment d a ψ ψ' ∧ ψ'.g = populationEmployment d a ψ ψ'

structure PolicyMeasurability (d : Data) (a : Candidate d) : Prop where
  tightness : Measurable (fun t : ℝ × State d => a.θ t.1 t.2)
  search_return : Measurable (fun t : ℝ × State d => a.R t.1 t.2)
  search_policy : Measurable (fun t : ℝ × State d => a.m t.1 t.2)
  unemployment : Measurable a.U
  firm_value : Measurable (fun t : ℝ × FirmState d => a.J t.1 t.2)
  lottery : ∀ i, Measurable (fun t : ℝ × FirmState d => (a.c t.1 t.2).π i)
  wage : ∀ i, Measurable (fun t : ℝ × FirmState d => (a.c t.1 t.2).wage i)
  separation : ∀ i, Measurable (fun t : (ℝ × FirmState d) × FirmState d =>
    (a.c t.1.1 t.1.2).separation i t.2)
  continuation : ∀ i, Measurable (fun t : (ℝ × FirmState d) × FirmState d =>
    (a.c t.1.1 t.1.2).continuation i t.2)

def RecursiveConditions (d : Data) (a : Candidate d) : Prop :=
  PolicyMeasurability d a ∧ TightnessConditions d a ∧ WorkerConditions d a ∧
    ContractConditions d a ∧ TransitionConditions d a

structure BlockConditions (d : Data) (a : Candidate d) : Prop where
  tightness : ∀ x ∈ promisedInterval d, ∀ ψ ψ', ψ.y = ψ'.y → a.θ x ψ = a.θ x ψ'
  search_return : ∀ V ψ ψ', ψ.y = ψ'.y → a.R V ψ = a.R V ψ'
  search_policy : ∀ V ψ ψ', ψ.y = ψ'.y → a.m V ψ = a.m V ψ'
  unemployment : ∀ ψ ψ', ψ.y = ψ'.y → a.U ψ = a.U ψ'
  firm_value : ∀ V ∈ promisedInterval d, ∀ ψ ψ' z,
    ψ.y = ψ'.y → a.J V (ψ, z) = a.J V (ψ', z)
  current_contract : ∀ V ∈ promisedInterval d, ∀ ψ ψ' z,
    ψ.y = ψ'.y → a.c V (ψ, z) = a.c V (ψ', z)
  future_contract : ∀ V ∈ promisedInterval d, ∀ s i ψ ψ' z,
    ψ.y = ψ'.y →
      (a.c V s).separation i (ψ, z) = (a.c V s).separation i (ψ', z) ∧
      (a.c V s).continuation i (ψ, z) = (a.c V s).continuation i (ψ', z)

def FirmValueConditions (d : Data) (BHi BLo JLo JHi : ℝ)
    (J : ℝ → Fin d.nY → Fin d.nZ → ℝ) : Prop :=
  (∀ y z, ∀ V₁ ∈ promisedInterval d, ∀ V₂ ∈ promisedInterval d, V₁ ≤ V₂ →
    -BHi * (V₂ - V₁) ≤ J V₂ y z - J V₁ y z ∧
      J V₂ y z - J V₁ y z ≤ -BLo * (V₂ - V₁)) ∧
  (∀ V ∈ promisedInterval d, ∀ y z, JLo ≤ J V y z ∧ J V y z ≤ JHi) ∧
  ∀ y z, ConcaveOn ℝ (promisedInterval d) (fun V => J V y z)

structure Model (d : Data) where
  recursiveEquilibrium : Candidate d → Prop
  blockRecursiveEquilibrium : Candidate d → Prop
  firmValues : ℝ → ℝ → ℝ → ℝ → Set (ℝ → Fin d.nY → Fin d.nZ → ℝ)

/-- **Directed search on the job with dynamic contracts.**

For `d` satisfying `Environment d`, the wanted object is the model interface `M` with
`M.recursiveEquilibrium a ↔ RecursiveConditions d a`,
`M.blockRecursiveEquilibrium a ↔ RecursiveConditions d a ∧ BlockConditions d a`, and
`J ∈ M.firmValues BHi BLo JLo JHi ↔ FirmValueConditions d BHi BLo JLo JHi J`
for `0 < BLo ≤ BHi` and `JLo ≤ JHi`. These specify definitions, not an equilibrium inhabitant.

Time is discrete and both agents discount by `β ∈ (0,1)`. Utility is C², strictly
increasing and concave on ℝ, with `0 < marginalLo ≤ υ' ≤ marginalHi`. Productivity
sets are finite and strictly ordered, with at least two aggregate values and a specified
initial match component `z₀`. Each shock matrix has nonnegative rows summing to one;
every finite family's conditional match-shock law is the product of its individual laws.
Matches produce `y+z`; unemployment produces and consumes `0 < b < yMax+zMax`.
The promised interval `X=[xLo,xHi]` contains the unemployment and maximum-output
perpetuity benchmarks strictly between its endpoints. Tightness is nonnegative;
matching probabilities `p,q` lie in `[0,1]` on `[0,∞)`, have the stated C² regularity,
strict monotonicity and curvature, `p(0)=0`, `q(0)=1`, finite right derivatives with
`q'(0)<0`, and `q(t)=p(t)/t` for `t>0`. The inverse is on `q([0,∞))`, and
`p ∘ qInv` is concave there. Vacancy cost is positive; `δ ∈ (0,1)` and `lambdaU,lambdaE ∈ (0,1]`.

The unit population state is `(y,u,g)`, with `u∈[0,1]`, employment mass `1-u`, and
`g` supported on `X × Z`; its sigma algebra is induced by these coordinates, using
the evaluation sigma algebra on measures. Policies are measurable and each displayed
expectation is integrable. Search maximizes `p(θ(x,ψ))(x-V)` over `x∈X`, with an
attaining selector `m`, and `U=υ(b)+β E[U+lambdaU max{0,R(U,ψ)}]`.

Each contract has exactly two branches, probabilities in `[0,1]` summing to one,
real wages, measurable contingent separations in `[δ,1]` and continuations in `X`.
Separation equals `δ` if `U≤Vhat+lambdaE R(Vhat,ψ)`, and equals one otherwise.
Promise keeping is `Σ π[υ(w)+β E[d U+(1-d)(Vhat+lambdaE R(Vhat,ψ))]]=V`.
Firm profit is `Σ π[y+z-w+β E[(1-d)(1-lambdaE p(θ(m(Vhat,ψ),ψ)))J(Vhat,s)]]`;
`c` attains its maximum over feasible contracts and `J` equals that maximum.
Joint continuation expectations use the aggregate kernel and the independent match
shock matrix. Free entry requires `k≥q(θ)J(x,ψ,z₀)` and
`θ(k-q(θ)J(x,ψ,z₀))=0` on `X`.

The transition has the prescribed aggregate-shock marginal and satisfies simultaneous
population consistency at its realized successor state `ψ′`. Only the previously unemployed
mass searches with probability `lambdaU` at `ψ′`, accepting the selected submarket when its
return is nonnegative, including zero. Separated workers enter unemployment directly,
without searching that period, and receive `U(ψ′)`. Retained workers switch with probability
`lambdaE p(θ(m(Vhat,ψ′),ψ′))`, including at a zero search return; otherwise they keep
`(Vhat,zhat)`. New matches have component `z₀`. The population mixture is measurable and
its unemployment flow is integrable. This specifies the population accounting and
aggregate timing convention.

Real-domain functions represent extensions of functions on `X`; restrictions on
`θ,J,c` and the separate firm-value class concern `X`. Block recursion makes
`θ,J,c` on `X`, `R,m` for every real `V`, and `U` depend on
the aggregate state only through `y`; contingent contract functions also ignore the
successor state's population coordinates. Separately, the firm-value class has
`-BHi(V₂-V₁)≤J(V₂,y,z)-J(V₁,y,z)≤-BLo(V₂-V₁)` for `V₁≤V₂` in `X`,
`JLo≤J≤JHi`, and concavity in `V` on `X`. No class-membership condition is imposed
on the recursive-equilibrium value function.

Source: G. Menzio and S. Shi, "Block recursive equilibria for stochastic models of
search on the job", Journal of Economic Theory 145(4):1453–1494 (2010),
https://doi.org/10.1016/j.jet.2009.10.016, Sections 2–3, equations (2.1)–(2.3) and
(2.7), Definitions 3.1–3.2 and conditions (J1)–(J3); typeset accepted article. -/
def_wanted DirectedSearchOnTheJobWithDynamicContracts (d : Data) (_h : Environment d) :
  {M : Model d //
    (∀ a, M.recursiveEquilibrium a ↔ RecursiveConditions d a) ∧
    (∀ a, M.blockRecursiveEquilibrium a ↔ RecursiveConditions d a ∧ BlockConditions d a) ∧
    ∀ BHi BLo JLo JHi, 0 < BLo → BLo ≤ BHi → JLo ≤ JHi →
      ∀ J, J ∈ M.firmValues BHi BLo JLo JHi ↔ FirmValueConditions d BHi BLo JLo JHi J}

end WantedExt.Economics.DirectedSearchOnTheJobWithDynamicContractsWanted
