/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Invasion threshold of cooperative parasites on random geometric graphs

Hosts sit at the points of a Poisson process of intensity `N` on `[0,1]^n`; two
hosts are linked when their max-norm distance is at most `r_N = ½N^((β-1)/n)`
for `β ∈ (0,1)`, so an interior host has about `d_N = (2r_N)^n N = N^β`
neighbours. The host nearest the centre is infected in generation `0`. In each
generation every parasite moves along a uniformly chosen edge to a neighbouring
host. A host attacked by at least two parasites is infected, dies and releases
`v_N` new parasites; a host attacked by a single parasite survives and kills the
parasite; parasites arriving at empty vertices die. `Ī_g` counts the hosts
infected up to generation `g`, and `E_u` is the event that some `Ī_g` reaches a
fraction `u ∈ (0,1]` of all hosts.

A discrete-time branching process with cooperation (DBPC) has
`Z_g = Σ_{i≤Z_{g-1}} X_{g,i} + Σ_{j<i≤Z_{g-1}} Y_{g,i,j}` with i.i.d. offspring
`X ~ L_o` and pairwise cooperation offspring `Y ~ L_c`; `π(a) > 0` is the
survival probability, for `a > 0`, from a single individual, of the one with
`L_o = Poi(a²/2)` and `L_c = Poi(a²)`.

The theorem below is the paper's main result: if `v_N = o(√d_N)` then
`P(E_u) → 0`; if `v_N ~ a√d_N` with `a > 0` then
`π(a/√2^n) ≤ liminf P(E_u) ≤ limsup P(E_u) ≤ π(a)`; if `√d_N = o(v_N)` then
`P(E_u) → 1`; and in the critical regime, conditionally on eventual full
infection, the invasion time `T = inf{g : Ī_g = #hosts}` satisfies
`⌊1/(2r_N)⌋ ≤ T ≤ ⌈1/(2r_N)⌉ + O(max(log log N, ε_N/r_N²))` with probability
tending to one, where `ε_N = N^((β/2-1)/n + δ)` for any fixed `δ > 0`.

The model is implemented pathwise over an abstract probability space whose host
counts are Poisson, host locations and parasite edge choices are uniform and
independent (`InvasionModel`). Conventions fixed here: the dimension satisfies
`n ≥ 1` (the radius formula needs it); initial-host ties break by least index;
a parasite with no neighbouring edge dies without attacking (the source leaves
isolated vertices unspecified; they vanish with high probability); the DBPC
survival probability is from a single founder, the source's convention; the
`O(·)` error term is an existential constant; the conditional probability is the
quotient of real measures.

Sources: V. Brouard, C. Pokalyuk, M. Seiler and H. Tran, "Spatial invasion of
cooperative parasites", Theoretical Population Biology 159 (2024), 35–58,
https://doi.org/10.1016/j.tpb.2024.07.001; numbering as in arXiv:2308.07397:
Definitions 2.1 and 2.3, Theorems 2.4 and 2.7.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.ENat.Basic

@[expose] public section

namespace WantedExt.Biology.Epidemiology.CooperativeParasiteInvasionWanted

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal

/-! ### Geometric parameters -/

/-- The geometric radius `r_N = ½N^((β-1)/n)`: hosts at max-norm distance at most
`r_N` are linked. Brouard, Pokalyuk, Seiler and Tran take `0 < β < 1` and `n ≥ 1`
(arXiv:2308.07397, Theorem 2.4). -/
noncomputable def geoRadius (β : ℝ) (n N : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ * Real.rpow (N : ℝ) ((β - 1) / (n : ℝ))

/-- The mean degree `d_N = (2r_N)^n N` of an interior host (`= N^β` for `N ≥ 1` and `n ≥ 1`). -/
noncomputable def meanDegree (β : ℝ) (n N : ℕ) : ℝ :=
  (2 * geoRadius β n N) ^ n * (N : ℝ)

/-- The error term `ε_N = N^((β/2-1)/n + δ)` in the invasion-time upper bound.
Brouard, Pokalyuk, Seiler and Tran take any `δ > 0` (arXiv:2308.07397, Theorem 2.4). -/
noncomputable def timeError (β : ℝ) (n : ℕ) (δ : ℝ) (N : ℕ) : ℝ :=
  Real.rpow (N : ℝ) ((β / 2 - 1) / (n : ℝ) + δ)

/-- The uniform law on the cube `[0,1]^n`: the product of `n` uniform laws on
`[0,1]`. -/
noncomputable def cubeUniform (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The uniform law on `[0,1]`, driving the parasites' edge choices. -/
noncomputable def intervalUniform : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-! ### The random geometric graph and the infection process -/

/-- Random geometric graph adjacency for the `N`-th experiment: distinct hosts
`i ≠ j` present in the sample whose max-norm distance is at most `r_N`. -/
def parasiteAdj (n : ℕ) {Ω : Type*} (K : ℕ → Ω → ℕ)
    (X : ℕ → ℕ → Ω → (Fin n → ℝ)) (β : ℝ) (N : ℕ) (ω : Ω) (i j : ℕ) : Prop :=
  i ≠ j ∧ i < K N ω ∧ j < K N ω ∧
    ∀ k, |X N i ω k - X N j ω k| ≤ geoRadius β n N

/-- Host `i` is (max-norm) nearest to the cube centre among the sampled hosts, for `n ≥ 1`;
ties are allowed here and broken by least index in the choice of the initial host. -/
def isNearestHost (n : ℕ) {Ω : Type*} (K : ℕ → Ω → ℕ)
    (X : ℕ → ℕ → Ω → (Fin n → ℝ)) (N : ℕ) (ω : Ω) (i : ℕ) : Prop :=
  i < K N ω ∧ ∀ j, j < K N ω →
    ∃ kstar : Fin n, ∀ k, |X N i ω k - 1 / 2| ≤ |X N j ω kstar - 1 / 2|

open Classical in
/-- The initially infected host: the least index among the hosts nearest to the
cube centre (`0` if there is no host). -/
noncomputable def initialHost (n : ℕ) {Ω : Type*} (K : ℕ → Ω → ℕ)
    (X : ℕ → ℕ → Ω → (Fin n → ℝ)) (N : ℕ) (ω : Ω) : ℕ :=
  if h : ∃ i, isNearestHost n K X N ω i then Nat.find h else 0

open Classical in
/-- The neighbouring host indices of `x`: hosts linked to `x` in the `N`-th
experiment. -/
noncomputable def neighbours (n : ℕ) {Ω : Type*} (K : ℕ → Ω → ℕ)
    (X : ℕ → ℕ → Ω → (Fin n → ℝ)) (β : ℝ) (N : ℕ) (ω : Ω) (x : ℕ) : Finset ℕ :=
  (Finset.range (K N ω)).filter (fun i => parasiteAdj n K X β N ω x i)

open Classical in
/-- Where the `j`-th parasite released at `x` moves in generation `g`: with `U = U_(N,g,x,j)`
its choice variable in `[0,1]` and `deg` the number of neighbours of `x`, the neighbour
indexed by `min(⌊U·deg⌋, deg - 1)` among the ordered neighbours (`none` when `x` has no
neighbours: the parasite dies without attacking). -/
noncomputable def parasiteMove (n : ℕ) {Ω : Type*} (K : ℕ → Ω → ℕ)
    (X : ℕ → ℕ → Ω → (Fin n → ℝ)) (U : ℕ → ℕ → ℕ → ℕ → Ω → ℝ)
    (β : ℝ) (N : ℕ) (ω : Ω) (g x j : ℕ) : Option ℕ :=
  let t := (neighbours n K X β N ω x).sort (· ≤ ·)
  let deg := t.length
  if deg = 0 then none
  else some (((t[Nat.floor (U N g x j ω * (deg : ℝ)) ⊓ (deg - 1)]?).getD x))

/-- The number of parasites released by the generation-`g` infections that attack
host `i`. -/
noncomputable def attackCount (n : ℕ) {Ω : Type*} (K : ℕ → Ω → ℕ)
    (X : ℕ → ℕ → Ω → (Fin n → ℝ)) (U : ℕ → ℕ → ℕ → ℕ → Ω → ℝ)
    (β : ℝ) (v : ℕ → ℕ) (N : ℕ) (ω : Ω) (g : ℕ) (cur : Finset ℕ) (i : ℕ) : ℕ :=
  ((cur ×ˢ Finset.range (v N)).filter
    (fun p => parasiteMove n K X U β N ω g p.1 p.2 = some i)).card

/-- Cumulative and current infections per generation: generation `0` is the
initial host; later generations are the still-susceptible hosts attacked by at
least two parasites. -/
noncomputable def infectionStep (n : ℕ) {Ω : Type*} (K : ℕ → Ω → ℕ)
    (X : ℕ → ℕ → Ω → (Fin n → ℝ)) (U : ℕ → ℕ → ℕ → ℕ → Ω → ℝ)
    (β : ℝ) (v : ℕ → ℕ) (N : ℕ) (ω : Ω) : ℕ → Finset ℕ × Finset ℕ
  | 0 =>
    let x0 := initialHost n K X N ω
    let first := if x0 < K N ω then {x0} else ∅
    (first, first)
  | g + 1 =>
    let (cumul, cur) := infectionStep n K X U β v N ω g
    let next := ((Finset.range (K N ω)) \ cumul).filter
      (fun i => 2 ≤ attackCount n K X U β v N ω g cur i)
    (cumul ∪ next, next)

/-- `Ī_g`: the number of hosts infected up to generation `g`. -/
noncomputable def totalInfected (n : ℕ) {Ω : Type*} (K : ℕ → Ω → ℕ)
    (X : ℕ → ℕ → Ω → (Fin n → ℝ)) (U : ℕ → ℕ → ℕ → ℕ → Ω → ℝ)
    (β : ℝ) (v : ℕ → ℕ) (N : ℕ) (ω : Ω) (g : ℕ) : ℕ :=
  (infectionStep n K X U β v N ω g).1.card

/-- `E_u^N`: the event that by some generation `g` at least a fraction `u` of all hosts has
been infected (`Ī_g ≥ u·#hosts` for some `g`). -/
noncomputable def invasionEvent (n : ℕ) {Ω : Type*} (K : ℕ → Ω → ℕ)
    (X : ℕ → ℕ → Ω → (Fin n → ℝ)) (U : ℕ → ℕ → ℕ → ℕ → Ω → ℝ)
    (β : ℝ) (v : ℕ → ℕ) (N : ℕ) (u : ℝ) (ω : Ω) : Prop :=
  ∃ g, u * (K N ω : ℝ) ≤ (totalInfected n K X U β v N ω g : ℝ)

open Classical in
/-- `T^N`: the first generation with all hosts infected (`⊤` if never). -/
noncomputable def invasionTime (n : ℕ) {Ω : Type*} (K : ℕ → Ω → ℕ)
    (X : ℕ → ℕ → Ω → (Fin n → ℝ)) (U : ℕ → ℕ → ℕ → ℕ → Ω → ℝ)
    (β : ℝ) (v : ℕ → ℕ) (N : ℕ) (ω : Ω) : ℕ∞ :=
  if h : ∃ g, totalInfected n K X U β v N ω g = K N ω then
    ((Nat.find h : ℕ) : ℕ∞)
  else ⊤

/-! ### Invasion-time bounds -/

/-- The lower bound `⌊1/(2r_N)⌋` on the invasion time. -/
noncomputable def timeLower (β : ℝ) (n N : ℕ) : ℕ∞ :=
  ((Nat.floor (1 / (2 * geoRadius β n N)) : ℕ) : ℕ∞)

/-- The upper bound `⌈1/(2r_N)⌉ + C·max(log log N, ε_N/r_N²)` on the invasion
time, with the `O(·)` constant made explicit, rounded up to a natural number (`0` if
negative). -/
noncomputable def timeUpper (β : ℝ) (n : ℕ) (δ C : ℝ) (N : ℕ) : ℕ∞ :=
  ((Nat.ceil ((Nat.ceil (1 / (2 * geoRadius β n N)) : ℝ) +
    C * max (Real.log (Real.log (N : ℝ))) (timeError β n δ N / (geoRadius β n N) ^ 2)) : ℕ) : ℕ∞)

/-! ### Branching processes with cooperation -/

/-- The population of a discrete-time branching process with cooperation, from
`k` founders: for offspring numbers `X_(g,i)` and cooperation numbers `Y_(g,i,j)`,
`Z_0 = k` and `Z_(g+1) = Σ_(i<Z_g) X_(g,i) + Σ_(j<i<Z_g) Y_(g,i,j)`. -/
def dbpcPop : ((ℕ × ℕ → ℕ) × (ℕ × ℕ × ℕ → ℕ)) → ℕ → ℕ → ℕ
  | _, k, 0 => k
  | ω, k, g + 1 =>
    let Z := dbpcPop ω k g
    (Finset.range Z).sum (fun i => ω.1 (g, i)) +
      (Finset.range Z).sum (fun i => (Finset.range i).sum (fun j => ω.2 (g, i, j)))

/-- The joint offspring/cooperation noise family of a DBPC. -/
def dbpcNoiseVar {Θ : Type*} (X : ℕ × ℕ → Θ → ℕ) (Y : ℕ × ℕ × ℕ → Θ → ℕ) :
    ∀ _ : (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ), Θ → ℕ
  | .inl p => X p
  | .inr p => Y p

/-- `π` is the survival probability of `P^(a)`, the DBPC with offspring law
`Poi(a²/2)` and cooperation law `Poi(a²)` started from a single individual:
every independent Poisson noise model gives survival probability `π`.
Brouard, Pokalyuk, Seiler and Tran define `P^(a)` and `π(a)` for `a > 0` (arXiv:2308.07397,
Definition 2.3). -/
noncomputable def IsCoopSurvivalProb (π a : ℝ) : Prop :=
  ∀ {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (X : ℕ × ℕ → Θ → ℕ) (Y : ℕ × ℕ × ℕ → Θ → ℕ),
    (∀ p, HasLaw (X p) (poissonMeasure ⟨a ^ 2 / 2, by positivity⟩) Q) →
    (∀ p, HasLaw (Y p) (poissonMeasure ⟨a ^ 2, by positivity⟩) Q) →
    iIndepFun (dbpcNoiseVar X Y) Q →
    Q.real {θ | ∀ g, 0 < dbpcPop ((fun p => X p θ), (fun p => Y p θ)) 1 g} = π

/-! ### The invasion model laws -/

/-- The index set of the invasion noise: host counts, host locations and
parasite edge choices across all experiments. -/
abbrev NoiseIndex := ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ × ℕ)

/-- The codomains of the invasion noise family: host counts take values in `ℕ`, host locations
in `ℝ^n` and edge choices in `ℝ`. -/
def noiseCodomain (n : ℕ) : NoiseIndex → Type
  | .inl _ => ℕ
  | .inr (.inl _) => Fin n → ℝ
  | .inr (.inr _) => ℝ

instance noiseMeas (n : ℕ) (i : NoiseIndex) : MeasurableSpace (noiseCodomain n i) := by
  cases i with
  | inl _ => change MeasurableSpace ℕ; exact inferInstance
  | inr x =>
    cases x with
    | inl _ => change MeasurableSpace (Fin n → ℝ); exact inferInstance
    | inr _ => change MeasurableSpace ℝ; exact inferInstance

/-- The joint invasion noise family: host counts, locations and edge choices. -/
def noiseVar (n : ℕ) {Ω : Type*} (K : ℕ → Ω → ℕ)
    (X : ℕ → ℕ → Ω → (Fin n → ℝ)) (U : ℕ → ℕ → ℕ → ℕ → Ω → ℝ) :
    ∀ i : NoiseIndex, Ω → noiseCodomain n i
  | .inl N => K N
  | .inr (.inl (N, i)) => X N i
  | .inr (.inr (N, g, x, j)) => U N g x j

/-- The laws of the invasion model: host counts `K_N` Poisson with mean `N`, host locations
`X_(N,i)` uniform on `[0,1]^n`, edge choices `U_(N,g,x,j)` uniform on `[0,1]`, all jointly
independent. -/
structure InvasionModel (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (K : ℕ → Ω → ℕ) (X : ℕ → ℕ → Ω → (Fin n → ℝ))
    (U : ℕ → ℕ → ℕ → ℕ → Ω → ℝ) : Prop where
  /-- Host counts are Poisson with mean `N` (intensity `N` on the unit cube). -/
  hostCountLaw : ∀ N, HasLaw (K N) (poissonMeasure (N : ℝ≥0)) P
  /-- Host locations are uniform on `[0,1]^n`. -/
  hostLocLaw : ∀ N i, HasLaw (X N i) (cubeUniform n) P
  /-- Parasite edge choices are uniform on `[0,1]`. -/
  moveChoiceLaw : ∀ N g x j, HasLaw (U N g x j) intervalUniform P
  /-- All noise is jointly independent. -/
  indep : iIndepFun (noiseVar n K X U) P

/-! ### The theorem -/

/-- **Invasion threshold of cooperative parasites on random geometric graphs**
(Brouard, Pokalyuk, Seiler and Tran 2024, main theorem). Hosts form a Poisson
process of intensity `N` on `[0,1]^n` (`n ≥ 1`), linked at max-norm distance
`r_N = ½N^((β-1)/n)` with `β ∈ (0,1)`, and each infection releases `v_N`
parasites. Then: (i) if `v_N = o(√d_N)` then `P(E_u) → 0`; (ii) if `v_N ~ a√d_N`
with `a > 0` then `π(a/√2^n) ≤ liminf P(E_u) ≤ limsup P(E_u) ≤ π(a)`; (iii) if `√d_N = o(v_N)`
then `P(E_u) → 1`, for every `u ∈ (0,1]`; the DBPC survival probabilities `π(a)`
and `π(a/√2^n)` are positive for `a > 0`; and (iv) if `v_N ~ a√d_N` then, conditionally
on eventual full infection, for every fixed `δ > 0` there is a constant `C ≥ 0` such that
`⌊1/(2r_N)⌋ ≤ T ≤ ⌈1/(2r_N)⌉ + C·max(log log N, ε_N/r_N²)` with probability tending to
one, where `ε_N = N^((β/2-1)/n + δ)`.

Source: V. Brouard, C. Pokalyuk, M. Seiler and H. Tran, "Spatial invasion of
cooperative parasites", Theoretical Population Biology 159 (2024), 35–58,
https://doi.org/10.1016/j.tpb.2024.07.001 (numbering as in arXiv:2308.07397:
Definitions 2.1 and 2.3, Theorem 2.4, and Lemma 3.2 with Remark 2.5(ii) for the positivity
of the survival probabilities; Theorem 2.7 is the complete-graph result). -/
theorem_wanted invasion_threshold
    (n : ℕ) (hn : 1 ≤ n)
    (β u a : ℝ) (hβ : 0 < β ∧ β < 1) (hu : 0 < u ∧ u ≤ 1) (ha : 0 < a)
    (v : ℕ → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : ℕ → Ω → ℕ) (X : ℕ → ℕ → Ω → (Fin n → ℝ))
    (U : ℕ → ℕ → ℕ → ℕ → Ω → ℝ)
    (hmodel : InvasionModel n P K X U)
    (πlo πhi : ℝ)
    (hπlo : IsCoopSurvivalProb πlo (a / Real.sqrt ((2 : ℝ) ^ n)))
    (hπhi : IsCoopSurvivalProb πhi a) :
    (((fun N : ℕ => (v N : ℝ)) =o[atTop] (fun N : ℕ => Real.sqrt (meanDegree β n N))) →
      Tendsto (fun N : ℕ => P.real {ω | invasionEvent n K X U β v N u ω}) atTop (𝓝 0))
    ∧ (((fun N : ℕ => (v N : ℝ)) ~[atTop] (fun N : ℕ => a * Real.sqrt (meanDegree β n N))) →
      πlo ≤ liminf (fun N : ℕ => P.real {ω | invasionEvent n K X U β v N u ω}) atTop ∧
      liminf (fun N : ℕ => P.real {ω | invasionEvent n K X U β v N u ω}) atTop ≤
        limsup (fun N : ℕ => P.real {ω | invasionEvent n K X U β v N u ω}) atTop ∧
      limsup (fun N : ℕ => P.real {ω | invasionEvent n K X U β v N u ω}) atTop ≤ πhi)
    ∧ (((fun N : ℕ => Real.sqrt (meanDegree β n N)) =o[atTop] (fun N : ℕ => (v N : ℝ))) →
      Tendsto (fun N : ℕ => P.real {ω | invasionEvent n K X U β v N u ω}) atTop (𝓝 1))
    ∧ 0 < πlo ∧ 0 < πhi
    ∧ (((fun N : ℕ => (v N : ℝ)) ~[atTop] (fun N : ℕ => a * Real.sqrt (meanDegree β n N))) →
      ∀ δ : ℝ, 0 < δ →
        ∃ C : ℝ, 0 ≤ C ∧ Tendsto (fun N : ℕ =>
          P.real {ω | timeLower β n N ≤ invasionTime n K X U β v N ω ∧
            invasionTime n K X U β v N ω ≤ timeUpper β n δ C N} /
          P.real {ω | invasionTime n K X U β v N ω < ⊤}) atTop (𝓝 1))

end WantedExt.Biology.Epidemiology.CooperativeParasiteInvasionWanted
