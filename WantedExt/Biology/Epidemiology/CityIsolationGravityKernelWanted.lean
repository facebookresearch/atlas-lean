/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# City-level isolation strategies in a gravity-kernel inter-city epidemic

`N` cities have independent sizes with law `β` on `(0, ∞)`; `Z_γ = ∫ y^γ β(dy)` are its
moments (`sizeMoment`). Travel between cities follows a gravity kernel `M_ij = k_M x_i^(1+b) x_j^a`
(outbound propensity `x^b` per inhabitant, attractiveness `x^a`). An infected city of size `x`
accumulates `L(x)` infected inhabitants before it is isolated, under two strategies: *proportional*
(P), `L(x) = p_∨ x`, and *uniform* (U), `L(x) = L_∨`. City `i` infects city `j` (a directed edge of
the epidemic graph) with probability `1 - exp[-k_C (M_ij + M_ji) L(x_i) / x_i]`. With
`k_B = N k_C k_M` fixed as `N → ∞`, the outbreak is approximated by a two-type branching process,
the types being the two ways a city catches the disease: *from the outside* (`Origin.outside`,
an infected traveller from the source city) and *from the inside* (`Origin.inside`, an inhabitant
who catches it while visiting the source city). A city typically infected from `t` has size law
`ν_(t,→)` (`forwardSizeLaw`) and infects independent Poisson numbers of cities of each type, with
means `K_(O,→)(x) = k_B L(x) x^b Z_a` and `K_(I,→)(x) = k_B (L(x)/x) x^a Z_(1+b)`
(`forwardMean`, `forwardOffspring`, `forwardGenLaw`); `W` is the resulting mean matrix
(`transmissionMatrix`).

The probability `π(x)` that a city of size `x` is reached by a large outbreak is the greatest
solution (`IsInfectionProb`) of

`π(x) = 1 - exp[-k_B (x^a ∫ L(y) y^b π(y) β(dy) + x^(1+b) ∫ L(y) y^(a-1) π(y) β(dy))]`,

which is `π_P(x) = 1 - exp[-k_B p_∨ (x^a ∫ y^(b+1) π_P dβ + x^(1+b) ∫ y^a π_P dβ)]` under (P) and
`π_U(x) = 1 - exp[-k_B L_∨ (x^a ∫ y^b π_U dβ + x^(1+b) ∫ y^(a-1) π_U dβ)]` under (U). The expected
numbers infected and isolated are `I_P = ∫ p_∨ x π_P dβ`, `I_U = ∫ L_∨ π_U dβ`
(`infectedCount`) and `Q_• = ∫ x π_• dβ` (`isolatedCount`).

The statement below collects the page's two propositions.

*Basic reproduction number.* `R_0 = lim_k E_x[X_k]^(1/k)`, with `X_k` the number of cities infected
in generation `k` (`expectedGenSize`), does not depend on `x` and is the dominant eigenvalue of
`W`; explicitly `R_0^(U) = k_B L_∨ r_0^U` and `R_0^(P) = k_B p_∨ r_0^P`, where
`r_0^U = Z_(a+b) + √(Z_(2a-1) Z_(2b+1))` and `r_0^P = Z_(1+a+b) + √(Z_(2a) Z_(2b+2))` (`r0U`,
`r0P`) depend only on `a`, `b` and `β`, not on the thresholds `L_∨` and `p_∨`.

*Which strategy isolates fewer people.* For `β` non-degenerate, `a = b + 1`, and `L_∨`, `p_∨`
tuned so that both strategies give the same number `I_U = I_P = I_⋆` of infected people: if `a = 1`
then `Q_U = Q_P`; if `a < 1` then `Q_U > Q_P` (proportional isolation is more efficient); if
`a > 1` then `Q_U < Q_P` (uniform isolation is more efficient). Moreover, with
`γ = (2a) ⊔ (2 + 2b)` and `δ ≤ (2a - 1) ⊓ (2b + 1)`, if `Z_γ < ∞` then
`Z_(δ+1) r_0^U ≤ Z_δ r_0^P`, so at equal `R_0` one has `p_∨ ≤ L_∨ Z_δ / Z_(δ+1)`.

Conventions fixed here: the gravity constant `k_M` is absorbed into `k_B`, the only transmission
constant that survives the limit, so the kernel is written with `k_B` alone; all the integrals of
nonnegative quantities are taken in `[0, ∞]`, so no integrability hypothesis is needed, and
`1 - e^(-t)` is extended to `t = ∞` by its limit `1` (`oneSubExpNeg`); `π` is the *greatest*
solution of the fixed-point equation, the survival probability of the backward branching process
(the equation always has the solution `0` as well); `Z_a` and `Z_(1+b)` are assumed finite, as the
source needs for `ν_(O,→)` and `ν_(I,→)` to be probability measures, and the entries of `W` are
assumed finite for `R_0`, as the source assumes (`R_0 = ∞` otherwise); `I_⋆` is a prescribed
positive finite number of infected people; and the threshold bound `p_∨ ≤ L_∨ Z_δ / Z_(δ+1)` is
stated cross-multiplied, as `p_∨ Z_(δ+1) ≤ L_∨ Z_δ`, the form the source's own proof (Section S.3)
calls equivalent and the one that stays correct when a moment of negative exponent is infinite.

Sources: Viktor Bezborodov, Tyll Krueger, Cornelia Pokalyuk, Piotr Szymański and Aurélien
Velleret, "Inter-city infections and the role of size heterogeneity in containment strategies",
Journal of Theoretical Biology 615 (2025), 112247,
https://doi.org/10.1016/j.jtbi.2025.112247; numbering as in the preprint arXiv:2402.03100
(https://doi.org/10.48550/arXiv.2402.03100): Sections 3.2 and 4, equations (2), (3), (8), (11),
(17)-(26), Propositions 3.2.1, 4.3.1, 4.4.1 and 4.5.1, and Proposition S.4.2 for the spectral
identification of `R_0`.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.MultitypeGaltonWatson
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace WantedExt.Biology.Epidemiology.CityIsolationGravityKernelWanted

open MeasureTheory MathlibExt.Probability ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### City sizes and the gravity kernel -/

/-- How a city catches the disease from an infected city: the two types of the branching
approximation. -/
inductive Origin where
  /-- From the outside: an infected inhabitant of the source city travels here and infects
  inhabitants of this city. -/
  | outside : Origin
  /-- From the inside: an inhabitant of this city travels to the source city, catches the
  disease there and brings it back. -/
  | inside : Origin
  deriving DecidableEq

instance : Fintype Origin where
  elems := {Origin.outside, Origin.inside}
  complete := by rintro (_ | _) <;> simp

/-- The city-size moment `Z_γ = ∫ y^γ β(dy)` of the size law `β`, in `[0, ∞]`. -/
noncomputable def sizeMoment (β : Measure ℝ) (γ : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (y ^ γ) ∂β

/-- `r_0^U = Z_(a+b) + √(Z_(2a-1) Z_(2b+1))`: the factor of `k_B L_∨` in the basic reproduction
number under the uniform strategy. -/
noncomputable def r0U (a b : ℝ) (β : Measure ℝ) : ℝ≥0∞ :=
  sizeMoment β (a + b) + (sizeMoment β (2 * a - 1) * sizeMoment β (2 * b + 1)) ^ (2⁻¹ : ℝ)

/-- `r_0^P = Z_(1+a+b) + √(Z_(2a) Z_(2b+2))`: the factor of `k_B p_∨` in the basic reproduction
number under the proportional strategy. -/
noncomputable def r0P (a b : ℝ) (β : Measure ℝ) : ℝ≥0∞ :=
  sizeMoment β (1 + a + b) + (sizeMoment β (2 * a) * sizeMoment β (2 * b + 2)) ^ (2⁻¹ : ℝ)

/-! ### The forward branching process -/

/-- The size law of a city typically infected from the outside, `ν_(O,→)(dy) = y^a β(dy) / Z_a`,
and from the inside, `ν_(I,→)(dy) = y^(1+b) β(dy) / Z_(1+b)`. -/
noncomputable def forwardSizeLaw (a b : ℝ) (β : Measure ℝ) : Origin → Measure ℝ
  | .outside => (sizeMoment β a)⁻¹ • β.withDensity fun y => ENNReal.ofReal (y ^ a)
  | .inside => (sizeMoment β (1 + b))⁻¹ • β.withDensity fun y => ENNReal.ofReal (y ^ (1 + b))

/-- The mean numbers of cities that a city of size `x` infects: `K_(O,→)(x) = k_B L(x) x^b Z_a`
from the outside and `K_(I,→)(x) = k_B (L(x)/x) x^a Z_(1+b)` from the inside. -/
noncomputable def forwardMean (kB a b : ℝ) (L : ℝ → ℝ) (β : Measure ℝ) : Origin → ℝ → ℝ≥0∞
  | .outside, x => ENNReal.ofReal (kB * L x * x ^ b) * sizeMoment β a
  | .inside, x => ENNReal.ofReal (kB * (L x / x) * x ^ a) * sizeMoment β (1 + b)

/-- The offspring law of the forward branching process: a city typically infected from `t` draws
its size from `ν_(t,→)` and then infects independent Poisson numbers of cities from the outside
and from the inside, with means `K_(O,→)` and `K_(I,→)` of that size. -/
noncomputable def forwardOffspring (kB a b : ℝ) (L : ℝ → ℝ) (β : Measure ℝ) (t : Origin) :
    Measure (Origin → ℕ) :=
  (forwardSizeLaw a b β t).bind fun x =>
    Measure.pi fun s => poissonMeasure (forwardMean kB a b L β s x).toNNReal

/-- The law of the numbers of cities of each type in generation `k + 1` of the forward branching
process started from one city of size `x` in generation `0`: that city infects independent Poisson
numbers of cities with means `K_(O,→)(x)` and `K_(I,→)(x)`, and every later generation is the
total offspring of the previous one. -/
noncomputable def forwardGenLaw (kB a b : ℝ) (L : ℝ → ℝ) (β : Measure ℝ) (x : ℝ) :
    ℕ → Measure (Origin → ℕ)
  | 0 => Measure.pi fun s => poissonMeasure (forwardMean kB a b L β s x).toNNReal
  | k + 1 =>
    (forwardGenLaw kB a b L β x k).bind
      (MultitypeGaltonWatson.offspringSum (forwardOffspring kB a b L β))

/-- `E_x[X_k]`, the expected number `X_k` of cities infected in generation `k` of the forward
branching process started from one city of size `x`; generation `0` is that city itself. -/
noncomputable def expectedGenSize (kB a b : ℝ) (L : ℝ → ℝ) (β : Measure ℝ) (x : ℝ) : ℕ → ℝ≥0∞
  | 0 => 1
  | k + 1 => ∫⁻ z, ∑ t, (z t : ℝ≥0∞) ∂(forwardGenLaw kB a b L β x k)

/-- The two-type transmission matrix `W`: `W t s` is the mean number of cities infected from `s`
by a city typically infected from `t`. -/
noncomputable def transmissionMatrix (kB a b : ℝ) (L : ℝ → ℝ) (β : Measure ℝ) :
    Matrix Origin Origin ℝ≥0∞ :=
  MultitypeGaltonWatson.meanMatrix (forwardOffspring kB a b L β)

/-! ### Infection probabilities and the burden of the epidemic -/

/-- `1 - e^(-t)` for `t ∈ [0, ∞]`, extended to `t = ∞` by its limit `1`. -/
noncomputable def oneSubExpNeg (t : ℝ≥0∞) : ℝ :=
  if t = ⊤ then 1 else 1 - Real.exp (-t.toReal)

/-- The infection pressure on a city of size `x`:
`k_B (x^a ∫ L(y) y^b π(y) β(dy) + x^(1+b) ∫ L(y) y^(a-1) π(y) β(dy))`, the mean number of its
potential infectors that a large outbreak reaches. -/
noncomputable def infectionPressure (kB a b : ℝ) (L : ℝ → ℝ) (β : Measure ℝ) (π : ℝ → ℝ)
    (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (kB * x ^ a) * ∫⁻ y, ENNReal.ofReal (L y * y ^ b * π y) ∂β +
    ENNReal.ofReal (kB * x ^ (1 + b)) * ∫⁻ y, ENNReal.ofReal (L y * y ^ (a - 1) * π y) ∂β

/-- A `[0, 1]`-valued measurable solution of the infection-probability equation
`π(x) = 1 - exp[-k_B (x^a ∫ L(y) y^b π(y) β(dy) + x^(1+b) ∫ L(y) y^(a-1) π(y) β(dy))]`
on the city sizes `x > 0`. -/
def IsInfectionSolution (kB a b : ℝ) (L : ℝ → ℝ) (β : Measure ℝ) (π : ℝ → ℝ) : Prop :=
  Measurable π ∧ (∀ x, π x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ x, 0 < x → π x = oneSubExpNeg (infectionPressure kB a b L β π x)

/-- `π` is *the* probability of being reached by a large outbreak under the isolation strategy
`L`: the greatest solution of the infection-probability equation, which is the survival
probability of the backward branching process. The equation also always has the solution `0`. -/
def IsInfectionProb (kB a b : ℝ) (L : ℝ → ℝ) (β : Measure ℝ) (π : ℝ → ℝ) : Prop :=
  IsInfectionSolution kB a b L β π ∧
    ∀ ρ, IsInfectionSolution kB a b L β ρ → ∀ x, 0 < x → ρ x ≤ π x

/-- `I = ∫ L(x) π(x) β(dx)`: the expected number of people eventually infected. -/
noncomputable def infectedCount (L : ℝ → ℝ) (β : Measure ℝ) (π : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (L x * π x) ∂β

/-- `Q = ∫ x π(x) β(dx)`: the expected number of people eventually under isolation. -/
noncomputable def isolatedCount (β : Measure ℝ) (π : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (x * π x) ∂β

/-! ### The two propositions -/

/-- **City-level isolation strategies in a gravity-kernel inter-city epidemic** (Bezborodov,
Krueger, Pokalyuk, Szymański and Velleret 2025, Propositions 4.3.1, 4.4.1 and 4.5.1). City sizes
have a law `β` on `(0, ∞)` with moments `Z_γ`, travel follows the gravity kernel with exponents
`a` and `b`, transmission has intensity `k_B > 0`, and a city of size `x` is isolated once `L(x)`
of its inhabitants are infected: `L(x) = L_∨ > 0` under the uniform strategy (U) and
`L(x) = p_∨ x` with `p_∨ > 0` under the proportional strategy (P). Then, with `Z_a` and `Z_(1+b)`
finite:

1. **Basic reproduction number.** Under (U), if every entry of the transmission matrix `W` is
   finite, then `lim_k E_x[X_k]^(1/k)` exists, has the same value `R` for every city size
   `x > 0`, is the largest real eigenvalue of `W`, and equals `k_B L_∨ r_0^U`.
2. The same under (P), with `R = k_B p_∨ r_0^P`.
3. **Which strategy isolates fewer people.** If `β` is not a Dirac mass, `a = b + 1`, and the
   thresholds are tuned so that both strategies infect the same positive finite number `I_⋆` of
   people, then `Q_U = Q_P` when `a = 1`, `Q_P < Q_U` when `a < 1`, and `Q_U < Q_P` when `a > 1`.
4. **Thresholds at equal `R_0`.** For `δ ≤ (2a - 1) ⊓ (2b + 1)` and `Z_((2a) ⊔ (2+2b))` finite,
   `Z_(δ+1) r_0^U ≤ Z_δ r_0^P`, and hence `p_∨ Z_(δ+1) ≤ L_∨ Z_δ`, the source's
   `p_∨ ≤ L_∨ Z_δ / Z_(δ+1)` cross-multiplied, whenever the two strategies have the same basic
   reproduction number.

Source: Viktor Bezborodov, Tyll Krueger, Cornelia Pokalyuk, Piotr Szymański and Aurélien
Velleret, "Inter-city infections and the role of size heterogeneity in containment strategies",
Journal of Theoretical Biology 615 (2025), 112247,
https://doi.org/10.1016/j.jtbi.2025.112247 (numbering as in arXiv:2402.03100: Propositions 4.3.1,
4.4.1, 4.5.1 and S.4.2). -/
theorem_wanted city_isolation_strategies
    (a b kB Lvee pvee : ℝ) (hkB : 0 < kB) (hLvee : 0 < Lvee) (hpvee : 0 < pvee)
    (β : Measure ℝ) [IsProbabilityMeasure β] (hβ : β {x : ℝ | x ≤ 0} = 0)
    (hZa : sizeMoment β a ≠ ⊤) (hZb : sizeMoment β (1 + b) ≠ ⊤) :
    ((∀ t s, transmissionMatrix kB a b (fun _ => Lvee) β t s ≠ ⊤) →
      ∃ R : ℝ,
        (∀ x, 0 < x → Tendsto
          (fun k : ℕ => (expectedGenSize kB a b (fun _ => Lvee) β x k).toReal ^ ((k : ℝ)⁻¹))
          atTop (𝓝 R)) ∧
        IsGreatest {lam : ℝ | ∃ v : Origin → ℝ, v ≠ 0 ∧
          ((transmissionMatrix kB a b (fun _ => Lvee) β).map ENNReal.toReal).mulVec v = lam • v}
          R ∧
        ENNReal.ofReal R = ENNReal.ofReal (kB * Lvee) * r0U a b β)
    ∧ ((∀ t s, transmissionMatrix kB a b (fun y => pvee * y) β t s ≠ ⊤) →
      ∃ R : ℝ,
        (∀ x, 0 < x → Tendsto
          (fun k : ℕ => (expectedGenSize kB a b (fun y => pvee * y) β x k).toReal ^ ((k : ℝ)⁻¹))
          atTop (𝓝 R)) ∧
        IsGreatest {lam : ℝ | ∃ v : Origin → ℝ, v ≠ 0 ∧
          ((transmissionMatrix kB a b (fun y => pvee * y) β).map ENNReal.toReal).mulVec v =
            lam • v} R ∧
        ENNReal.ofReal R = ENNReal.ofReal (kB * pvee) * r0P a b β)
    ∧ (a = b + 1 → (∀ c : ℝ, β ≠ Measure.dirac c) →
      ∀ πU πP : ℝ → ℝ, IsInfectionProb kB a b (fun _ => Lvee) β πU →
        IsInfectionProb kB a b (fun y => pvee * y) β πP →
        ∀ Istar : ℝ≥0∞, Istar ≠ 0 → Istar ≠ ⊤ →
          infectedCount (fun _ => Lvee) β πU = Istar →
          infectedCount (fun y => pvee * y) β πP = Istar →
            (a = 1 → isolatedCount β πU = isolatedCount β πP)
            ∧ (a < 1 → isolatedCount β πP < isolatedCount β πU)
            ∧ (1 < a → isolatedCount β πU < isolatedCount β πP))
    ∧ (∀ δ : ℝ, δ ≤ min (2 * a - 1) (2 * b + 1) →
        sizeMoment β (max (2 * a) (2 + 2 * b)) ≠ ⊤ →
          sizeMoment β (δ + 1) * r0U a b β ≤ sizeMoment β δ * r0P a b β
          ∧ (ENNReal.ofReal (kB * Lvee) * r0U a b β = ENNReal.ofReal (kB * pvee) * r0P a b β →
              ENNReal.ofReal pvee * sizeMoment β (δ + 1) ≤
                ENNReal.ofReal Lvee * sizeMoment β δ))

end WantedExt.Biology.Epidemiology.CityIsolationGravityKernelWanted
