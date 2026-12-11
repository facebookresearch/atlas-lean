/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRAsymptotics
public import Domains.Biology.Dynamics.Logistic
public import MathlibExt.MeasureTheory.Integral.IntervalIntegral.RunningIntegralZero
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Entry–exit delay in the Poletti imitation-dynamics epidemic model

Schecter (2021) analyses the Poletti model, an SIR epidemic coupled to imitation dynamics of
behavior. `S` and `I` are the susceptible and infective fractions and `x` is the fraction of
susceptibles with normal behavior (transmission rate `βn`, basic reproduction number
`βn / γ > 1`); the others use altered behavior (`βa`, `βa / γ < 1`). The payoffs are
`p_n = -mn I` and `p_a = -k - ma I`, so altered behavior pays more exactly when
`I > I_c = k / (mn - ma)`. With imitation rate `ρ` the model is Eqs. (7)–(9):

  `S' = -(βn x + βa (1 - x)) S I`,   `I' = (βn x + βa (1 - x)) S I - γ I`,
  `x' = x (1 - x) (βa - βn) I + ρ x (1 - x) (k - (mn - ma) I)`.

For `ρ = 1 / ε` this is the slow–fast system (10)–(12) in the slow time and (13)–(15) in the fast
time `τ = t / ε`. Its limits at `ε = 0` are the slow limit system (16)–(18) and the fast limit
system (19)–(21). The triangles `x = 0` and `x = 1` are critical manifolds carrying SIR flows with
transmission rates `βa` and `βn`. In the source's singular orbits a slow arc on `x = 0` ends where
the entry–exit integral `I₀ = ∫₀^{t₁} (k - (mn - ma) I(t)) dt` (Eq. (27)) returns to `0`; on
`x = 1` the integral is `I₁ = -∫₀^{t₁} (k - (mn - ma) I(t)) dt` (Eq. (29)).

## Main results

* `Params.Admissible`, `threshold`, `payoffGap` and
  `Params.Admissible.payoffNormal_lt_payoffAltered_iff`: the standing assumptions and the
  switching threshold.
* `IsSolution`, `IsFastSolution`, `IsSolution.isFastSolution_comp_mul`,
  `IsFastSolution.isSolution_comp_div`, `mul_behaviorRate_inv`: the model in the slow and the fast
  time.
* `IsSlowLimitSolution`, `critical_iff`, `isSlowLimitSolution_const_iff`, `isSolution_const_iff`:
  the critical set and the SIR flows on the sheets, which solve Eqs. (7)–(9) for every `ρ`.
* `IsFastLimitSolution`, `isFastLimitSolution_const_iff`,
  `IsFastLimitSolution.tendsto_of_lt_threshold`, `IsFastLimitSolution.tendsto_of_threshold_lt`,
  `deriv_fastLimitField_neg_iff`: equilibria of the fast limit system, the fast jumps between the
  sheets, and normal attraction of `x = 1` for `I < I_c` and of `x = 0` for `I > I_c`.
* `exists_isSlowLimitSolution_const`, `IsSlowLimitSolution.eq_of_initial`,
  `IsSlowLimitSolution.exists_tendsto`, `IsSlowLimitSolution.orbitConstant_eq`: existence,
  uniqueness and limits of the slow flows, and the orbit equation (26).
* `entryExitAltered`, `entryExitNormal`, `IsSlowLimitSolution.integral_comp_infected_eq`,
  `IsSlowLimitSolution.entryExitAltered_eq`, `IsSlowLimitSolution.entryExitNormal_eq`: the
  entry–exit integrals (27) and (29) in the time and in the susceptible variable.
* `existsUnique_entryExitAltered_eq_zero` (Proposition 1) and
  `infected_lt_threshold_of_entryExitAltered_eq_zero`: exactly one exit time from `x = 0`, with
  exit point below the threshold.
* `IsSlowLimitSolution.entryExitNormal_neg`: from `I < I_c` with `βn S ≤ γ` the integral `I₁`
  never vanishes.
* `sheet`, `IsExitTime`, `IsSingularOrbit`, `singularOrbitSet`, `exists_isSingularOrbit_zero`,
  `exists_isSingularOrbit_one`: singular orbits of Sect. 4.6 that terminate after finitely many
  steps, and two families of them.

Theorem 1, the convergence of orbits of (13)–(15) to the singular orbit as `ε → 0`, is stated in
`WantedExt.Biology.Epidemiology.PolettiImitationEntryExitWanted`.

## Encoding

Admissibility writes the reproduction-number conditions as `βa < γ < βn` with `βa > 0`
(`Params.Admissible.reproductionNumbers` recovers the ratio form). Solutions of the forward systems
are required at every time `t ≥ 0`, solutions of the fast limit system at every `τ`. An exit time
is the first positive zero of `∫₀^{t₁} (k - (mn - ma) I(t)) dt`; this integral is `I₀` and `-I₁`, so
it has the zeros of both. The singular orbit is given by its slow arcs and exit times; arc `j` lies
on `x = sheet P I₀ j`.

## References

* S. Schecter, *Geometric singular perturbation theory analysis of an epidemic model with
  spontaneous human behavioral change*, J. Math. Biol. 82 (2021), article 54,
  doi:10.1007/s00285-021-01605-2, Sects. 3–4 and 6.
* P. Poletti, B. Caprile, M. Ajelli, A. Pugliese and S. Merler, *Spontaneous behavioral changes in
  response to epidemics*, J. Theor. Biol. 260 (2009), 31–40.
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.PolettiImitationEntryExit

open MathlibExt.Biology.Epidemiology MathlibExt.Biology.Dynamics

/-! ### Parameters and payoffs -/

/-- **Parameters of the Poletti model.** Transmission rates `βn` (normal behavior) and `βa`
(altered behavior), recovery rate `γ`, and the payoff coefficients `mn`, `ma`, `k` of
`p_n = -mn I` and `p_a = -k - ma I`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 3. -/
structure Params where
  /-- Transmission rate of susceptibles with normal behavior. -/
  βn : ℝ
  /-- Transmission rate of susceptibles with altered behavior. -/
  βa : ℝ
  /-- Recovery rate. -/
  γ : ℝ
  /-- Infection-risk coefficient of the normal payoff `p_n = -mn I`. -/
  mn : ℝ
  /-- Infection-risk coefficient of the altered payoff `p_a = -k - ma I`. -/
  ma : ℝ
  /-- Fixed cost `k` of altered behavior. -/
  k : ℝ

/-- **Admissible parameters.** The source's standing assumptions: basic reproduction number
`βn / γ > 1` under normal behavior and `βa / γ < 1` under altered behavior, here written
`βa < γ < βn` with a positive contact rate `βa > 0` (so `γ > 0`), together with `mn > ma > 0`,
`k > 0` and threshold `k / (mn - ma) < 1`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 3. -/
structure Params.Admissible (P : Params) : Prop where
  /-- Altered behavior still has a positive transmission rate. -/
  βa_pos : 0 < P.βa
  /-- Altered behavior has basic reproduction number below `1`. -/
  βa_lt_γ : P.βa < P.γ
  /-- Normal behavior has basic reproduction number above `1`. -/
  γ_lt_βn : P.γ < P.βn
  /-- The altered-behavior risk coefficient is positive. -/
  ma_pos : 0 < P.ma
  /-- Altered behavior lowers the infection risk. -/
  ma_lt_mn : P.ma < P.mn
  /-- Altered behavior has a positive fixed cost. -/
  k_pos : 0 < P.k
  /-- The switching threshold lies below `1`. -/
  k_div_lt_one : P.k / (P.mn - P.ma) < 1

/-- **Switching threshold** `I_c = k / (mn - ma)`: altered behavior pays more exactly when
`I > I_c`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 3. -/
noncomputable def threshold (P : Params) : ℝ := P.k / (P.mn - P.ma)

/-- **Mean transmission rate** `βn x + βa (1 - x)` when a fraction `x` of the susceptibles
behaves normally.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (7)–(8). -/
def transmission (P : Params) (x : ℝ) : ℝ := P.βn * x + P.βa * (1 - x)

/-- **Payoff of normal behavior** `p_n = -mn I`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 3. -/
def payoffNormal (P : Params) (I : ℝ) : ℝ := -(P.mn * I)

/-- **Payoff of altered behavior** `p_a = -k - ma I`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 3. -/
def payoffAltered (P : Params) (I : ℝ) : ℝ := -P.k - P.ma * I

/-- **Payoff gap** `p_n - p_a = k - (mn - ma) I`, the normal eigenvalue of the sheet `x = 0`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 3. -/
def payoffGap (P : Params) (I : ℝ) : ℝ := P.k - (P.mn - P.ma) * I

namespace Params.Admissible

variable {P : Params} (hP : P.Admissible)
include hP

/-- **Positive recovery rate.** Admissible parameters have `γ > 0`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 2. -/
theorem γ_pos : 0 < P.γ := hP.βa_pos.trans hP.βa_lt_γ

/-- **Basic reproduction numbers.** Admissible parameters have `βn / γ > 1` (normal behavior) and
`βa / γ < 1` (altered behavior).

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 3. -/
theorem reproductionNumbers : 1 < P.βn / P.γ ∧ P.βa / P.γ < 1 :=
  ⟨(one_lt_div hP.γ_pos).2 hP.γ_lt_βn, (div_lt_one hP.γ_pos).2 hP.βa_lt_γ⟩

/-- **The threshold is a proper fraction.** For admissible parameters `0 < I_c < 1`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 3. -/
theorem threshold_mem_Ioo : threshold P ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hP.k_pos (sub_pos.2 hP.ma_lt_mn), hP.k_div_lt_one⟩

/-- **Positive payoff gap below the threshold.** For admissible parameters `p_n - p_a > 0` iff
`I < I_c`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 3. -/
theorem payoffGap_pos_iff {I : ℝ} : 0 < payoffGap P I ↔ I < threshold P := by
  have hm : 0 < P.mn - P.ma := sub_pos.2 hP.ma_lt_mn
  rw [payoffGap, threshold, lt_div_iff₀ hm, sub_pos, mul_comm]

/-- **Negative payoff gap above the threshold.** For admissible parameters `p_n - p_a < 0` iff
`I > I_c`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 3. -/
theorem payoffGap_neg_iff {I : ℝ} : payoffGap P I < 0 ↔ threshold P < I := by
  have hm : 0 < P.mn - P.ma := sub_pos.2 hP.ma_lt_mn
  rw [payoffGap, threshold, div_lt_iff₀ hm, sub_neg, mul_comm]

/-- **Altered behavior pays more above the threshold.** For admissible parameters
`p_n < p_a` iff `I > I_c`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 3. -/
theorem payoffNormal_lt_payoffAltered_iff {I : ℝ} :
    payoffNormal P I < payoffAltered P I ↔ threshold P < I := by
  rw [← hP.payoffGap_neg_iff, payoffGap, payoffNormal, payoffAltered]
  constructor <;> intro h <;> linarith

end Params.Admissible

/-- **The payoff gap is a payoff difference.** `k - (mn - ma) I = p_n - p_a`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 3. -/
theorem payoffGap_eq_sub (P : Params) (I : ℝ) :
    payoffGap P I = payoffNormal P I - payoffAltered P I := by
  rw [payoffGap, payoffNormal, payoffAltered]
  ring

/-- **Transmission on the sheet `x = 0`** is `βa`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (22)–(23). -/
@[simp] theorem transmission_zero (P : Params) : transmission P 0 = P.βa := by
  simp [transmission]

/-- **Transmission on the sheet `x = 1`** is `βn`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (24)–(25). -/
@[simp] theorem transmission_one (P : Params) : transmission P 1 = P.βn := by
  simp [transmission]

/-! ### The model and its slow–fast forms -/

/-- **Susceptible rate** `-(βn x + βa (1 - x)) S I`, right-hand side of Eq. (7).

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eq. (7). -/
def susceptibleRate (P : Params) (S I x : ℝ) : ℝ := -(transmission P x * S * I)

/-- **Infective rate** `(βn x + βa (1 - x)) S I - γ I`, right-hand side of Eq. (8).

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eq. (8). -/
def infectedRate (P : Params) (S I x : ℝ) : ℝ := transmission P x * S * I - P.γ * I

/-- **Behavior rate** `x (1 - x) (βa - βn) I + ρ x (1 - x) (k - (mn - ma) I)` with imitation
rate `ρ`, right-hand side of Eq. (9).

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eq. (9). -/
def behaviorRate (P : Params) (ρ I x : ℝ) : ℝ :=
  x * (1 - x) * (P.βa - P.βn) * I + ρ * (x * (1 - x) * payoffGap P I)

/-- **Fast behavior rate** `ε x (1 - x) (βa - βn) I + x (1 - x) (k - (mn - ma) I)`, the
right-hand side of `ε ẋ` in Eq. (12) and of `x′` in Eq. (15).

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (12) and (15). -/
def fastBehaviorRate (P : Params) (ε I x : ℝ) : ℝ :=
  ε * (x * (1 - x) * (P.βa - P.βn) * I) + x * (1 - x) * payoffGap P I

/-- **Solutions of the Poletti model.** `(S, I, x)` solves Eqs. (7)–(9) with imitation rate `ρ`
at every time `t ≥ 0`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (7)–(9). -/
structure IsSolution (P : Params) (ρ : ℝ) (S I x : ℝ → ℝ) : Prop where
  /-- Eq. (7). -/
  hasDerivAt_susceptible : ∀ t, 0 ≤ t → HasDerivAt S (susceptibleRate P (S t) (I t) (x t)) t
  /-- Eq. (8). -/
  hasDerivAt_infected : ∀ t, 0 ≤ t → HasDerivAt I (infectedRate P (S t) (I t) (x t)) t
  /-- Eq. (9). -/
  hasDerivAt_behavior : ∀ t, 0 ≤ t → HasDerivAt x (behaviorRate P ρ (I t) (x t)) t

/-- **Solutions of the fast system.** `(S, I, x)` solves Eqs. (13)–(15) with small parameter `ε`
at every fast time `τ ≥ 0`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (13)–(15). -/
structure IsFastSolution (P : Params) (ε : ℝ) (S I x : ℝ → ℝ) : Prop where
  /-- Eq. (13). -/
  hasDerivAt_susceptible :
    ∀ τ, 0 ≤ τ → HasDerivAt S (ε * susceptibleRate P (S τ) (I τ) (x τ)) τ
  /-- Eq. (14). -/
  hasDerivAt_infected : ∀ τ, 0 ≤ τ → HasDerivAt I (ε * infectedRate P (S τ) (I τ) (x τ)) τ
  /-- Eq. (15). -/
  hasDerivAt_behavior : ∀ τ, 0 ≤ τ → HasDerivAt x (fastBehaviorRate P ε (I τ) (x τ)) τ

/-- **The slow form, Eq. (12).** With `ρ = 1 / ε` for `ε ≠ 0`, multiplying Eq. (9) by `ε` gives the
right-hand side of Eq. (12).

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (9) and (12). -/
theorem mul_behaviorRate_inv (P : Params) {ε : ℝ} (hε : ε ≠ 0) (I x : ℝ) :
    ε * behaviorRate P ε⁻¹ I x = fastBehaviorRate P ε I x := by
  rw [behaviorRate, fastBehaviorRate, mul_add, ← mul_assoc ε ε⁻¹, mul_inv_cancel₀ hε, one_mul]

/-- **Slow time to fast time.** If `(S, I, x)` solves Eqs. (7)–(9) with `ρ = 1 / ε`, `ε > 0`,
then `τ ↦ (S, I, x)(ε τ)` solves the fast system (13)–(15).

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.1. -/
theorem IsSolution.isFastSolution_comp_mul {P : Params} {ε : ℝ} (hε : 0 < ε)
    {S I x : ℝ → ℝ} (h : IsSolution P ε⁻¹ S I x) :
    IsFastSolution P ε (fun τ => S (ε * τ)) (fun τ => I (ε * τ)) (fun τ => x (ε * τ)) := by
  have hc : ∀ τ, HasDerivAt (fun τ => ε * τ) ε τ := fun τ => by
    simpa using (hasDerivAt_id τ).const_mul ε
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · exact ((h.hasDerivAt_susceptible (ε * τ) (by positivity)).comp τ (hc τ)).congr_deriv
      (by ring)
  · exact ((h.hasDerivAt_infected (ε * τ) (by positivity)).comp τ (hc τ)).congr_deriv (by ring)
  · exact ((h.hasDerivAt_behavior (ε * τ) (by positivity)).comp τ (hc τ)).congr_deriv
      (by rw [← mul_behaviorRate_inv P hε.ne']; ring)

/-- **Fast time to slow time.** If `(S, I, x)` solves the fast system (13)–(15) with `ε > 0`,
then `t ↦ (S, I, x)(t / ε)` solves Eqs. (7)–(9) with `ρ = 1 / ε`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.1. -/
theorem IsFastSolution.isSolution_comp_div {P : Params} {ε : ℝ} (hε : 0 < ε)
    {S I x : ℝ → ℝ} (h : IsFastSolution P ε S I x) :
    IsSolution P ε⁻¹ (fun t => S (t / ε)) (fun t => I (t / ε)) (fun t => x (t / ε)) := by
  have hc : ∀ t, HasDerivAt (fun t => t / ε) ε⁻¹ t := fun t => by
    simpa using (hasDerivAt_id t).div_const ε
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact ((h.hasDerivAt_susceptible (t / ε) (by positivity)).comp t (hc t)).congr_deriv
      (by field_simp)
  · exact ((h.hasDerivAt_infected (t / ε) (by positivity)).comp t (hc t)).congr_deriv
      (by field_simp)
  · exact ((h.hasDerivAt_behavior (t / ε) (by positivity)).comp t (hc t)).congr_deriv
      (by rw [← mul_behaviorRate_inv P hε.ne']; field_simp)

/-- **Solutions of the slow limit system.** `(S, I, x)` solves Eqs. (16)–(18) at every time
`t ≥ 0`: the SIR flow with mean transmission rate, constrained to the critical set
`x (1 - x) (k - (mn - ma) I) = 0`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (16)–(18). -/
structure IsSlowLimitSolution (P : Params) (S I x : ℝ → ℝ) : Prop where
  /-- Eq. (16). -/
  hasDerivAt_susceptible : ∀ t, 0 ≤ t → HasDerivAt S (susceptibleRate P (S t) (I t) (x t)) t
  /-- Eq. (17). -/
  hasDerivAt_infected : ∀ t, 0 ≤ t → HasDerivAt I (infectedRate P (S t) (I t) (x t)) t
  /-- Eq. (18). -/
  constraint : ∀ t, 0 ≤ t → x t * (1 - x t) * payoffGap P (I t) = 0

/-- **Solutions of the fast limit system.** `(S, I, x)` solves Eqs. (19)–(21) at every fast time
`τ`: `S` and `I` are frozen and `x′ = x (1 - x) (k - (mn - ma) I)`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (19)–(21). -/
structure IsFastLimitSolution (P : Params) (S I x : ℝ → ℝ) : Prop where
  /-- Eq. (19). -/
  hasDerivAt_susceptible : ∀ τ, HasDerivAt S 0 τ
  /-- Eq. (20). -/
  hasDerivAt_infected : ∀ τ, HasDerivAt I 0 τ
  /-- Eq. (21). -/
  hasDerivAt_behavior : ∀ τ, HasDerivAt x (x τ * (1 - x τ) * payoffGap P (I τ)) τ

/-- **The critical set.** For admissible parameters, `x (1 - x) (k - (mn - ma) I) = 0` iff
`x = 0`, `x = 1` or `I = I_c`: the two sheets and the switching plane.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sects. 4.2–4.3. -/
theorem critical_iff {P : Params} (hP : P.Admissible) {I x : ℝ} :
    x * (1 - x) * payoffGap P I = 0 ↔ x = 0 ∨ x = 1 ∨ I = threshold P := by
  have hgap : payoffGap P I = 0 ↔ I = threshold P := by
    have hm : P.mn - P.ma ≠ 0 := (sub_pos.2 hP.ma_lt_mn).ne'
    rw [payoffGap, threshold, eq_div_iff hm, sub_eq_zero, mul_comm, eq_comm]
  rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, hgap, eq_comm (a := (1 : ℝ)), or_assoc]

/-- On a sheet `x = b` with `b = 0` or `b = 1` the behavior rate vanishes. -/
private theorem sheet_mul (b : ℝ) (hb : b = 0 ∨ b = 1) : b * (1 - b) = 0 := by
  rcases hb with rfl | rfl <;> simp

/-- **The sheets carry SIR flows.** For `b = 0` or `b = 1`, `(S, I)` solves the slow limit system
on the sheet `x = b` iff `(S, I, 1 - S - I)` solves the SIR model with transmission rate
`βn b + βa (1 - b)` (`βa` on `x = 0`, Eqs. (22)–(23); `βn` on `x = 1`, Eqs. (24)–(25)), recovery
rate `γ` and population `1`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (22)–(25). -/
theorem isSlowLimitSolution_const_iff (P : Params) {b : ℝ} (hb : b = 0 ∨ b = 1)
    {S I : ℝ → ℝ} :
    IsSlowLimitSolution P S I (fun _ => b) ↔
      SIR.IsSolution (transmission P b) P.γ 1 S I (fun t => 1 - S t - I t) := by
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · simpa [susceptibleRate] using h.hasDerivAt_susceptible t ht
    · simpa [infectedRate] using h.hasDerivAt_infected t ht
    · have := ((hasDerivAt_const t (1 : ℝ)).sub (h.hasDerivAt_susceptible t ht)).sub
        (h.hasDerivAt_infected t ht)
      convert this using 1
      simp only [susceptibleRate, infectedRate]
      ring
  · intro h
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t _ => ?_⟩
    · simpa [susceptibleRate] using h.hasDerivAt_susceptible t ht
    · simpa [infectedRate] using h.hasDerivAt_infected t ht
    · simp [sheet_mul b hb]

/-- **The sheets carry the same SIR flows for every imitation rate.** For `b = 0` or `b = 1`,
`(S, I, b)` solves Eqs. (7)–(9) iff it solves the slow limit system on the sheet `x = b`: for
`ε > 0` the triangles `x = 0` and `x = 1` carry the same SIR flows.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.3. -/
theorem isSolution_const_iff (P : Params) (ρ : ℝ) {b : ℝ} (hb : b = 0 ∨ b = 1)
    {S I : ℝ → ℝ} :
    IsSolution P ρ S I (fun _ => b) ↔ IsSlowLimitSolution P S I (fun _ => b) := by
  constructor
  · intro h
    exact ⟨h.hasDerivAt_susceptible, h.hasDerivAt_infected, fun t _ => by simp [sheet_mul b hb]⟩
  · intro h
    refine ⟨h.hasDerivAt_susceptible, h.hasDerivAt_infected, fun t _ => ?_⟩
    have hz : behaviorRate P ρ (I t) b = 0 := by
      simp only [behaviorRate, sheet_mul b hb]
      ring
    rw [hz]
    exact hasDerivAt_const t b

/-! ### The fast limit system -/

/-- **Equilibria of the fast limit system.** For admissible parameters a constant state
`(S₀, I₀, x₀)` solves Eqs. (19)–(21) iff `x₀ = 0`, `x₀ = 1` or `I₀ = I_c`: the triangles `x = 0`
and `x = 1` and the plane `I = I_c` consist of equilibria.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.2. -/
theorem isFastLimitSolution_const_iff {P : Params} (hP : P.Admissible) {S₀ I₀ x₀ : ℝ} :
    IsFastLimitSolution P (fun _ => S₀) (fun _ => I₀) (fun _ => x₀) ↔
      x₀ = 0 ∨ x₀ = 1 ∨ I₀ = threshold P := by
  rw [← critical_iff hP]
  constructor
  · intro h
    exact (h.hasDerivAt_behavior 0).unique (hasDerivAt_const 0 x₀)
  · intro h
    refine ⟨fun τ => hasDerivAt_const τ S₀, fun τ => hasDerivAt_const τ I₀, fun τ => ?_⟩
    rw [h]
    exact hasDerivAt_const τ x₀

/-- Frequency dynamics `x′ = x (1 - x) q` with constant `q > 0` and `x 0 > 0` converge to `1`. -/
private theorem tendsto_one_of_logistic {q : ℝ} (hq : 0 < q) {x : ℝ → ℝ}
    (hx : ∀ τ, 0 ≤ τ → HasDerivAt x (x τ * (1 - x τ) * q) τ) (h0 : 0 < x 0) :
    Tendsto x atTop (𝓝 1) := by
  have heq : ∀ τ, 0 ≤ τ → x τ = Logistic.logistic q 1 (x 0) τ := fun τ hτ =>
    Logistic.eqOn_logistic_of_hasDerivWithinAt (T := τ) one_pos h0 hq.le
      (fun s hs => (hx s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hx s hs.1).hasDerivWithinAt.congr_deriv (by rw [div_one]; ring)) rfl
      ⟨hτ, le_rfl⟩
  exact (Logistic.tendsto_logistic_atTop hq h0).congr'
    ((eventually_ge_atTop 0).mono fun τ hτ => (heq τ hτ).symm)

/-- Frequency dynamics `x′ = x (1 - x) q` with constant `q` and `x 0 ∈ (0, 1)` converge to `1`
if `q > 0` and to `0` if `q < 0`. -/
private theorem tendsto_of_logistic {q : ℝ} {x : ℝ → ℝ}
    (hx : ∀ τ, 0 ≤ τ → HasDerivAt x (x τ * (1 - x τ) * q) τ) (h0 : 0 < x 0) (h1 : x 0 < 1) :
    (0 < q → Tendsto x atTop (𝓝 1)) ∧ (q < 0 → Tendsto x atTop (𝓝 0)) := by
  refine ⟨fun hq => tendsto_one_of_logistic hq hx h0, fun hq => ?_⟩
  have hy : ∀ τ, 0 ≤ τ →
      HasDerivAt (fun τ => 1 - x τ) ((1 - x τ) * (1 - (1 - x τ)) * (-q)) τ :=
    fun τ hτ => ((hasDerivAt_const τ (1 : ℝ)).sub (hx τ hτ)).congr_deriv (by ring)
  have := (tendsto_one_of_logistic (neg_pos.2 hq) hy (by linarith)).const_sub 1
  simpa using this

/-- Along a solution of the fast limit system with `x 0 ∈ (0, 1)`, `x` tends to `1` forward and
to `0` backward when `k - (mn - ma) I > 0`, and the reverse when it is negative. -/
private theorem IsFastLimitSolution.tendsto_aux {P : Params} {S I x : ℝ → ℝ}
    (h : IsFastLimitSolution P S I x) (h0 : 0 < x 0) (h1 : x 0 < 1) :
    (0 < payoffGap P (I 0) → Tendsto x atTop (𝓝 1) ∧ Tendsto x atBot (𝓝 0)) ∧
      (payoffGap P (I 0) < 0 → Tendsto x atTop (𝓝 0) ∧ Tendsto x atBot (𝓝 1)) := by
  have hI : ∀ τ, I τ = I 0 := fun τ =>
    is_const_of_deriv_eq_zero (fun τ => (h.hasDerivAt_infected τ).differentiableAt)
      (fun τ => (h.hasDerivAt_infected τ).deriv) τ 0
  set q := payoffGap P (I 0)
  have hx : ∀ τ, HasDerivAt x (x τ * (1 - x τ) * q) τ := fun τ => by
    simpa [hI τ] using h.hasDerivAt_behavior τ
  have hy : ∀ τ, 0 ≤ τ →
      HasDerivAt (fun τ => x (-τ)) (x (-τ) * (1 - x (-τ)) * (-q)) τ := fun τ _ =>
    ((hx (-τ)).comp τ (hasDerivAt_neg τ)).congr_deriv (by ring)
  have hf := tendsto_of_logistic (fun τ _ => hx τ) h0 h1
  have hb := tendsto_of_logistic hy (by simpa using h0) (by simpa using h1)
  have back : ∀ {c : ℝ}, Tendsto (fun τ => x (-τ)) atTop (𝓝 c) → Tendsto x atBot (𝓝 c) :=
    fun hc => by simpa [Function.comp_def] using hc.comp tendsto_neg_atBot_atTop
  exact ⟨fun hq => ⟨hf.1 hq, back (hb.2 (neg_neg_iff_pos.2 hq))⟩,
    fun hq => ⟨hf.2 hq, back (hb.1 (neg_pos.2 hq))⟩⟩

/-- **Fast jumps toward normal behavior.** For admissible parameters, along a solution of the
fast limit system with `I < I_c` and `0 < x 0 < 1`, `x(τ) → 1` as `τ → ∞` and `x(τ) → 0` as
`τ → -∞`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.2. -/
theorem IsFastLimitSolution.tendsto_of_lt_threshold {P : Params} (hP : P.Admissible)
    {S I x : ℝ → ℝ} (h : IsFastLimitSolution P S I x) (h0 : 0 < x 0) (h1 : x 0 < 1)
    (hI : I 0 < threshold P) : Tendsto x atTop (𝓝 1) ∧ Tendsto x atBot (𝓝 0) :=
  (h.tendsto_aux h0 h1).1 (hP.payoffGap_pos_iff.2 hI)

/-- **Fast jumps toward altered behavior.** For admissible parameters, along a solution of the
fast limit system with `I > I_c` and `0 < x 0 < 1`, `x(τ) → 0` as `τ → ∞` and `x(τ) → 1` as
`τ → -∞`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.2. -/
theorem IsFastLimitSolution.tendsto_of_threshold_lt {P : Params} (hP : P.Admissible)
    {S I x : ℝ → ℝ} (h : IsFastLimitSolution P S I x) (h0 : 0 < x 0) (h1 : x 0 < 1)
    (hI : threshold P < I 0) : Tendsto x atTop (𝓝 0) ∧ Tendsto x atBot (𝓝 1) :=
  (h.tendsto_aux h0 h1).2 (hP.payoffGap_neg_iff.2 hI)

/-- **Normal eigenvalues of the sheets.** The fast limit field `x ↦ x (1 - x) (k - (mn - ma) I)`
has derivative `k - (mn - ma) I` at `x = 0` and `-(k - (mn - ma) I)` at `x = 1`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 6.1. -/
theorem hasDerivAt_fastLimitField (P : Params) (I : ℝ) :
    HasDerivAt (fun x => x * (1 - x) * payoffGap P I) (payoffGap P I) 0 ∧
      HasDerivAt (fun x => x * (1 - x) * payoffGap P I) (-payoffGap P I) 1 := by
  have h : ∀ y : ℝ, HasDerivAt (fun x => x * (1 - x) * payoffGap P I)
      ((1 * (1 - y) + y * (0 - 1)) * payoffGap P I) y := fun y =>
    (((hasDerivAt_id y).mul ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y))).mul_const
      (payoffGap P I))
  exact ⟨(h 0).congr_deriv (by ring), (h 1).congr_deriv (by ring)⟩

/-- **Normal attraction and repulsion.** For admissible parameters the sheet `x = 0` is normally
attracting (negative normal eigenvalue) iff `I > I_c`, and the sheet `x = 1` iff `I < I_c`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sects. 4.2 and 6.1. -/
theorem deriv_fastLimitField_neg_iff {P : Params} (hP : P.Admissible) (I : ℝ) :
    (deriv (fun x => x * (1 - x) * payoffGap P I) 0 < 0 ↔ threshold P < I) ∧
      (deriv (fun x => x * (1 - x) * payoffGap P I) 1 < 0 ↔ I < threshold P) := by
  rw [(hasDerivAt_fastLimitField P I).1.deriv, (hasDerivAt_fastLimitField P I).2.deriv,
    neg_lt_zero]
  exact ⟨hP.payoffGap_neg_iff, hP.payoffGap_pos_iff⟩

/-! ### Slow flows on the sheets -/

/-- **The slow flow on a sheet exists.** For `γ ≥ 0`, `b = 0` or `b = 1` and a state in the
triangle `S, I ≥ 0`, `S + I ≤ 1`, the slow limit system on `x = b` has a solution from it.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sects. 2 and 4.3. -/
theorem exists_isSlowLimitSolution_const (P : Params) (hγ : 0 ≤ P.γ) {b : ℝ}
    (hb : b = 0 ∨ b = 1) {S₀ I₀ : ℝ} (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hSI : S₀ + I₀ ≤ 1) :
    ∃ S I : ℝ → ℝ, IsSlowLimitSolution P S I (fun _ => b) ∧ S 0 = S₀ ∧ I 0 = I₀ := by
  obtain ⟨S, I, R, h, hS, hI, -⟩ := SIR.exists_isSolution_nonneg (β := transmission P b)
    (N := 1) hγ hS₀ hI₀ (R₀ := 1 - S₀ - I₀) (by linarith)
  refine ⟨S, I, ⟨fun t ht => ?_, fun t ht => ?_, fun t _ => by simp [sheet_mul b hb]⟩, hS, hI⟩
  · simpa [susceptibleRate] using h.hasDerivAt_susceptible t ht
  · simpa [infectedRate] using h.hasDerivAt_infected t ht

/-- **The slow flow on a sheet is unique.** Two solutions of the slow limit system on `x = b`
(`b = 0` or `b = 1`) with the same initial state agree at every `t ≥ 0`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.3. -/
theorem IsSlowLimitSolution.eq_of_initial {P : Params} {b : ℝ} (hb : b = 0 ∨ b = 1)
    {S I S' I' : ℝ → ℝ} (h : IsSlowLimitSolution P S I (fun _ => b))
    (h' : IsSlowLimitSolution P S' I' (fun _ => b)) (hS : S 0 = S' 0) (hI : I 0 = I' 0)
    {t : ℝ} (ht : 0 ≤ t) : S t = S' t ∧ I t = I' t := by
  have := ((isSlowLimitSolution_const_iff P hb).1 h).eq_of_initial
    ((isSlowLimitSolution_const_iff P hb).1 h') hS hI (by simp [hS, hI]) ht
  exact ⟨this.1, this.2.1⟩

/-- **The epidemic ends on a sheet.** On `x = b` (`b = 0` or `b = 1`) with nonnegative
transmission rate, `γ > 0` and a state in the triangle, `S(t)` converges and `I(t) → 0`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 2. -/
theorem IsSlowLimitSolution.exists_tendsto {P : Params} {b : ℝ} (hb : b = 0 ∨ b = 1)
    (hβ : 0 ≤ transmission P b) (hγ : 0 < P.γ) {S I : ℝ → ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => b)) (hS₀ : 0 ≤ S 0) (hI₀ : 0 ≤ I 0)
    (hSI : S 0 + I 0 ≤ 1) : ∃ Sf, Tendsto S atTop (𝓝 Sf) ∧ Tendsto I atTop (𝓝 0) := by
  obtain ⟨Sf, -, hS, hI, -⟩ := ((isSlowLimitSolution_const_iff P hb).1 h).tendsto_final_size hβ
    hγ zero_le_one hS₀ hI₀ (by linarith)
  exact ⟨Sf, hS, hI⟩

/-- **The SIR first integral** `I + S - (γ / β) log S` of Eqs. (6) and (26).

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (6) and (26). -/
noncomputable def orbitConstant (β γ S I : ℝ) : ℝ := I + S - γ / β * Real.log S

/-- **The SIR orbit as a graph** `I(S) = v₀ - S + (γ / β) log S`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (26)–(28). -/
noncomputable def orbitInfected (β γ v₀ S : ℝ) : ℝ := v₀ - S + γ / β * Real.log S

/-- **Conservation along a sheet, Eq. (26).** On `x = b` with nonzero transmission rate
`β = βn b + βa (1 - b)`, if `S > 0` on `[0, ∞)` then `I + S - (γ / β) log S` is constant there.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (6), (26) and (28). -/
theorem IsSlowLimitSolution.orbitConstant_eq {P : Params} {b : ℝ}
    (hβ : transmission P b ≠ 0) {S I : ℝ → ℝ} (h : IsSlowLimitSolution P S I (fun _ => b))
    (hS : ∀ t, 0 ≤ t → 0 < S t) {t : ℝ} (ht : 0 ≤ t) :
    orbitConstant (transmission P b) P.γ (S t) (I t) =
      orbitConstant (transmission P b) P.γ (S 0) (I 0) := by
  have hd : ∀ s, 0 ≤ s →
      HasDerivAt (fun s => orbitConstant (transmission P b) P.γ (S s) (I s)) 0 s := by
    intro s hs
    have := ((h.hasDerivAt_infected s hs).add (h.hasDerivAt_susceptible s hs)).sub
      (((h.hasDerivAt_susceptible s hs).log (hS s hs).ne').const_mul (P.γ / transmission P b))
    refine this.congr_deriv ?_
    have := (hS s hs).ne'
    simp only [susceptibleRate, infectedRate]
    field_simp
    ring
  exact constant_of_has_deriv_right_zero (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

/-- Positivity, monotonicity and the SIR bridge along a sheet: the facts every entry–exit argument
uses. -/
private theorem sheet_facts {P : Params} {b : ℝ} (hb : b = 0 ∨ b = 1)
    (hβ : 0 ≤ transmission P b) (hγ : 0 ≤ P.γ) {S I : ℝ → ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => b)) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0)
    (hSI : S 0 + I 0 ≤ 1) :
    (∀ t, 0 ≤ t → 0 < S t) ∧ (∀ t, 0 ≤ t → 0 < I t) ∧ (∀ t, 0 ≤ t → S t ≤ S 0) := by
  have hs := (isSlowLimitSolution_const_iff P hb).1 h
  have hR : (0 : ℝ) ≤ 1 - S 0 - I 0 := by linarith
  refine ⟨fun t ht => (hs.susceptible_pos_iff ht).2 hS₀, fun t ht => (hs.infected_pos_iff ht).2 hI₀,
    fun t ht => ?_⟩
  exact hs.antitoneOn_susceptible hβ hγ zero_le_one hS₀.le hI₀.le hR (mem_Ici.2 le_rfl)
    (mem_Ici.2 ht) ht

/-- **Change of variables along a sheet, second forms of Eqs. (27) and (29).** On `x = b`
(`b = 0` or `b = 1`) with transmission rate `β = βn b + βa (1 - b) > 0`, `γ ≥ 0`, and a start with
`S 0 > 0`, `I 0 > 0`, `S 0 + I 0 ≤ 1`, for every continuous `f` and `t₁ ≥ 0`,
`∫₀^{t₁} f(I(t)) dt = ∫_{S(0)}^{S(t₁)} f(I(S)) / (-β S I(S)) dS`, where
`I(S) = v₀ - S + (γ / β) log S` is the orbit through the start: substitute `dS = -β S I dt`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (26)–(29). -/
theorem IsSlowLimitSolution.integral_comp_infected_eq {P : Params} {b : ℝ} (hb : b = 0 ∨ b = 1)
    (hβ : 0 < transmission P b) (hγ : 0 ≤ P.γ) {S I : ℝ → ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => b)) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0)
    (hSI : S 0 + I 0 ≤ 1) {f : ℝ → ℝ} (hf : Continuous f) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    ∫ t in (0 : ℝ)..t₁, f (I t) =
      ∫ s in S 0..S t₁,
        f (orbitInfected (transmission P b) P.γ (orbitConstant (transmission P b) P.γ (S 0) (I 0))
          s) /
        (-(transmission P b * s * orbitInfected (transmission P b) P.γ
          (orbitConstant (transmission P b) P.γ (S 0) (I 0)) s)) := by
  obtain ⟨hSp, hIp, -⟩ := sheet_facts hb hβ.le hγ h hS₀ hI₀ hSI
  set β := transmission P b
  set v₀ := orbitConstant β P.γ (S 0) (I 0)
  set J := orbitInfected β P.γ v₀
  have hJ : ∀ t, 0 ≤ t → J (S t) = I t := fun t ht => by
    have := h.orbitConstant_eq hβ.ne' hSp ht
    simp only [J, v₀, orbitInfected, orbitConstant] at this ⊢
    linarith
  have hIcc : uIcc 0 t₁ = Icc 0 t₁ := uIcc_of_le ht₁
  have hderiv : ∀ t ∈ uIcc 0 t₁, HasDerivAt S (-(β * S t * I t)) t := fun t ht => by
    rw [hIcc] at ht
    simpa [susceptibleRate, β] using h.hasDerivAt_susceptible t ht.1
  have hcont : ContinuousOn (fun t => -(β * S t * I t)) (uIcc 0 t₁) := fun t ht => by
    rw [hIcc] at ht
    exact (((continuousAt_const.mul (h.hasDerivAt_susceptible t ht.1).continuousAt).mul
      (h.hasDerivAt_infected t ht.1).continuousAt).neg).continuousWithinAt
  have himg : ∀ s ∈ S '' uIcc 0 t₁, 0 < s ∧ 0 < J s := by
    rintro s ⟨t, ht, rfl⟩
    rw [hIcc] at ht
    exact ⟨hSp t ht.1, (hJ t ht.1).symm ▸ hIp t ht.1⟩
  have hJc : ContinuousOn J (S '' uIcc 0 t₁) :=
    ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul
      (Real.continuousOn_log.mono fun s hs => (himg s hs).1.ne')))
  have hg : ContinuousOn (fun s => f (J s) / (-(β * s * J s))) (S '' uIcc 0 t₁) :=
    (hf.comp_continuousOn hJc).div ((continuousOn_const.mul continuousOn_id).mul hJc).neg
      fun s hs => by
        have hs' := himg s hs
        have : 0 < β * s * J s := mul_pos (mul_pos hβ hs'.1) hs'.2
        linarith
  rw [← intervalIntegral.integral_comp_mul_deriv' hderiv hcont hg]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [hIcc] at ht
  have hpos : 0 < β * S t * I t := mul_pos (mul_pos hβ (hSp t ht.1)) (hIp t ht.1)
  simp only [Function.comp, hJ t ht.1]
  rw [div_mul_cancel₀ _ (neg_ne_zero.2 hpos.ne')]

/-! ### Entry–exit integrals -/

/-- **Entry–exit integral of the sheet `x = 0`**, the first form of Eq. (27):
`I₀ = ∫₀^{t₁} (k - (mn - ma) I(t)) dt` along a slow orbit `(S(t), I(t))` on `x = 0`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eq. (27). -/
noncomputable def entryExitAltered (P : Params) (I : ℝ → ℝ) (t₁ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..t₁, payoffGap P (I t)

/-- **Entry–exit integral of the sheet `x = 1`**, the first form of Eq. (29):
`I₁ = -∫₀^{t₁} (k - (mn - ma) I(t)) dt` along a slow orbit `(S(t), I(t))` on `x = 1`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eq. (29). -/
noncomputable def entryExitNormal (P : Params) (I : ℝ → ℝ) (t₁ : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..t₁, payoffGap P (I t)

/-- **The two entry–exit integrals differ by a sign**, so they vanish at the same times.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (27) and (29). -/
theorem entryExitNormal_eq_neg (P : Params) (I : ℝ → ℝ) (t₁ : ℝ) :
    entryExitNormal P I t₁ = -entryExitAltered P I t₁ := rfl

/-- **Second form of Eq. (27).** For admissible parameters, along a slow orbit on `x = 0` from
`(S 0, I 0)` with `S 0 > 0`, `I 0 > 0`, `S 0 + I 0 ≤ 1` and for `t₁ ≥ 0`,
`I₀ = ∫_{S(0)}^{S(t₁)} (k - (mn - ma) I(S)) / (-βa S I(S)) dS`, with
`I(S) = v₀ - S + (γ / βa) log S` the orbit through the start.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (26)–(27). -/
theorem IsSlowLimitSolution.entryExitAltered_eq {P : Params} (hP : P.Admissible) {S I : ℝ → ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => 0)) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0)
    (hSI : S 0 + I 0 ≤ 1) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    entryExitAltered P I t₁ =
      ∫ s in S 0..S t₁, payoffGap P (orbitInfected P.βa P.γ (orbitConstant P.βa P.γ (S 0) (I 0)) s)
        / (-(P.βa * s * orbitInfected P.βa P.γ (orbitConstant P.βa P.γ (S 0) (I 0)) s)) := by
  have := h.integral_comp_infected_eq (Or.inl rfl) (by simpa using hP.βa_pos) hP.γ_pos.le hS₀ hI₀
    hSI (f := payoffGap P) (by unfold payoffGap; fun_prop) ht₁
  rw [entryExitAltered]
  simpa using this

/-- **Second form of Eq. (29).** For admissible parameters, along a slow orbit on `x = 1` from
`(S 0, I 0)` with `S 0 > 0`, `I 0 > 0`, `S 0 + I 0 ≤ 1` and for `t₁ ≥ 0`,
`I₁ = ∫_{S(0)}^{S(t₁)} (k - (mn - ma) I(S)) / (βn S I(S)) dS`, with
`I(S) = v₀ - S + (γ / βn) log S` the orbit through the start.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Eqs. (28)–(29). -/
theorem IsSlowLimitSolution.entryExitNormal_eq {P : Params} (hP : P.Admissible) {S I : ℝ → ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => 1)) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0)
    (hSI : S 0 + I 0 ≤ 1) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    entryExitNormal P I t₁ =
      ∫ s in S 0..S t₁, payoffGap P (orbitInfected P.βn P.γ (orbitConstant P.βn P.γ (S 0) (I 0)) s)
        / (P.βn * s * orbitInfected P.βn P.γ (orbitConstant P.βn P.γ (S 0) (I 0)) s) := by
  have hβn : 0 < P.βn := hP.γ_pos.trans hP.γ_lt_βn
  have := h.integral_comp_infected_eq (Or.inr rfl) (by simpa using hβn) hP.γ_pos.le hS₀ hI₀
    hSI (f := payoffGap P) (by unfold payoffGap; fun_prop) ht₁
  rw [entryExitNormal, this, ← intervalIntegral.integral_neg]
  simp [div_neg]

/-- Along a slow orbit on `x = 0` (admissible parameters, start with `S 0 > 0`, `I 0 > 0`,
`S 0 + I 0 ≤ 1`), the integrand `t ↦ k - (mn - ma) I(t)` of `I₀` is continuous and strictly
increasing on `[0, ∞)`, and its running integral tends to `∞`. -/
private theorem altered_aux {P : Params} (hP : P.Admissible) {S I : ℝ → ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => 0)) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0)
    (hSI : S 0 + I 0 ≤ 1) :
    ContinuousOn (fun t => payoffGap P (I t)) (Ici 0) ∧
      StrictMonoOn (fun t => payoffGap P (I t)) (Ici 0) ∧
      Tendsto (fun t => ∫ s in (0 : ℝ)..t, payoffGap P (I s)) atTop atTop := by
  have hβa := hP.βa_pos
  have hγ := hP.γ_pos
  have hβγ := hP.βa_lt_γ
  obtain ⟨hSp, hIp, hSle⟩ :=
    sheet_facts (Or.inl rfl) (by simpa using hβa.le) hγ.le h hS₀ hI₀ hSI
  have hS1 : S 0 < 1 := by linarith
  set a := P.γ - P.βa * S 0 with ha_def
  have ha : 0 < a := by nlinarith
  have hc : 0 < P.mn - P.ma := sub_pos.2 hP.ma_lt_mn
  have hId : ∀ t, 0 ≤ t → HasDerivAt I ((P.βa * S t - P.γ) * I t) t := fun t ht =>
    (h.hasDerivAt_infected t ht).congr_deriv (by simp [infectedRate]; ring)
  have hIdle : ∀ t, 0 ≤ t → (P.βa * S t - P.γ) * I t ≤ -(a * I t) := fun t ht => by
    have h1 : P.βa * S t ≤ P.βa * S 0 := mul_le_mul_of_nonneg_left (hSle t ht) hβa.le
    have h2 : (P.βa * S t - P.γ) * I t ≤ (P.βa * S 0 - P.γ) * I t :=
      mul_le_mul_of_nonneg_right (by linarith) (hIp t ht).le
    have e : -(a * I t) = (P.βa * S 0 - P.γ) * I t := by rw [ha_def]; ring
    linarith
  have hIcont : ContinuousOn I (Ici 0) := fun t ht => (hId t ht).continuousAt.continuousWithinAt
  have hSIcont : ContinuousOn (fun s => (P.βa * S s - P.γ) * I s) (Ici 0) := fun t ht =>
    (((continuousAt_const.mul (h.hasDerivAt_susceptible t ht).continuousAt).sub
      continuousAt_const).mul (hId t ht).continuousAt).continuousWithinAt
  have hanti : StrictAntiOn I (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hIcont fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hId t ht.le).deriv]
    have := hIdle t ht.le
    have := hIp t ht.le
    nlinarith
  refine ⟨continuousOn_const.sub (continuousOn_const.mul hIcont), fun u hu v hv huv => ?_, ?_⟩
  · have := hanti hu hv huv
    simp only [payoffGap]
    nlinarith
  · have hbound : ∀ t, 0 ≤ t → P.k * t + -((P.mn - P.ma) * (I 0 / a)) ≤
        ∫ s in (0 : ℝ)..t, payoffGap P (I s) := by
      intro t ht
      have hIint : IntervalIntegrable I volume 0 t :=
        (hIcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
      have hDint : IntervalIntegrable (fun s => (P.βa * S s - P.γ) * I s) volume 0 t :=
        (hSIcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
      have hftc : ∫ s in (0 : ℝ)..t, (P.βa * S s - P.γ) * I s = I t - I 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => hId s (by rw [uIcc_of_le ht] at hs; exact hs.1)) hDint
      have hmono : ∫ s in (0 : ℝ)..t, a * I s ≤
          ∫ s in (0 : ℝ)..t, -((P.βa * S s - P.γ) * I s) :=
        intervalIntegral.integral_mono_on ht (hIint.const_mul a) hDint.neg
          (fun s hs => by linarith [hIdle s hs.1])
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hftc] at hmono
      have hIt := hIp t ht
      have hint : ∫ s in (0 : ℝ)..t, I s ≤ I 0 / a := by
        rw [le_div_iff₀ ha]
        nlinarith
      have heq : ∫ s in (0 : ℝ)..t, payoffGap P (I s) =
          P.k * t - (P.mn - P.ma) * ∫ s in (0 : ℝ)..t, I s := by
        simp only [payoffGap]
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hIint.const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
        simp only [sub_zero, smul_eq_mul]
        ring
      rw [heq]
      nlinarith
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono hbound)
      (tendsto_atTop_add_const_right atTop _ (tendsto_id.const_mul_atTop hP.k_pos))

/-- **Proposition 1: exactly one exit time from `x = 0`.** For admissible parameters, along a slow
orbit on `x = 0` from `(S 0, I 0)` with `S 0 > 0`, `S 0 + I 0 ≤ 1` and `I 0 > I_c`, there is
exactly one `t₁ > 0` at which the entry–exit integral `I₀` vanishes.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Proposition 1 (Sect. 4.4) and its proof
in Sect. 6.2. -/
theorem existsUnique_entryExitAltered_eq_zero {P : Params} (hP : P.Admissible) {S I : ℝ → ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => 0)) (hS₀ : 0 < S 0) (hSI : S 0 + I 0 ≤ 1)
    (hI₀ : threshold P < I 0) : ∃! t₁, 0 < t₁ ∧ entryExitAltered P I t₁ = 0 := by
  obtain ⟨hc, hm, ht⟩ := altered_aux hP h hS₀ (hP.threshold_mem_Ioo.1.trans hI₀) hSI
  exact MathlibExt.RunningIntegralZero.existsUnique_pos_integral_eq_zero hc hm
    (hP.payoffGap_neg_iff.2 hI₀) ht

/-- **The exit point lies below the threshold.** For admissible parameters, along a slow orbit on
`x = 0` from `(S 0, I 0)` with `S 0 > 0`, `I 0 > 0` and `S 0 + I 0 ≤ 1`, at every `t₁ > 0` where
`I₀` vanishes, `I(t₁) < I_c`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.4 (after Proposition 1). -/
theorem infected_lt_threshold_of_entryExitAltered_eq_zero {P : Params} (hP : P.Admissible)
    {S I : ℝ → ℝ} (h : IsSlowLimitSolution P S I (fun _ => 0)) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0)
    (hSI : S 0 + I 0 ≤ 1) {t₁ : ℝ} (ht₁ : 0 < t₁) (h₀ : entryExitAltered P I t₁ = 0) :
    I t₁ < threshold P := by
  obtain ⟨hc, hm, -⟩ := altered_aux hP h hS₀ hI₀ hSI
  rw [entryExitAltered] at h₀
  exact hP.payoffGap_pos_iff.1 (MathlibExt.RunningIntegralZero.pos_of_integral_eq_zero
    (q := fun t => payoffGap P (I t)) ht₁ (hc.mono Icc_subset_Ici_self)
    (hm.mono Icc_subset_Ici_self) h₀)

/-- **No exit from `x = 1` below the peak.** For admissible parameters, along a slow orbit on
`x = 1` from `(S 0, I 0)` with `S 0 > 0`, `I 0 > 0`, `S 0 + I 0 ≤ 1`, `I 0 < I_c` and
`βn S 0 ≤ γ`, the entry–exit integral `I₁` is negative at every `t > 0`, so it never vanishes; in
a singular orbit such an arc is the final one, along which `I(t) → 0`
(`IsSlowLimitSolution.exists_tendsto`).

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.5 (the set `V₋`). -/
theorem IsSlowLimitSolution.entryExitNormal_neg {P : Params} (hP : P.Admissible) {S I : ℝ → ℝ}
    (h : IsSlowLimitSolution P S I (fun _ => 1)) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0)
    (hSI : S 0 + I 0 ≤ 1) (hIc : I 0 < threshold P) (hS : P.βn * S 0 ≤ P.γ) {t : ℝ}
    (ht : 0 < t) : entryExitNormal P I t < 0 := by
  have hβn : 0 < P.βn := hP.γ_pos.trans hP.γ_lt_βn
  obtain ⟨hSp, hIp, hSle⟩ :=
    sheet_facts (Or.inr rfl) (by simpa using hβn.le) hP.γ_pos.le h hS₀ hI₀ hSI
  have hId : ∀ t, 0 ≤ t → HasDerivAt I ((P.βn * S t - P.γ) * I t) t := fun t ht =>
    (h.hasDerivAt_infected t ht).congr_deriv (by simp [infectedRate]; ring)
  have hIcont : ContinuousOn I (Ici 0) := fun t ht => (hId t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn I (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hIcont
      (fun s hs => (hId s (by rw [interior_Ici] at hs; exact hs.le)).differentiableAt
        |>.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hId s hs.le).deriv]
    have h1 : P.βn * S s ≤ P.βn * S 0 := mul_le_mul_of_nonneg_left (hSle s hs.le) hβn.le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hIp s hs.le).le
  have hpos : 0 < ∫ s in (0 : ℝ)..t, payoffGap P (I s) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuousOn_const.sub (continuousOn_const.mul hIcont)).mono Icc_subset_Ici_self
        |>.intervalIntegrable_of_Icc ht.le)
      (fun s hs => hP.payoffGap_pos_iff.2
        ((hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hs.1.le) hs.1.le).trans_lt hIc)) ht
  rw [entryExitNormal]
  linarith

/-! ### Singular orbits -/

/-- **Sheet of the `j`-th slow arc.** A singular orbit from `(S₀, I₀, x₀)` first jumps to `x = 1`
when `I₀ < I_c` and to `x = 0` when `I₀ > I_c`, and its slow arcs then alternate between the
sheets: the `j`-th arc lies on `x = 1` iff `j` is even exactly when `I₀ < I_c` (at `I₀ = I_c`, where
the source builds no singular orbit, the first arc is put on `x = 0`).

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.6. -/
noncomputable def sheet (P : Params) (I₀ : ℝ) (j : ℕ) : ℝ :=
  if (Even j ↔ I₀ < threshold P) then 1 else 0

/-- **Arcs lie on the sheets.** Every value of `sheet` is `0` or `1`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.6. -/
theorem sheet_eq_zero_or_one (P : Params) (I₀ : ℝ) (j : ℕ) :
    sheet P I₀ j = 0 ∨ sheet P I₀ j = 1 := by
  unfold sheet
  split_ifs <;> simp

/-- **Exit time.** `t₁` is the first positive time at which the entry–exit integral
`∫₀^{t₁} (k - (mn - ma) I(t)) dt` along `I` vanishes. Up to sign this integral is `I₀` on `x = 0`
and `I₁` on `x = 1` (`entryExitNormal_eq_neg`), so both sheets use the same zeros.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sects. 4.4–4.6. -/
def IsExitTime (P : Params) (I : ℝ → ℝ) (t₁ : ℝ) : Prop :=
  0 < t₁ ∧ entryExitAltered P I t₁ = 0 ∧ ∀ s ∈ Ioo 0 t₁, entryExitAltered P I s ≠ 0

/-- **Singular orbit from `(S₀, I₀, x₀)`.** Arcs `(S j, I j)`, `j ≤ n`, with exit times `τ j`:
arc `j` is a slow orbit on the sheet `x = sheet P I₀ j`, the first arc starts at `(S₀, I₀)`,
each arc `j < n` leaves its sheet at its exit time `τ j` and arc `j + 1` starts at that exit point,
and the final arc `n` lies on `x = 1` and never leaves it. Joined by fast jumps in `x`, these arcs
form the singular orbit of Sect. 4.6 that terminates after finitely many steps when no arc exits
at `I = I_c` (case 2b, where the source's construction stops; Theorem 1 assumes this).

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.6. -/
structure IsSingularOrbit (P : Params) (S₀ I₀ : ℝ) (n : ℕ) (S I : ℕ → ℝ → ℝ) (τ : ℕ → ℝ) :
    Prop where
  /-- Every arc is a slow orbit on its sheet. -/
  isSlowLimitSolution : ∀ j ≤ n, IsSlowLimitSolution P (S j) (I j) (fun _ => sheet P I₀ j)
  /-- The first arc starts at `(S₀, I₀)`. -/
  start : S 0 0 = S₀ ∧ I 0 0 = I₀
  /-- Each arc `j < n` leaves its sheet at its exit time `τ j`. -/
  isExitTime : ∀ j < n, IsExitTime P (I j) (τ j)
  /-- Arc `j + 1` starts at the exit point of arc `j`. -/
  succ : ∀ j < n, S (j + 1) 0 = S j (τ j) ∧ I (j + 1) 0 = I j (τ j)
  /-- The final arc lies on `x = 1`. -/
  sheet_last : sheet P I₀ n = 1
  /-- The final arc never leaves its sheet. -/
  last_ne_zero : ∀ s, 0 < s → entryExitAltered P (I n) s ≠ 0

/-- **The singular orbit as a set** in `(S, I, x)` space: the first fast jump from `(S₀, I₀, x₀)`
to the first sheet, the slow arcs `j < n` up to their exit times, the fast jumps across
`0 ≤ x ≤ 1` at their exit points, and the final slow arc on `x = 1` for all `t ≥ 0`.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sect. 4.6. -/
noncomputable def singularOrbitSet (P : Params) (S₀ I₀ x₀ : ℝ) (n : ℕ) (S I : ℕ → ℝ → ℝ)
    (τ : ℕ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  segment ℝ (S₀, I₀, x₀) (S₀, I₀, sheet P I₀ 0) ∪
    (⋃ j < n, (fun t => (S j t, I j t, sheet P I₀ j)) '' Icc 0 (τ j)) ∪
    (⋃ j < n, segment ℝ (S j (τ j), I j (τ j), 0) (S j (τ j), I j (τ j), 1)) ∪
    (fun t => (S n t, I n t, 1)) '' Ici 0

/-- **A singular orbit with no switch.** For admissible parameters and a start `(S₀, I₀)` with
`S₀ > 0`, `I₀ > 0`, `S₀ + I₀ ≤ 1`, `I₀ < I_c` and `βn S₀ ≤ γ`, there is a singular orbit with no
switch: one fast jump to `x = 1` followed by the slow orbit there, which never leaves the sheet.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sects. 4.5–4.6. -/
theorem exists_isSingularOrbit_zero {P : Params} (hP : P.Admissible) {S₀ I₀ : ℝ} (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) (hSI : S₀ + I₀ ≤ 1) (hIc : I₀ < threshold P) (hS : P.βn * S₀ ≤ P.γ) :
    ∃ (S I : ℕ → ℝ → ℝ) (τ : ℕ → ℝ), IsSingularOrbit P S₀ I₀ 0 S I τ := by
  have h1 : sheet P I₀ 0 = 1 := by simp [sheet, hIc]
  obtain ⟨S, I, h, hS0, hI0⟩ :=
    exists_isSlowLimitSolution_const P hP.γ_pos.le (Or.inr rfl) hS₀.le hI₀.le hSI
  refine ⟨fun _ => S, fun _ => I, fun _ => 0, ⟨fun j hj => ?_, ⟨hS0, hI0⟩,
    fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j), h1,
    fun s hs => ?_⟩⟩
  · rw [Nat.le_zero.1 hj, h1]
    exact h
  · have := h.entryExitNormal_neg hP (hS0 ▸ hS₀) (hI0 ▸ hI₀) (by rw [hS0, hI0]; exact hSI)
      (hI0 ▸ hIc) (hS0 ▸ hS) hs
    rw [entryExitNormal_eq_neg] at this
    linarith

/-- **A singular orbit with one switch.** For admissible parameters and a start `(S₀, I₀)` with
`S₀ > 0`, `S₀ + I₀ ≤ 1`, `I₀ > I_c` and `βn S₀ ≤ γ`, there is a singular orbit with one switch: it
jumps to `x = 0`, follows the slow orbit there up to its exit time (Proposition 1), jumps to `x = 1`
and stays there.

Source: S. Schecter, J. Math. Biol. 82 (2021), article 54, Sects. 4.4–4.6. -/
theorem exists_isSingularOrbit_one {P : Params} (hP : P.Admissible) {S₀ I₀ : ℝ} (hS₀ : 0 < S₀)
    (hSI : S₀ + I₀ ≤ 1) (hIc : threshold P < I₀) (hS : P.βn * S₀ ≤ P.γ) :
    ∃ (S I : ℕ → ℝ → ℝ) (τ : ℕ → ℝ), IsSingularOrbit P S₀ I₀ 1 S I τ := by
  have hI₀ : 0 < I₀ := hP.threshold_mem_Ioo.1.trans hIc
  have hs0 : sheet P I₀ 0 = 0 := by simp [sheet, not_lt.2 hIc.le]
  have hs1 : sheet P I₀ 1 = 1 := by simp [sheet, not_lt.2 hIc.le]
  obtain ⟨S, I, h, hS0, hI0⟩ :=
    exists_isSlowLimitSolution_const P hP.γ_pos.le (Or.inl rfl) hS₀.le hI₀.le hSI
  obtain ⟨t₁, ⟨ht₁, hz⟩, huniq⟩ := existsUnique_entryExitAltered_eq_zero hP h (hS0 ▸ hS₀)
    (by rw [hS0, hI0]; exact hSI) (hI0 ▸ hIc)
  have hβa : 0 ≤ transmission P 0 := by simpa using hP.βa_pos.le
  obtain ⟨hSp, hIp, hSle⟩ := sheet_facts (Or.inl rfl) hβa hP.γ_pos.le h (hS0 ▸ hS₀) (hI0 ▸ hI₀)
    (by rw [hS0, hI0]; exact hSI)
  have hIt : I t₁ < threshold P := infected_lt_threshold_of_entryExitAltered_eq_zero hP h
    (hS0 ▸ hS₀) (hI0 ▸ hI₀) (by rw [hS0, hI0]; exact hSI) ht₁ hz
  -- `S + I` decreases along the orbit, so the exit point stays in the triangle
  have hsir := (isSlowLimitSolution_const_iff P (Or.inl rfl)).1 h
  have hR := hsir.monotoneOn_removed hP.γ_pos.le (hS0 ▸ hS₀.le) (hI0 ▸ hI₀.le)
    (by simp only [hS0, hI0]; linarith) (mem_Ici.2 le_rfl) (mem_Ici.2 ht₁.le) ht₁.le
  obtain ⟨S', I', h', hS', hI'⟩ := exists_isSlowLimitSolution_const P hP.γ_pos.le (Or.inr rfl)
    (hSp t₁ ht₁.le).le (hIp t₁ ht₁.le).le (by simp only at hR; linarith)
  refine ⟨fun j => if j = 0 then S else S', fun j => if j = 0 then I else I', fun _ => t₁,
    ⟨fun j hj => ?_, ⟨by simpa using hS0, by simpa using hI0⟩, fun j hj => ?_, fun j hj => ?_,
      hs1, fun s hs => ?_⟩⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · simpa [hs0] using h
    · simpa [hs1] using h'
  · obtain rfl := Nat.lt_one_iff.1 hj
    refine ⟨ht₁, by simpa using hz, fun s hs hs0' => ?_⟩
    have := huniq s ⟨hs.1, by simpa using hs0'⟩
    exact (ne_of_lt hs.2) this
  · obtain rfl := Nat.lt_one_iff.1 hj
    simp [hS', hI']
  · have := h'.entryExitNormal_neg hP (hS' ▸ hSp t₁ ht₁.le) (hI' ▸ hIp t₁ ht₁.le)
      (by rw [hS', hI']; simp only at hR; linarith) (hI' ▸ hIt)
      (by rw [hS']; nlinarith [hSle t₁ ht₁.le, hP.γ_lt_βn]) hs
    rw [entryExitNormal_eq_neg] at this
    simp only [one_ne_zero, ite_false]
    linarith

end Domains.Biology.Epidemiology.PolettiImitationEntryExit
