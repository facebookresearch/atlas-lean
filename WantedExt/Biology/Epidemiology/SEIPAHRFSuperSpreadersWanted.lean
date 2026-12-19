/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.Calculus.CaputoDeriv
public import Domains.Biology.Epidemiology.SEIPAHRFSuperSpreaders
public import Domains.Biology.Epidemiology.NextGenerationMatrix

/-!
# Well-posedness, the reproduction number, and stability of the SEIPAHRF super-spreader model

The Caputo fractional-order SEIPAHRF model of Khalighi, Lahti, Nda\"irou, Rashkov and Torres
(2025), its parameters, basic reproduction number, feasible region, equilibria (and their
disease-free characterization, `Params.isEquilibrium_iff_diseaseFree`) and candidate Lyapunov
function are in `Domains.Biology.Epidemiology.SEIPAHRFSuperSpreaders`. The statements in this
module are Theorems 4.1, 4.2 and 4.3 of that source, read precisely:

* `exists_unique_solution`: for admissible parameters and nonnegative initial data, the initial
  value problem has a unique solution on `[0, ∞)` (Theorem 4.1, first statement; this holds for
  every choice of the eight fractional orders, not only equal ones). The source's model is itself
  only meaningful for `t ≥ 0`, so this does not pin a solution's values at `t < 0`, where
  `Params.IsSolution` imposes no equation.
* `isSolution_mem_inFeasibleRegion_of_orders_eq`: when the eight fractional orders coincide, a
  solution whose initial state lies in the feasible region `Ω` stays in `Ω` for all time (the
  restriction of Theorem 4.1's "the solution remains in `Ω`" to equal orders: for distinct orders
  the total population need not be conserved, so a solution can leave `Ω`).
* `R0_eq`: `Params.R₀`'s closed-form expression is the spectral radius of the next-generation
  matrix `Params.newInfectionMatrix * (Params.transferMatrix)⁻¹` (Theorem 4.2), the claim the
  source's reproduction-number formula itself rests on.
* `hasCaputoDerivAt_V_le`: when `R₀ < 1` and `E, I, P, A, H` share one fractional order `α`, the
  Caputo derivative of the candidate Lyapunov function `V` at a feasible state satisfies
  `cD^α V(t) ≤ κ δₐ ϖᵢ ϖₚ ϖₕ (R₀ - 1) E(t) ≤ 0` (Theorem 4.3's proof, the reduced inequality after
  fixing `b₀, ..., b₄`).
* `V_le_V_zero`: under the same hypotheses, `V(t) ≤ V(0)` for every `t ≥ 0`. The source does not
  state this intermediate step; it is the fractional consequence of a nonpositive Caputo
  derivative that its proof of Theorem 4.3 needs.
* `integral_E_le`: in the integer-order case (`α = 1`), additionally `E` is integrable on
  `(0, ∞)` with `∫₀^∞ E(t) dt ≤ V(0) / (κ δₐ ϖᵢ ϖₚ ϖₕ (1 - R₀))`. The source does not state this
  either; it is the ordinary-derivative consequence `V_le_V_zero` only hints at.
* `stable_diseaseFree`: under the hypotheses of `hasCaputoDerivAt_V_le`, the set of disease-free
  equilibria is stable: solutions whose infected classes `E, I, P, A, H` start close to `0`, the
  common value at every disease-free equilibrium (`Params.isEquilibrium_iff_diseaseFree`), keep
  `E + I + P + A + H` close to `0` forever. The source does not state this either, in this
  (correct) form.

Unlike the source's Theorem 4.3, which claims global asymptotic stability of the single state
`DFE = (N, 0, ..., 0)`, every `(s, 0, 0, 0, 0, 0, r, f)` is an equilibrium
(`Params.isEquilibrium_iff_diseaseFree`), so `DFE` need not attract on its own: in the
integer-order case `S` is nonincreasing (`S' = -λ S ≤ 0`), so a solution starting in `Ω` with
`E(0) > 0` has `S(t) ≤ S(0) ≤ N - E(0) < N` for every `t ≥ 0`, and never returns to `S = N`. The
statements above replace that overclaim by the Lyapunov bound and the stability of the whole
equilibrium set that the source's own proof actually establishes, which needs the five orders of
`E, I, P, A, H` to coincide, as that proof assumes; they do not themselves derive the feasible
state of a solution with fewer than all eight orders equal from its initial data; only
`isSolution_mem_inFeasibleRegion_of_orders_eq` does that, and only when all eight orders coincide.

## References

* M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
  COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
  Biosciences 380 (2025), 109373, Section 4, Theorems 4.1, 4.2 and 4.3 (with the Lyapunov function
  in the proof of Theorem 4.3), <https://doi.org/10.1016/j.mbs.2024.109373> (preprint
  arXiv:2501.03428).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SEIPAHRFSuperSpreadersWanted

open Domains.Biology.Epidemiology.SEIPAHRFSuperSpreaders MeasureTheory MetaMathlibExt
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- **Existence and uniqueness of solutions on `[0, ∞)`.** Let the parameters `p` be admissible
(`Params.Admissible`) and `S₀, E₀, I₀, P₀, A₀, H₀, R₀, F₀ ≥ 0`. Then there is a solution
(`Params.IsSolution`) with these initial values, and every solution with these initial values
agrees with it on `[0, ∞)`: `Params.IsSolution` imposes no equation at `t < 0`, so a solution's
values there are unconstrained and uniqueness can only be asserted on `Set.Ici 0`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, Theorem 4.1, first statement, and its proof (the
initial value problem (6)-(7)). -/
theorem_wanted exists_unique_solution (p : Params) (hp : p.Admissible)
    {S0 E0 I0 P0 A0 H0 R0 F0 : ℝ} (hS0 : 0 ≤ S0) (hE0 : 0 ≤ E0) (hI0 : 0 ≤ I0) (hP0 : 0 ≤ P0)
    (hA0 : 0 ≤ A0) (hH0 : 0 ≤ H0) (hR0 : 0 ≤ R0) (hF0 : 0 ≤ F0) :
    ∃ S E I P A H R F : ℝ → ℝ,
      p.IsSolution S E I P A H R F ∧
        S 0 = S0 ∧ E 0 = E0 ∧ I 0 = I0 ∧ P 0 = P0 ∧ A 0 = A0 ∧ H 0 = H0 ∧ R 0 = R0 ∧ F 0 = F0 ∧
        ∀ S' E' I' P' A' H' R' F' : ℝ → ℝ, p.IsSolution S' E' I' P' A' H' R' F' →
          S' 0 = S0 → E' 0 = E0 → I' 0 = I0 → P' 0 = P0 → A' 0 = A0 → H' 0 = H0 → R' 0 = R0 →
            F' 0 = F0 →
            Set.EqOn S' S (Set.Ici 0) ∧ Set.EqOn E' E (Set.Ici 0) ∧
              Set.EqOn I' I (Set.Ici 0) ∧ Set.EqOn P' P (Set.Ici 0) ∧
              Set.EqOn A' A (Set.Ici 0) ∧ Set.EqOn H' H (Set.Ici 0) ∧
              Set.EqOn R' R (Set.Ici 0) ∧ Set.EqOn F' F (Set.Ici 0)

/-- **Forward invariance of the feasible region under equal fractional orders.** Let the
parameters `p` be admissible (`Params.Admissible`) with every fractional order equal to some
`α` (`Params.αS = α`, ..., `Params.αF = α`), and let `(S, E, I, P, A, H, R, F)` be a solution
(`Params.IsSolution`) whose initial state lies in the feasible region `Ω`
(`Params.InFeasibleRegion`). Then for every `t ≥ 0` the state at `t` lies in `Ω`.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, Theorem 4.1, second statement, restricted to equal
orders: for distinct orders the total `S + E + I + P + A + H + R + F` need not be conserved, so a
solution starting in `Ω` can leave it. -/
theorem_wanted isSolution_mem_inFeasibleRegion_of_orders_eq (p : Params) (hp : p.Admissible)
    {α : ℝ} (hαS : p.αS = α) (hαE : p.αE = α) (hαI : p.αI = α) (hαP : p.αP = α)
    (hαA : p.αA = α) (hαH : p.αH = α) (hαR : p.αR = α) (hαF : p.αF = α)
    {S E I P A H R F : ℝ → ℝ} (hx : p.IsSolution S E I P A H R F)
    (h0 : p.InFeasibleRegion (S 0) (E 0) (I 0) (P 0) (A 0) (H 0) (R 0) (F 0))
    {t : ℝ} (ht : 0 ≤ t) :
    p.InFeasibleRegion (S t) (E t) (I t) (P t) (A t) (H t) (R t) (F t)

/-- **The reproduction-number formula is the next-generation ratio.** Let the parameters `p` be
admissible (`Params.Admissible`). Then `Params.R₀`'s closed-form expression equals the spectral
radius of the next-generation matrix `Params.newInfectionMatrix * (Params.transferMatrix)⁻¹`
(`NextGenerationMatrix.R0`): this is the claim the formula itself rests on, and what the source
calls "the basic reproduction number associated to the model". Left wanted deliberately: the proof
needs only that `transferMatrix` is lower triangular with a nonzero diagonal (hence invertible,
with an explicit first column) and that `newInfectionMatrix * (transferMatrix)⁻¹` has only its
first row nonzero (hence spectrum `{R₀, 0}`), not the M-matrix machinery
`NextGenerationMatrix.R0`'s general theory uses.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, Theorem 4.2 and its proof (equation (9) and the
matrices `F`, `V`). -/
theorem_wanted R0_eq (p : Params) (hp : p.Admissible) :
    R0 p.newInfectionMatrix p.transferMatrix = p.R₀

/-- **The Lyapunov derivative bound.** Let the parameters `p` be admissible (`Params.Admissible`)
with `R₀ < 1` (`Params.R₀`) and the fractional orders of `E, I, P, A, H` all equal to some `α`
(`Params.αE = α`, `Params.αI = α`, `Params.αP = α`, `Params.αA = α`, `Params.αH = α`). Let
`(S, E, I, P, A, H, R, F)` be a solution (`Params.IsSolution`) whose state at `t > 0` (implied by
`hv`) lies in the feasible region `Ω` (`Params.InFeasibleRegion`), and let `v` be the Caputo
derivative of order `α` of the candidate Lyapunov function
`t ↦ V(E(t), I(t), P(t), A(t), H(t))` (`Params.V`, `HasCaputoDerivAt`) at `t`. Then
`v ≤ κ δₐ ϖᵢ ϖₚ ϖₕ (R₀ - 1) E(t)` and this bound is `≤ 0`. Only five of the eight orders are
assumed equal here, following the source; `hmem` is then an assumption on the solution at `t`,
not something derived from its initial data, since invariance of `Ω`
(`isSolution_mem_inFeasibleRegion_of_orders_eq`) is proved here only when all eight orders
coincide.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.3, the reduced inequality after
fixing `b₀, ..., b₄`. -/
theorem_wanted hasCaputoDerivAt_V_le (p : Params) (hp : p.Admissible) (hR0 : p.R₀ < 1)
    {α : ℝ} (hαE : p.αE = α) (hαI : p.αI = α) (hαP : p.αP = α) (hαA : p.αA = α)
    (hαH : p.αH = α)
    {S E I P A H R F : ℝ → ℝ} (hx : p.IsSolution S E I P A H R F)
    {t : ℝ} (hmem : p.InFeasibleRegion (S t) (E t) (I t) (P t) (A t) (H t) (R t) (F t))
    {v : ℝ} (hv : HasCaputoDerivAt α (fun s => p.V (E s) (I s) (P s) (A s) (H s)) v t) :
    v ≤ p.κ * p.δa * p.ϖi * p.ϖp * p.ϖh * (p.R₀ - 1) * E t ∧
      p.κ * p.δa * p.ϖi * p.ϖp * p.ϖh * (p.R₀ - 1) * E t ≤ 0

/-- **The candidate Lyapunov function never exceeds its initial value.** Under the hypotheses of
`hasCaputoDerivAt_V_le` (admissible parameters, `R₀ < 1`, `E, I, P, A, H` sharing a fractional
order `α`), let `(S, E, I, P, A, H, R, F)` be a solution whose state stays in the feasible region
`Ω` for every `t ≥ 0`. Then for every `t ≥ 0`,
`V(E(t), I(t), P(t), A(t), H(t)) ≤ V(E(0), I(0), P(0), A(0), H(0))` (`Params.V`). For `α < 1` this
is not monotonicity of `V`, only this single bound against the initial value: a nonpositive
Caputo derivative does not make the underlying function nonincreasing.

The source does not state this: it is the intermediate step its proof of Theorem 4.3 needs before
drawing a global-stability conclusion.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.3. -/
theorem_wanted V_le_V_zero (p : Params) (hp : p.Admissible) (hR0 : p.R₀ < 1)
    {α : ℝ} (hαE : p.αE = α) (hαI : p.αI = α) (hαP : p.αP = α) (hαA : p.αA = α)
    (hαH : p.αH = α)
    {S E I P A H R F : ℝ → ℝ} (hx : p.IsSolution S E I P A H R F)
    (hmem : ∀ t, 0 ≤ t → p.InFeasibleRegion (S t) (E t) (I t) (P t) (A t) (H t) (R t) (F t))
    {t : ℝ} (ht : 0 ≤ t) :
    p.V (E t) (I t) (P t) (A t) (H t) ≤ p.V (E 0) (I 0) (P 0) (A 0) (H 0)

/-- **Integral bound on the exposed class in the integer-order case.** Under the hypotheses of
`V_le_V_zero` with `α = 1` (the ordinary-derivative case), `E` is integrable on `(0, ∞)` and
`∫₀^∞ E(t) dt ≤ V(E(0), I(0), P(0), A(0), H(0)) / (κ δₐ ϖᵢ ϖₚ ϖₕ (1 - R₀))` (`Params.V`).

The source does not state this: it is the consequence of integrating the ordinary-derivative case
of the Lyapunov inequality that `V_le_V_zero` only hints at.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.3. -/
theorem_wanted integral_E_le (p : Params) (hp : p.Admissible) (hR0 : p.R₀ < 1)
    (hαE : p.αE = 1) (hαI : p.αI = 1) (hαP : p.αP = 1) (hαA : p.αA = 1) (hαH : p.αH = 1)
    {S E I P A H R F : ℝ → ℝ} (hx : p.IsSolution S E I P A H R F)
    (hmem : ∀ t, 0 ≤ t → p.InFeasibleRegion (S t) (E t) (I t) (P t) (A t) (H t) (R t) (F t)) :
    IntegrableOn E (Set.Ioi (0 : ℝ)) ∧
      (∫ t in Set.Ioi (0 : ℝ), E t) ≤
        p.V (E 0) (I 0) (P 0) (A 0) (H 0) / (p.κ * p.δa * p.ϖi * p.ϖp * p.ϖh * (1 - p.R₀))

/-- **Stability of the set of disease-free equilibria.** Let the parameters `p` be admissible
(`Params.Admissible`) with `R₀ < 1` (`Params.R₀`) and the fractional orders of `E, I, P, A, H` all
equal to some `α` (`Params.αE = α`, `Params.αI = α`, `Params.αP = α`, `Params.αA = α`,
`Params.αH = α`). Then for every `ε > 0` there is `δ > 0` such that for every solution
`(S, E, I, P, A, H, R, F)` (`Params.IsSolution`) whose state stays in the feasible region `Ω` for
every `t ≥ 0` (`Params.InFeasibleRegion`), if `E(0) + I(0) + P(0) + A(0) + H(0) < δ` then
`E(t) + I(t) + P(t) + A(t) + H(t) < ε` for every `t ≥ 0`. The common value `E = I = P = A = H = 0`
of every disease-free equilibrium (`Params.isEquilibrium_iff_diseaseFree`) is itself such a state
for every `δ`, so this is Lyapunov stability of the set of disease-free equilibria.

The source does not state this, in this (correct) form: it states global asymptotic stability of
the single state `DFE`, which the module docstring explains cannot hold since the disease-free
equilibria form a continuum.

Source: M. Khalighi, L. Lahti, F. Nda\"irou, P. Rashkov, D. F. M. Torres, "Fractional modelling of
COVID-19 transmission incorporating asymptomatic and super-spreader individuals", Mathematical
Biosciences 380 (2025), 109373, Section 4, proof of Theorem 4.3, the conclusion drawn from the
Lyapunov bound. -/
theorem_wanted stable_diseaseFree (p : Params) (hp : p.Admissible) (hR0 : p.R₀ < 1)
    {α : ℝ} (hαE : p.αE = α) (hαI : p.αI = α) (hαP : p.αP = α) (hαA : p.αA = α)
    (hαH : p.αH = α) :
    ∀ ε > 0, ∃ δ > 0, ∀ {S E I P A H R F : ℝ → ℝ}, p.IsSolution S E I P A H R F →
      (∀ t, 0 ≤ t → p.InFeasibleRegion (S t) (E t) (I t) (P t) (A t) (H t) (R t) (F t)) →
      E 0 + I 0 + P 0 + A 0 + H 0 < δ →
      ∀ t, 0 ≤ t → E t + I t + P t + A t + H t < ε

end WantedExt.Biology.Epidemiology.SEIPAHRFSuperSpreadersWanted
