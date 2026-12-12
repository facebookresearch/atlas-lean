/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Equilibria of a multidrug sensitive–resistant–immune model

Let `s, r` be the densities of antibiotic-sensitive and antibiotic-resistant bacteria (scaled by
the carrying capacity), `b` the immune-cell density (scaled by its maximal recruitment per
bacterium) and `aᵢ` the scaled concentration of antibiotic `i`. With positive parameters

`s' = β_S s (1 - s - r) - η s b - s Σᵢ (αᵢ + dᵢ) aᵢ`,
`r' = β_R r (1 - s - r) - η r b + s Σᵢ αᵢ aᵢ`,
`b' = k b (1 - b / (s + r))`, `aᵢ' = μᵢ (1 - aᵢ)`

(`field`), where `β_R = (1 - c) β_S` with fitness cost `0 < c < 1`, `η` is the immune killing rate,
`αᵢ` the rate at which antibiotic `i` induces resistance, `dᵢ` its killing rate of sensitive
bacteria, `k` the immune recruitment rate and `μᵢ` the drug uptake rate. The source works in the
region `Ω = {0 ≤ s, r; 0 ≤ b ≤ s + r ≤ 1; 0 ≤ aᵢ ≤ 1}` and states that it is positively invariant;
that is false (at `s = 0`, `r = 1`, `b = 1` and all `aᵢ = 1` the immune killing makes `s + r - b`
decrease at rate `η`), so the invariant region used here is the larger set `Ω'` below. Stability is
the ordinary local asymptotic stability of forward solutions (all nearby starting points); the
instability clause is relative to `Ω` and asserts a finite solution segment in `Ω` that leaves a
neighbourhood. The state is a tuple `(s, r, b, a)` with `a : Fin n → ℝ`.

Source: B. Daşbaşı and İ. Öztürk, "Mathematical modelling of bacterial resistance to multiple
antibiotics and immune system response", SpringerPlus 5 (2016), 408,
<https://doi.org/10.1186/s40064-016-2017-8>, Equations (1)–(4) and Propositions 1, 2, 4, 6 and 7.
-/

@[expose] public section

namespace WantedExt.Biology.MultidrugResistanceImmuneEquilibriaWanted

open Filter Set Topology Finset

/-- The state `(s, r, b, a)` of the model with `n` antibiotics.

Source: Daşbaşı and Öztürk (2016), Equations (1)–(4), <https://doi.org/10.1186/s40064-016-2017-8>. -/
abbrev State (n : ℕ) : Type := ℝ × ℝ × ℝ × (Fin n → ℝ)

/-- The parameters of the model with `n` antibiotics: the growth rate `β_S` of the sensitive
bacteria, the fitness cost `c` of resistance, the immune killing rate `η`, the immune recruitment
rate `k`, and for each antibiotic `i` the rate `αᵢ` of induced resistance, the killing rate `dᵢ` of
sensitive bacteria and the uptake rate `μᵢ`.

Source: Daşbaşı and Öztürk (2016), Equations (1)–(4), <https://doi.org/10.1186/s40064-016-2017-8>. -/
structure Params (n : ℕ) where
  /-- The growth rate `β_S` of the sensitive bacteria. -/
  βS : ℝ
  /-- The fitness cost `c` of resistance. -/
  c : ℝ
  /-- The immune killing rate `η`. -/
  η : ℝ
  /-- The immune recruitment rate `k`. -/
  k : ℝ
  /-- The rates `αᵢ` at which antibiotic `i` induces resistance. -/
  α : Fin n → ℝ
  /-- The killing rates `dᵢ` of the sensitive bacteria by antibiotic `i`. -/
  d : Fin n → ℝ
  /-- The uptake rates `μᵢ` of antibiotic `i`. -/
  μ : Fin n → ℝ

namespace Params

variable {n : ℕ}

/-- The assumptions: at least one antibiotic, all rates positive, and `0 < c < 1`.

Source: Daşbaşı and Öztürk (2016), Equations (1)–(4), <https://doi.org/10.1186/s40064-016-2017-8>. -/
structure Admissible (P : Params n) : Prop where
  n_pos : 0 < n
  βS_pos : 0 < P.βS
  c_pos : 0 < P.c
  c_lt_one : P.c < 1
  η_pos : 0 < P.η
  k_pos : 0 < P.k
  α_pos : ∀ i, 0 < P.α i
  d_pos : ∀ i, 0 < P.d i
  μ_pos : ∀ i, 0 < P.μ i

/-- The growth rate `β_R = (1 - c) β_S` of the resistant bacteria.

Source: Daşbaşı and Öztürk (2016), Equations (1)–(4), <https://doi.org/10.1186/s40064-016-2017-8>. -/
def βR (P : Params n) : ℝ := (1 - P.c) * P.βS

/-- The vector field of the model on the state `(s, r, b, a)`:
`s' = β_S s (1 - s - r) - η s b - s Σᵢ (αᵢ + dᵢ) aᵢ`,
`r' = β_R r (1 - s - r) - η r b + s Σᵢ αᵢ aᵢ`, `b' = k b (1 - b / (s + r))`,
`aᵢ' = μᵢ (1 - aᵢ)`.

Source: Daşbaşı and Öztürk (2016), Equations (1)–(4), <https://doi.org/10.1186/s40064-016-2017-8>. -/
noncomputable def field (P : Params n) (x : State n) : State n :=
  (P.βS * x.1 * (1 - x.1 - x.2.1) - P.η * x.1 * x.2.2.1 -
      x.1 * ∑ i, (P.α i + P.d i) * x.2.2.2 i,
    P.βR * x.2.1 * (1 - x.1 - x.2.1) - P.η * x.2.1 * x.2.2.1 + x.1 * ∑ i, P.α i * x.2.2.2 i,
    P.k * x.2.2.1 * (1 - x.2.2.1 / (x.1 + x.2.1)),
    fun i => P.μ i * (1 - x.2.2.2 i))

/-- The region `Ω = {0 ≤ s, r; 0 ≤ b ≤ s + r ≤ 1; 0 ≤ aᵢ ≤ 1}` of the source.

Source: Daşbaşı and Öztürk (2016), Equation (4), <https://doi.org/10.1186/s40064-016-2017-8>.
The source states (Proposition 1) that `Ω` is positively invariant, which is false. -/
def Omega (n : ℕ) : Set (State n) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.1 + x.2.1 ∧ x.1 + x.2.1 ≤ 1 ∧
    ∀ i, 0 ≤ x.2.2.2 i ∧ x.2.2.2 i ≤ 1}

/-- The region `Ω' = {s, r, b ≥ 0; s + r ≤ 1; (s + r > 0 or b = 0); 0 ≤ aᵢ ≤ 1}`. It contains `Ω`;
the theorem states that `Ω'` is forward invariant.

Source: introduced here in place of `Ω`, whose invariance is claimed in Proposition 1 of Daşbaşı
and Öztürk (2016), <https://doi.org/10.1186/s40064-016-2017-8>; the source does not prove the
statement about `Ω'`. -/
def OmegaPrime (n : ℕ) : Set (State n) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ x.1 + x.2.1 ≤ 1 ∧ (0 < x.1 + x.2.1 ∨ x.2.2.1 = 0) ∧
    ∀ i, 0 ≤ x.2.2.2 i ∧ x.2.2.2 i ≤ 1}

/-- The constant `A = (β_S - Σᵢ (αᵢ + dᵢ)) / (β_S + η)`.

Source: Daşbaşı and Öztürk (2016), Proposition 2 and Equation (9),
<https://doi.org/10.1186/s40064-016-2017-8>. -/
noncomputable def A (P : Params n) : ℝ := (P.βS - ∑ i, (P.α i + P.d i)) / (P.βS + P.η)

/-- The constant `B = β_R / (β_R + η)`.

Source: Daşbaşı and Öztürk (2016), Proposition 2 and Equation (9),
<https://doi.org/10.1186/s40064-016-2017-8>. -/
noncomputable def B (P : Params n) : ℝ := P.βR / (P.βR + P.η)

/-- The constant `C = Σᵢ αᵢ / (β_R + η)`.

Source: Daşbaşı and Öztürk (2016), Proposition 2 and Equation (9),
<https://doi.org/10.1186/s40064-016-2017-8>. -/
noncomputable def C (P : Params n) : ℝ := (∑ i, P.α i) / (P.βR + P.η)

/-- The extinction equilibrium `E₀ = (0, 0, 0, 1, …, 1)`.

Source: Daşbaşı and Öztürk (2016), Proposition 2 and Equation (13),
<https://doi.org/10.1186/s40064-016-2017-8>. -/
def E0 : State n := (0, 0, 0, fun _ => 1)

/-- The equilibrium `E₁ = (0, 1, 0, 1, …, 1)` of resistant bacteria without immune cells.

Source: Daşbaşı and Öztürk (2016), Proposition 2 and Equation (13),
<https://doi.org/10.1186/s40064-016-2017-8>. -/
def E1 : State n := (0, 1, 0, fun _ => 1)

/-- The resistant-only equilibrium `E₂ = (0, B, B, 1, …, 1)`.

Source: Daşbaşı and Öztürk (2016), Proposition 2 and Equation (13),
<https://doi.org/10.1186/s40064-016-2017-8>. -/
noncomputable def E2 (P : Params n) : State n := (0, P.B, P.B, fun _ => 1)

/-- The coexistence equilibrium `E₃ = (A (A - B) / (A - B + C), A C / (A - B + C), A, 1, …, 1)`,
an equilibrium in `Ω` when `A > B`.

Source: Daşbaşı and Öztürk (2016), Proposition 2 and Equation (13),
<https://doi.org/10.1186/s40064-016-2017-8>. -/
noncomputable def E3 (P : Params n) : State n :=
  (P.A * (P.A - P.B) / (P.A - P.B + P.C), P.A * P.C / (P.A - P.B + P.C), P.A, fun _ => 1)

/-- The planar reduction `s = 0`, `aᵢ = 1` on the state `(r, b)`:
`r' = β_R r (1 - r) - η r b`, `b' = k b (1 - b / r)`.

Source: Daşbaşı and Öztürk (2016), Equation (26),
<https://doi.org/10.1186/s40064-016-2017-8>. -/
noncomputable def planarField (P : Params n) (y : ℝ × ℝ) : ℝ × ℝ :=
  (P.βR * y.1 * (1 - y.1) - P.η * y.1 * y.2, P.k * y.2 * (1 - y.2 / y.1))

/-- An equilibrium `x` is **locally asymptotically stable**: it is Lyapunov stable and attracts
every forward solution starting close enough to it (all nearby starting points, not only those in
`Ω`).

Source: derived here from the model of Daşbaşı and Öztürk (2016),
<https://doi.org/10.1186/s40064-016-2017-8>; not a statement of the source. -/
def IsLocallyAsymptoticallyStable (P : Params n) (x : State n) : Prop :=
  MathlibExt.Analysis.ODE.IsLyapunovStable P.field x ∧
    ∃ r > 0, ∀ y : ℝ → State n, MathlibExt.Analysis.ODE.IsForwardSolution P.field y →
      ‖y 0 - x‖ < r → Tendsto y atTop (𝓝 x)

/-- An equilibrium `x` is **unstable** relative to `Ω`: there is `ρ > 0` such that arbitrarily
close points of `Ω` start a solution segment, inside `Ω`, that reaches distance at least `ρ`
from `x`.

Source: derived here from the model of Daşbaşı and Öztürk (2016),
<https://doi.org/10.1186/s40064-016-2017-8>; not a statement of the source. -/
def IsUnstable (P : Params n) (x : State n) : Prop :=
  ∃ ρ > 0, ∀ s > 0, ∃ x₀ ∈ Omega n, dist x₀ x < s ∧
    ∃ T : ℝ, 0 ≤ T ∧ ∃ y : ℝ → State n, y 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivAt y (P.field (y t)) t) ∧ (∀ t ∈ Icc 0 T, y t ∈ Omega n) ∧
      ρ ≤ dist (y T) x

end Params

open Params

/-- **Equilibria and stability of the multidrug sensitive–resistant–immune model** (Daşbaşı and
Öztürk). For admissible parameters:

0. `Ω ⊆ Ω'`, `Ω'` is forward invariant, and `E₀`, `E₁`, `E₂ ∈ Ω`. The source states (Proposition 1)
   that `Ω` itself is positively invariant; that is false, and the source does not prove the
   statement about `Ω'`.
1. The equilibria in `Ω` are exactly `E₀`, `E₁`, `E₂` and, when `A > B`, `E₃`; and `E₃ ∈ Ω` when
   `A > B` (all the drug concentrations equal to `1`).
2. `E₀` and `E₁` are unstable.
3. If `A < B`, `E₂` is locally asymptotically stable, and for the planar reduction `s = 0`,
   `aᵢ = 1` (Equation (26)) it attracts every solution starting with `0 < b(0) ≤ r(0) ≤ 1`.
   Proposition 7 claims that `E₂` is globally asymptotically stable in `Ω`, which is false because
   `E₀` and `E₁` are also equilibria in `Ω`; its proof treats only this planar reduction, and the
   proposition does not itself restrict its claim to that subsystem.
4. If `A > B`, `E₃` is locally asymptotically stable and `E₂` is unstable. The source does not
   prove the instability of `E₂` when `A > B`; the proof of its Proposition 4 gives the eigenvalue
   `(β_S + η)(A - B)` of the Jacobian at `E₂`.

Source: Daşbaşı and Öztürk (2016), Equations (1)–(4), (9), (13) and (26) and Propositions 1, 2, 4,
6 and 7, <https://doi.org/10.1186/s40064-016-2017-8>. -/
theorem_wanted multidrug_resistance_immune_equilibria {n : ℕ} (P : Params n)
    (hP : P.Admissible) :
    (Omega n ⊆ OmegaPrime n ∧ E0 ∈ Omega n ∧ E1 ∈ Omega n ∧ P.E2 ∈ Omega n ∧
      ∀ y : ℝ → State n, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ OmegaPrime n →
        ∀ t, 0 ≤ t → y t ∈ OmegaPrime n) ∧
    (∀ x ∈ Omega n, P.field x = 0 ↔
      x = E0 ∨ x = E1 ∨ x = P.E2 ∨ (P.B < P.A ∧ x = P.E3)) ∧
    (P.B < P.A → P.E3 ∈ Omega n) ∧
    P.IsUnstable E0 ∧ P.IsUnstable E1 ∧
    (P.A < P.B → P.IsLocallyAsymptoticallyStable P.E2 ∧
      ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ => P.planarField) (Ici 0) →
        0 < (y 0).2 → (y 0).2 ≤ (y 0).1 → (y 0).1 ≤ 1 → Tendsto y atTop (𝓝 (P.B, P.B))) ∧
    (P.B < P.A → P.IsLocallyAsymptoticallyStable P.E3 ∧ P.IsUnstable P.E2)

end WantedExt.Biology.MultidrugResistanceImmuneEquilibriaWanted
