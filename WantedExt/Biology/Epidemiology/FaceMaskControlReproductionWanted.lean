/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Domains.Biology.Epidemiology.QuarantineIsolationFaceMask
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Face-mask threshold for the control reproduction number

For the quarantine–isolation model with face-mask use of Ngonghala et al. (2020)
(`WantedExt.Biology.QuarantineIsolationFaceMaskWanted`), this module states the next-generation
matrices `F` and `V` of the infected compartments `(E_u, E_q, I_u, I_h, I_a, I_icu)`, the control
reproduction number `R_c = ρ(F V⁻¹)` with the decomposition `R_c = R_cu + R_ca + R_ch` of
Eq. (3.1), the threshold at `R_c = 1` of Theorem 3.1, and the face-mask threshold
`ε_M c_M > 1 - 1 / R_c⁰` that follows from `R_c = (1 - ε_M c_M) R_c⁰`.

Three points about the statement.

* **The threshold is stated for the linearization of the infected compartments.** The source
  reads Theorem 3.1 as local asymptotic stability of the disease-free equilibrium below the
  threshold and instability above it, citing Theorem 2 of van den Driessche–Watmough. The
  states of Eq. (2.1) without disease form a line `(S_u(0), 0, …, 0)`, every point of which is
  an equilibrium, so the Jacobian of the model at one of them annihilates the direction of that
  line and the uninfected block has the eigenvalues `0`, `-ψ_q`, `0`: assumption (A5) of van den
  Driessche–Watmough fails and no point of the line is asymptotically stable. What the
  next-generation computation gives, and what is stated below, is the threshold for the
  linearized infected subsystem: `F - V` is Hurwitz exactly when `R_c < 1` and has an eigenvalue
  of positive real part exactly when `R_c > 1`
  (`MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one` and
  `exists_re_pos_iff_one_lt_R0`).
* **`σ_q > 0` is needed besides `K₁, …, K₅ > 0`.** The progression rate `σ_q` of quarantined
  exposed individuals is the `(E_q, E_q)` entry of `V`, so `V` is singular without it and
  `ρ(F V⁻¹)` carries no information. `R_c` itself does not depend on `σ_q`: a quarantined
  exposed individual leaves `E_q` for `I_h` with probability `r` and for `I_a` with probability
  `1 - r`, whatever positive `σ_q` is.
* **A misprint in the source's `V`.** Its `(I_a, E_u)` entry is printed as `-(1 - f₁ - f₂)`,
  while Eq. (2.1) gives `-(1 - f₁ - f₂) σ_u`; `transferMatrix` below uses the latter, as the
  printed `R_c` of Eq. (3.1) does through `B_a` and `B_h`.

Source: C. N. Ngonghala, E. Iboi, S. Eikenberry, M. Scotch, C. R. MacIntyre, M. H. Bonds and
A. B. Gumel, "Mathematical assessment of the impact of non-pharmaceutical interventions on
curtailing the 2019 novel Coronavirus", Mathematical Biosciences 325 (2020), 108364,
Section 3.1, Eq. (3.1) and Theorem 3.1, https://doi.org/10.1016/j.mbs.2020.108364. The
face-mask threshold is derived here from `R_c = (1 - ε_M c_M) R_c⁰`.
-/

@[expose] public section

open MathlibExt.Biology.Epidemiology
open WantedExt.Biology.QuarantineIsolationFaceMaskWanted

namespace WantedExt.Biology.Epidemiology.FaceMaskControlReproductionWanted

/-- `K₁ = σ_u + α_u`, the rate at which non-quarantined exposed individuals leave `E_u`, by
progressing to an infectious compartment or by being traced into quarantine.

Source: Ngonghala et al. (2020), Section 3.1, the line defining `K₁, …, K₅`. -/
def K1 (P : Params) : ℝ := P.σu + P.αu

/-- `K₂ = γ_u + φ_u + δ_u`, the rate at which symptomatic infectious individuals leave `I_u`, by
recovery, hospitalization or isolation, or disease-induced death.

Source: Ngonghala et al. (2020), Section 3.1, the line defining `K₁, …, K₅`. -/
def K2 (P : Params) : ℝ := P.γu + P.φu + P.δu

/-- `K₃ = γ_h + ν_h + δ_h`, the rate at which hospitalized or isolated individuals leave `I_h`,
by recovery, admission to intensive care, or disease-induced death.

Source: Ngonghala et al. (2020), Section 3.1, the line defining `K₁, …, K₅`. -/
def K3 (P : Params) : ℝ := P.γh + P.νh + P.δh

/-- `K₄ = γ_a + σ_a + δ_a`, the rate at which asymptomatic infectious individuals leave `I_a`, by
recovery, detection and isolation, or disease-induced death.

Source: Ngonghala et al. (2020), Section 3.1, the line defining `K₁, …, K₅`. -/
def K4 (P : Params) : ℝ := P.γa + P.σa + P.δa

/-- `K₅ = γ_icu + δ_icu`, the rate at which intensive-care individuals leave `I_icu`, by recovery
or disease-induced death.

Source: Ngonghala et al. (2020), Section 3.1, the line defining `K₁, …, K₅`. -/
def K5 (P : Params) : ℝ := P.γicu + P.δicu

/-- The state of the quarantine–isolation model with face-mask use with `s₀` non-quarantined
susceptible individuals, infected compartments `y = (E_u, E_q, I_u, I_h, I_a, I_icu)`, and no
quarantined susceptible and no recovered individuals. The infected compartments are ordered as in
the source's next-generation matrices, so `I_h` comes before `I_a`.

Source: Ngonghala et al. (2020), Section 2, Eq. (2.1) for the compartments, and Section 3.1 for
the order of the infected ones in `F` and `V`. -/
def infectedState (s₀ : ℝ) (y : Fin 6 → ℝ) : State where
  Su := s₀
  Sq := 0
  Eu := y 0
  Eq := y 1
  Iu := y 2
  Ia := y 4
  Ih := y 3
  Iicu := y 5
  R := 0

/-- The new infections `ℱ` in the infected compartments `(E_u, E_q, I_u, I_h, I_a, I_icu)` at the
non-quarantined susceptible level `s₀`: infection moves susceptible individuals into `E_u` at the
rate `(1 - q) p λ s₀` and into `E_q` at the rate `q p λ s₀`, where `λ` is the force of infection
`forceOfInfection` of the model at the state `infectedState s₀ y`, which has no quarantined
susceptible and no recovered individuals, so that the term `θ_j λ S_q` of Eq. (2.1) does not
appear, and creates no one in the other four compartments.

Source: Ngonghala et al. (2020), Section 3.1, the new infection terms of Eq. (2.1) from which `F`
is formed. -/
noncomputable def newInfections (P : Params) (s₀ : ℝ) (y : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![(1 - P.q) * P.p * forceOfInfection P (infectedState s₀ y) * s₀,
    P.q * P.p * forceOfInfection P (infectedState s₀ y) * s₀, 0, 0, 0, 0]

/-- The transitions `𝒱` of the infected compartments `(E_u, E_q, I_u, I_h, I_a, I_icu)`: the net
rate of every movement other than new infection, with the exit rates `K₁`, `σ_q`, `K₂`, `K₃`,
`K₄`, `K₅` on the diagonal and the rates of progression between infected compartments negated,

`(K₁ E_u, -α_u E_u + σ_q E_q, -f₁ σ_u E_u + K₂ I_u,`
`-f₂ σ_u E_u - r σ_q E_q - φ_u I_u - σ_a I_a + K₃ I_h,`
`-(1 - f₁ - f₂) σ_u E_u - (1 - r) σ_q E_q + K₄ I_a, -ν_h I_h + K₅ I_icu)`.

Source: Ngonghala et al. (2020), Section 3.1, the matrix `V` and Section 2, Eq. (2.1), whose
`(I_a, E_u)` coefficient `-(1 - f₁ - f₂) σ_u` is printed as `-(1 - f₁ - f₂)` in `V`. -/
def transfers (P : Params) (y : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![K1 P * y 0,
    -(P.αu * y 0) + P.σq * y 1,
    -(P.f1 * P.σu * y 0) + K2 P * y 2,
    -(P.f2 * P.σu * y 0) - P.r * P.σq * y 1 - P.φu * y 2 - P.σa * y 4 + K3 P * y 3,
    -((1 - P.f1 - P.f2) * P.σu * y 0) - (1 - P.r) * P.σq * y 1 + K4 P * y 4,
    -(P.νh * y 3) + K5 P * y 5]

/-- The next-generation matrix `F` of new infections in `(E_u, E_q, I_u, I_h, I_a, I_icu)`: new
infections appear only in `E_u` and `E_q`, at the rates `β (1 - ε_M c_M) (1 - q) p` and
`β (1 - ε_M c_M) q p` per symptomatic infectious individual, `η_h` times those per hospitalized
or isolated individual and `η_a` times those per asymptomatic infectious individual.

Source: Ngonghala et al. (2020), Section 3.1, the matrix `F` of Box I. -/
def newInfectionMatrix (P : Params) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, P.β * (1 - P.εM * P.cM) * (1 - P.q) * P.p,
      P.β * (1 - P.εM * P.cM) * (1 - P.q) * P.p * P.ηh,
      P.β * (1 - P.εM * P.cM) * (1 - P.q) * P.p * P.ηa, 0;
    0, 0, P.β * (1 - P.εM * P.cM) * P.q * P.p,
      P.β * (1 - P.εM * P.cM) * P.q * P.p * P.ηh,
      P.β * (1 - P.εM * P.cM) * P.q * P.p * P.ηa, 0;
    0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0]

/-- The next-generation matrix `V` of transitions in `(E_u, E_q, I_u, I_h, I_a, I_icu)`: the exit
rates `K₁`, `σ_q`, `K₂`, `K₃`, `K₄`, `K₅` on the diagonal, and, off the diagonal, the negated
rates of progression between infected compartments. All of them lie below the diagonal except the
`(I_h, I_a)` entry `-σ_a`, because `I_a` is listed after `I_h`.

Source: Ngonghala et al. (2020), Section 3.1, the matrix `V`, whose `(I_a, E_u)` entry
`-(1 - f₁ - f₂) σ_u` of Eq. (2.1) is printed there as `-(1 - f₁ - f₂)`. -/
def transferMatrix (P : Params) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![K1 P, 0, 0, 0, 0, 0;
    -P.αu, P.σq, 0, 0, 0, 0;
    -(P.f1 * P.σu), 0, K2 P, 0, 0, 0;
    -(P.f2 * P.σu), -(P.r * P.σq), -P.φu, K3 P, -P.σa, 0;
    -((1 - P.f1 - P.f2) * P.σu), -((1 - P.r) * P.σq), 0, 0, K4 P, 0;
    0, 0, 0, -P.νh, 0, K5 P]

/-- `B_u = K₃ K₄ (1 - q) σ_u f₁`, the numerator of the symptomatic contribution to the control
reproduction number over the common denominator `K₁ K₂ K₃ K₄`.

Source: Ngonghala et al. (2020), Section 3.1, the line defining `B_u` after Eq. (3.1). -/
def Bu (P : Params) : ℝ := K3 P * K4 P * (1 - P.q) * P.σu * P.f1

/-- `B_a = K₂ K₃ {(1 - r) [(1 - q) α_u + K₁ q] + (1 - f₁ - f₂) (1 - q) σ_u}`, the numerator of the
asymptomatic contribution to the control reproduction number over the common denominator
`K₁ K₂ K₃ K₄`.

Source: Ngonghala et al. (2020), Section 3.1, the line defining `B_a` after Eq. (3.1). -/
def Ba (P : Params) : ℝ :=
  K2 P * K3 P *
    ((1 - P.r) * ((1 - P.q) * P.αu + K1 P * P.q) + (1 - P.f1 - P.f2) * (1 - P.q) * P.σu)

/-- `B_h = [(1 - q) α_u + q K₁] [(1 - r) K₂ σ_a + r K₂ K₄] +`
`(1 - q) σ_u [(1 - f₁ - f₂) K₂ σ_a + K₄ (f₁ φ_u + f₂ K₂)]`, the numerator of the hospitalized or
isolated contribution to the control reproduction number over the common denominator
`K₁ K₂ K₃ K₄`.

Source: Ngonghala et al. (2020), Section 3.1, the line defining `B_h` after Eq. (3.1). -/
def Bh (P : Params) : ℝ :=
  ((1 - P.q) * P.αu + P.q * K1 P) * ((1 - P.r) * K2 P * P.σa + P.r * K2 P * K4 P) +
    (1 - P.q) * P.σu * ((1 - P.f1 - P.f2) * K2 P * P.σa + K4 P * (P.f1 * P.φu + P.f2 * K2 P))

/-- `R_cu = β (1 - ε_M c_M) p B_u / (K₁ K₂ K₃ K₄)`, the contribution of symptomatic infectious
individuals to the control reproduction number. Lean's convention `a / 0 = 0` applies.

Source: Ngonghala et al. (2020), Section 3.1, Eq. (3.1). -/
noncomputable def Rcu (P : Params) : ℝ :=
  P.β * (1 - P.εM * P.cM) * P.p * Bu P / (K1 P * K2 P * K3 P * K4 P)

/-- `R_ca = β (1 - ε_M c_M) p η_a B_a / (K₁ K₂ K₃ K₄)`, the contribution of asymptomatic
infectious individuals to the control reproduction number. Lean's convention `a / 0 = 0` applies.

Source: Ngonghala et al. (2020), Section 3.1, Eq. (3.1). -/
noncomputable def Rca (P : Params) : ℝ :=
  P.β * (1 - P.εM * P.cM) * P.p * P.ηa * Ba P / (K1 P * K2 P * K3 P * K4 P)

/-- `R_ch = β (1 - ε_M c_M) p η_h B_h / (K₁ K₂ K₃ K₄)`, the contribution of hospitalized or
isolated individuals to the control reproduction number. Lean's convention `a / 0 = 0` applies.

Source: Ngonghala et al. (2020), Section 3.1, Eq. (3.1). -/
noncomputable def Rch (P : Params) : ℝ :=
  P.β * (1 - P.εM * P.cM) * P.p * P.ηh * Bh P / (K1 P * K2 P * K3 P * K4 P)

/-- The control reproduction number `R_c = ρ(F V⁻¹)` of the quarantine–isolation model with
face-mask use: the spectral radius of the next-generation matrix built from `newInfectionMatrix`
and `transferMatrix`, as `MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0` defines it.

Source: Ngonghala et al. (2020), Section 3.1, Eq. (3.1). -/
noncomputable def Rc (P : Params) : ℝ :=
  NextGenerationMatrix.R0 (newInfectionMatrix P) (transferMatrix P)

/-- **Control reproduction number and face-mask threshold of the quarantine–isolation model with
face-mask use.** Let the parameters `P` be admissible (`Params.Admissible`), with
`K₁ = σ_u + α_u`, `K₂ = γ_u + φ_u + δ_u`, `K₃ = γ_h + ν_h + δ_h`, `K₄ = γ_a + σ_a + δ_a`,
`K₅ = γ_icu + δ_icu` and the progression rate `σ_q` of quarantined exposed individuals all
positive. Order the infected compartments `(E_u, E_q, I_u, I_h, I_a, I_icu)` and write `ℱ` for
the new infections at the non-quarantined susceptible level `s₀` (`newInfections`), `𝒱` for the
other transitions (`transfers`), `F` and `V` for the matrices `newInfectionMatrix` and
`transferMatrix`, and `R_c` for `ρ(F V⁻¹)` (`Rc`). Then:

1. the infected part of the model's vector field is `ℱ - 𝒱` at every susceptible level `s₀` and
   every value of the infected compartments;
2. for `s₀ > 0`, `F` is the derivative of `ℱ` at the disease-free equilibrium and `V` that of
   `𝒱`; `F` is entrywise nonnegative and `V` is a nonsingular M-matrix;
3. `R_c = R_cu + R_ca + R_ch`, the contributions of symptomatic, asymptomatic and hospitalized or
   isolated infectious individuals of Eq. (3.1), the symptomatic one being
   `R_cu = β (1 - ε_M c_M) p (1 - q) f₁ σ_u / (K₁ K₂)`;
4. `F - V` is Hurwitz, that is the linearization of the infected compartments at the disease-free
   equilibrium is asymptotically stable, exactly when `R_c < 1`, and `F - V` has an eigenvalue of
   positive real part exactly when `R_c > 1`;
5. `R_c = (1 - ε_M c_M) R_c⁰`, where `R_c⁰` is the value of `R_c` at zero mask efficacy, the
   value without masks, and when `R_c⁰ > 1` the linearization of the infected compartments at the
   disease-free equilibrium, `F - V`, is asymptotically stable (Hurwitz) exactly when
   `ε_M c_M > 1 - 1 / R_c⁰`.

Source: C. N. Ngonghala, E. Iboi, S. Eikenberry, M. Scotch, C. R. MacIntyre, M. H. Bonds and
A. B. Gumel, "Mathematical assessment of the impact of non-pharmaceutical interventions on
curtailing the 2019 novel Coronavirus", Mathematical Biosciences 325 (2020), 108364,
Section 3.1: the matrices `F` and `V`, Eq. (3.1) and Theorem 3.1,
https://doi.org/10.1016/j.mbs.2020.108364. The source states Theorem 3.1 as local asymptotic
stability of the disease-free equilibrium when `R_c < 1` and instability when `R_c > 1`; because
the model's disease-free states form a line of equilibria, item 4 states the threshold for the
linearized infected compartments, which is what the next-generation method of van den
Driessche–Watmough gives. Item 5 is derived here; the source does not state it. -/
theorem_wanted control_reproduction_number_and_face_mask_threshold (P : Params)
    (hP : P.Admissible) (hK1 : 0 < K1 P) (hK2 : 0 < K2 P) (hK3 : 0 < K3 P) (hK4 : 0 < K4 P)
    (hK5 : 0 < K5 P) (hσq : 0 < P.σq) :
    (∀ (s₀ : ℝ) (y : Fin 6 → ℝ),
        ![(field P (infectedState s₀ y)).Eu, (field P (infectedState s₀ y)).Eq,
            (field P (infectedState s₀ y)).Iu, (field P (infectedState s₀ y)).Ih,
            (field P (infectedState s₀ y)).Ia, (field P (infectedState s₀ y)).Iicu] =
          newInfections P s₀ y - transfers P y) ∧
      (∀ s₀ : ℝ, 0 < s₀ → HasFDerivAt (newInfections P s₀)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix P))) 0) ∧
      HasFDerivAt (transfers P)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix P))) 0 ∧
      (∀ i j, 0 ≤ newInfectionMatrix P i j) ∧
      (transferMatrix P).IsNonsingularMMatrix ∧
      Rc P = Rcu P + Rca P + Rch P ∧
      Rcu P = P.β * (1 - P.εM * P.cM) * P.p * (1 - P.q) * P.f1 * P.σu / (K1 P * K2 P) ∧
      ((newInfectionMatrix P - transferMatrix P).IsHurwitz ↔ Rc P < 1) ∧
      ((∃ μ ∈ spectrum ℂ ((newInfectionMatrix P - transferMatrix P).map (algebraMap ℝ ℂ)),
          0 < μ.re) ↔ 1 < Rc P) ∧
      Rc P = (1 - P.εM * P.cM) * Rc { P with εM := 0 } ∧
      (1 < Rc { P with εM := 0 } →
        ((newInfectionMatrix P - transferMatrix P).IsHurwitz ↔
          1 - 1 / Rc { P with εM := 0 } < P.εM * P.cM))

end WantedExt.Biology.Epidemiology.FaceMaskControlReproductionWanted
