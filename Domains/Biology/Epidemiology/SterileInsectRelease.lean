/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import MathlibExt.Analysis.ODE.FeedbackRatioBound

/-!
# Sterile insect releases: basic offspring number and feedback elimination

Bliman's model of an *Aedes* mosquito population has an aquatic phase `E`, fertile males `M`
and females `F` inseminated by fertile males. With egg-laying rate `β_E`, carrying capacity
`K`, emergence rate `ν_E`, female fraction `ν ∈ (0, 1)` and mortalities `δ_E, δ_M, δ_F`, the
uncontrolled system (1) is

  `E' = β_E F (1 - E / K) - (ν_E + δ_E) E`,
  `M' = (1 - ν) ν_E E - δ_M M`,
  `F' = ν ν_E E - δ_F F`.

Sterile males `M_s`, released at rate `u ≥ 0` and dying at rate `δ_s`, follow
`M_s' = u - δ_s M_s`, and the controlled system (2) replaces the female recruitment by
`ν ν_E E M / (M + γ M_s)`, where `γ > 0` is the relative mating competitiveness of sterile
males. The fraction `M / (M + γ M_s)` follows Lean's convention `x / 0 = 0` when
`M + γ M_s = 0`.

`Params` bundles the nine positive parameters (with `ν < 1`). `IsSolution` and
`IsControlledSolution` are classical forward solutions on `[0, ∞)` (right derivatives within
`[0, ∞)`) that stay in the closed nonnegative orthant, the state space of the model; the
control `u` is any nonnegative function for which `M_s` solves its equation.
`ConvergesExp E M F` says that `E`, `M` and `F` are bounded by `C e^{-λ t}` for some `C` and
some `λ > 0`.

## Main results

* `isEquilibrium_iff_of_offspringNumber_le_one`,
  `isEquilibrium_iff_of_one_lt_offspringNumber`: with the basic offspring number
  `𝒩 = β_E ν ν_E / ((ν_E + δ_E) δ_F)`, the extinction state is the only nonnegative
  equilibrium when `𝒩 ≤ 1`, and the nonnegative equilibria are the extinction state and
  `positiveEquilibrium p = K (1 - 1/𝒩) (1, (1 - ν) ν_E / δ_M, ν ν_E / δ_F)` when `𝒩 > 1`
  (Theorem 1, Eq. (3)); `positiveEquilibrium_pos` shows its entries are positive.
* `exists_exp_bound_of_offspringNumber_lt_one`: for `𝒩 < 1` there are `C` and `λ > 0` such
  that every solution satisfies `E(t), M(t), F(t) ≤ C e^{-λ t} (E(0) + M(0) + F(0))`, so the
  extinction state is globally exponentially stable on the nonnegative orthant (Theorem 1).
* `IsControlledSolution.convergesExp_of_apparentNumber_le`: if the apparent reproduction
  number `𝒩_app(t) = 𝒩 M(t) / (M(t) + γ M_s(t))` stays at most some `θ ∈ (0, 1)` for
  `t ≥ T ≥ 0`, then `(E, M, F)` converges exponentially to `0` (Theorem 2, Eq. (4); the constants
  depend on the trajectory).
* `IsControlledSolution.convergesExp_of_feedback`: if `α > (𝒩 - 1) / γ`, `ω > 0` and
  `u ≥ α |M'|_+ + ω α M + (δ_s - ω) M_s` for `t ≥ 0`, then `(E, M, F)` converges exponentially
  to `0` (Theorem 3, Eq. (12)).
* `IsControlledSolution.convergesExp_of_robustFeedback`: the same conclusion when the release
  rate dominates the expression built from lower bounds `γ^L, ν^L, δ_M^L` and upper bounds
  `𝒩^U, ν_E^U, δ_s^U` of the parameters and from bounds `E^U ≥ E`, `M^U ≥ M`, `M_s^L ≤ M_s`
  of the states, with `0 < γ^L`, `α > (𝒩^U - 1) / γ^L` and
  `ω ≥ max(δ_M^L, δ_s^U)`, `ω > 0` (Theorem 4).
* `IsClampedSolution.convergesExp_of_observerFeedback`: for the system (16a), in which
  `1 - E / K` is replaced by `|1 - E / K|_+`, and the interval observer (16b) driven by the
  measured total male count `M + M_s` with gain `ω_M`, the release rule (17) built from the
  observer gives exponential convergence of `(E, M, F)` to `0` along every trajectory on which
  `M ≤ M^U` and `M_s^L ≤ M_s` for `t ≥ 0` and `M_s^L(0) ≥ 0` (Theorem 6). That the order (18)
  propagates from `t = 0` is recorded in
  `WantedExt.Biology.Epidemiology.SterileInsectReleaseWanted`, together with the global
  stability statements of Theorem 1 for `𝒩 = 1` and `𝒩 > 1`.

## References

* P.-A. Bliman, *Basic offspring number and robust feedback design for the biological control
  of vectors by sterile insect release technique*, Proceedings of the 2025 European Control
  Conference (ECC), Thessaloniki, 2025; preprint arXiv:2410.23729v2, Sections II–VI,
  Theorems 1–4 and 6.
-/

@[expose] public section

open Real Set

namespace Domains.Biology.Epidemiology.SterileInsectRelease

/-- **Parameters of the sterile insect release model.** The egg-laying rate `βE`, the carrying
capacity `K`, the emergence rate `νE`, the female fraction `ν` of emerging adults, the
mortalities `δE`, `δM`, `δF` of the aquatic phase, fertile males and inseminated females, the
mortality `δs` of sterile males and the relative mating competitiveness `γ` of sterile males.
All nine are positive and `ν < 1`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eqs. (1) and (2). -/
structure Params where
  /-- Egg-laying rate of an inseminated female. -/
  βE : ℝ
  /-- Carrying capacity of the aquatic phase. -/
  K : ℝ
  /-- Emergence rate from the aquatic phase. -/
  νE : ℝ
  /-- Female fraction of emerging adults. -/
  ν : ℝ
  /-- Mortality of the aquatic phase. -/
  δE : ℝ
  /-- Mortality of fertile males. -/
  δM : ℝ
  /-- Mortality of inseminated females. -/
  δF : ℝ
  /-- Mortality of sterile males. -/
  δs : ℝ
  /-- Relative mating competitiveness of sterile males. -/
  γ : ℝ
  βE_pos : 0 < βE
  K_pos : 0 < K
  νE_pos : 0 < νE
  ν_pos : 0 < ν
  ν_lt_one : ν < 1
  δE_pos : 0 < δE
  δM_pos : 0 < δM
  δF_pos : 0 < δF
  δs_pos : 0 < δs
  γ_pos : 0 < γ

/-- **Basic offspring number.** `𝒩 = βE ν νE / ((νE + δE) δF)`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1. -/
noncomputable def offspringNumber (p : Params) : ℝ :=
  p.βE * p.ν * p.νE / ((p.νE + p.δE) * p.δF)

/-- **Aquatic-phase vector field.** `βE F (1 - E / K) - (νE + δE) E`, the right-hand side of
Eqs. (1a) and (2a).

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eqs. (1a) and (2a). -/
noncomputable def aquaticField (p : Params) (E F : ℝ) : ℝ :=
  p.βE * F * (1 - E / p.K) - (p.νE + p.δE) * E

/-- **Fertile-male vector field.** `(1 - ν) νE E - δM M`, the right-hand side of Eqs. (1b) and
(2b).

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eqs. (1b) and (2b). -/
def maleField (p : Params) (E M : ℝ) : ℝ :=
  (1 - p.ν) * p.νE * E - p.δM * M

/-- **Female vector field without sterile males.** `ν νE E - δF F`, the right-hand side of
Eq. (1c).

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eq. (1c). -/
def femaleField (p : Params) (E F : ℝ) : ℝ :=
  p.ν * p.νE * E - p.δF * F

/-- **Fertile mating fraction.** `M / (M + γ Ms)`, with Lean's convention `x / 0 = 0`, so the
fraction is `0` when `M + γ Ms = 0`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eq. (2c). -/
noncomputable def matingFraction (p : Params) (M Ms : ℝ) : ℝ :=
  M / (M + p.γ * Ms)

/-- **Female vector field with sterile males.** `ν νE E · M / (M + γ Ms) - δF F`, the
right-hand side of Eq. (2c), with the fraction `matingFraction p M Ms`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eq. (2c). -/
noncomputable def controlledFemaleField (p : Params) (E M F Ms : ℝ) : ℝ :=
  p.ν * p.νE * E * matingFraction p M Ms - p.δF * F

/-- **Sterile-male vector field.** `u - δs Ms`, the right-hand side of Eq. (2d) for the release
rate `u`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eq. (2d). -/
def sterileField (p : Params) (u Ms : ℝ) : ℝ :=
  u - p.δs * Ms

/-- **Equilibrium of the uncontrolled system.** The three right-hand sides of Eq. (1) vanish at
`(E, M, F)`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A. -/
def IsEquilibrium (p : Params) (E M F : ℝ) : Prop :=
  aquaticField p E F = 0 ∧ maleField p E M = 0 ∧ femaleField p E F = 0

/-- **Positive equilibrium.** `K (1 - 1/𝒩) (1, (1 - ν) νE / δM, ν νE / δF)` with
`𝒩 = offspringNumber p`, as a triple `(E, M, F)`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Eq. (3). -/
noncomputable def positiveEquilibrium (p : Params) : ℝ × ℝ × ℝ :=
  (p.K * (1 - 1 / offspringNumber p),
    p.K * (1 - 1 / offspringNumber p) * ((1 - p.ν) * p.νE / p.δM),
    p.K * (1 - 1 / offspringNumber p) * (p.ν * p.νE / p.δF))

/-- **Solution of the uncontrolled system in the nonnegative orthant.** For every `t ≥ 0`, the
functions `E`, `M`, `F` have right derivatives within `[0, ∞)` given by Eq. (1) at
`(E t, M t, F t)`, and `E t`, `M t`, `F t` are nonnegative.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eq. (1). -/
def IsSolution (p : Params) (E M F : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt E (aquaticField p (E t) (F t)) (Ici 0) t ∧
    HasDerivWithinAt M (maleField p (E t) (M t)) (Ici 0) t ∧
    HasDerivWithinAt F (femaleField p (E t) (F t)) (Ici 0) t ∧
    0 ≤ E t ∧ 0 ≤ M t ∧ 0 ≤ F t

/-- **Solution of the controlled system in the nonnegative orthant.** For every `t ≥ 0`, the
release rate `u t` is nonnegative, the functions `E`, `M`, `F`, `Ms` have right derivatives
within `[0, ∞)` given by Eq. (2) at `(E t, M t, F t, Ms t)` and `u t`, and `E t`, `M t`, `F t`,
`Ms t` are nonnegative.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section II, Eq. (2). -/
def IsControlledSolution (p : Params) (u E M F Ms : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    0 ≤ u t ∧
    HasDerivWithinAt E (aquaticField p (E t) (F t)) (Ici 0) t ∧
    HasDerivWithinAt M (maleField p (E t) (M t)) (Ici 0) t ∧
    HasDerivWithinAt F (controlledFemaleField p (E t) (M t) (F t) (Ms t)) (Ici 0) t ∧
    HasDerivWithinAt Ms (sterileField p (u t) (Ms t)) (Ici 0) t ∧
    0 ≤ E t ∧ 0 ≤ M t ∧ 0 ≤ F t ∧ 0 ≤ Ms t

/-- **Apparent reproduction number.** `𝒩 M / (M + γ Ms)` with `𝒩 = offspringNumber p` and the
fraction `matingFraction p M Ms`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-B, Theorem 2. -/
noncomputable def apparentNumber (p : Params) (M Ms : ℝ) : ℝ :=
  offspringNumber p * matingFraction p M Ms

/-- **Minimal release rate of the state feedback.**
`α max(M', 0) + ω α M + (δs - ω) Ms` with `M' = maleField p E M`, the right-hand side of
Eq. (12).

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section IV, Eq. (12). -/
def feedbackBound (p : Params) (α ω E M Ms : ℝ) : ℝ :=
  α * max (maleField p E M) 0 + ω * α * M + (p.δs - ω) * Ms

/-- **Exponential convergence to the extinction state.** There are `C` and `lam > 0` with
`|E t|`, `|M t|` and `|F t|` at most `C * exp (-lam * t)` for every `t ≥ 0`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-B, Theorem 2. -/
def ConvergesExp (E M F : ℝ → ℝ) : Prop :=
  ∃ C lam : ℝ, 0 < lam ∧ ∀ t, 0 ≤ t →
    |E t| ≤ C * exp (-lam * t) ∧ |M t| ≤ C * exp (-lam * t) ∧ |F t| ≤ C * exp (-lam * t)

/-- **Aquatic-phase vector field with a clamped saturation factor.**
`βE F max(1 - E / K, 0) - (νE + δE) E`, the field of system (16), which replaces `1 - E / K` by
its positive part.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section VI-B, Eq. (16). -/
noncomputable def clampedAquaticField (p : Params) (E F : ℝ) : ℝ :=
  p.βE * F * max (1 - E / p.K) 0 - (p.νE + p.δE) * E

/-- **Male component of the interval observer.** `maleField p E MU + ωM (Mtot - MsL - MU)`, the
male component of Eq. (16b) with gain `ωM`, measured total male count `Mtot`, aquatic estimate
`E`, male estimate `MU` and sterile-male estimate `MsL`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section VI-B, Eq. (16b). -/
def observerMaleField (p : Params) (ωM Mtot E MU MsL : ℝ) : ℝ :=
  maleField p E MU + ωM * (Mtot - MsL - MU)

/-- **Solution of the clamped controlled system in the nonnegative orthant.** As
`IsControlledSolution`, with the aquatic field `clampedAquaticField p` of Eq. (16a) in place of
`aquaticField p`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section VI-B, Eq. (16a). -/
def IsClampedSolution (p : Params) (u E M F Ms : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    0 ≤ u t ∧
    HasDerivWithinAt E (clampedAquaticField p (E t) (F t)) (Ici 0) t ∧
    HasDerivWithinAt M (maleField p (E t) (M t)) (Ici 0) t ∧
    HasDerivWithinAt F (controlledFemaleField p (E t) (M t) (F t) (Ms t)) (Ici 0) t ∧
    HasDerivWithinAt Ms (sterileField p (u t) (Ms t)) (Ici 0) t ∧
    0 ≤ E t ∧ 0 ≤ M t ∧ 0 ≤ F t ∧ 0 ≤ Ms t

/-- **Trajectory of the interval observer.** For every `t ≥ 0`, the estimates `EU`, `MU`, `FU`,
`MsL` have right derivatives within `[0, ∞)` given by Eq. (16b): the clamped field
`clampedAquaticField p (EU t) (FU t)`, the observer male field
`observerMaleField p ωM (Mtot t) (EU t) (MU t) (MsL t)`, the female field
`controlledFemaleField p (EU t) (MU t) (FU t) (MsL t)` and `sterileField p (u t) (MsL t)`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section VI-B, Eq. (16b). -/
def IsObserver (p : Params) (ωM : ℝ) (u Mtot EU MU FU MsL : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt EU (clampedAquaticField p (EU t) (FU t)) (Ici 0) t ∧
    HasDerivWithinAt MU (observerMaleField p ωM (Mtot t) (EU t) (MU t) (MsL t)) (Ici 0) t ∧
    HasDerivWithinAt FU (controlledFemaleField p (EU t) (MU t) (FU t) (MsL t)) (Ici 0) t ∧
    HasDerivWithinAt MsL (sterileField p (u t) (MsL t)) (Ici 0) t

/-! ### Equilibria -/

/-- **The basic offspring number is positive.** For every parameter set `p`,
`0 < offspringNumber p`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1. -/
theorem offspringNumber_pos (p : Params) : 0 < offspringNumber p := by
  have := p.βE_pos; have := p.ν_pos; have := p.νE_pos; have := p.δE_pos; have := p.δF_pos
  unfold offspringNumber
  positivity

private theorem ννE_eq (p : Params) :
    p.ν * p.νE = offspringNumber p * ((p.νE + p.δE) * p.δF / p.βE) := by
  have := p.βE_pos; have := p.νE_pos; have := p.δE_pos; have := p.δF_pos
  unfold offspringNumber
  field_simp

private theorem eq_of_isEquilibrium {p : Params} {E M F : ℝ} (h : IsEquilibrium p E M F) :
    M = (1 - p.ν) * p.νE * E / p.δM ∧ F = p.ν * p.νE * E / p.δF ∧
      E * (offspringNumber p * (1 - E / p.K) - 1) = 0 := by
  obtain ⟨hA, hM, hF⟩ := h
  unfold aquaticField at hA; unfold maleField at hM; unfold femaleField at hF
  have := p.βE_pos; have := p.νE_pos; have := p.δE_pos; have := p.δF_pos; have := p.δM_pos
  have hF' : F = p.ν * p.νE * E / p.δF := by field_simp; linarith
  refine ⟨by field_simp; linarith, hF', ?_⟩
  rw [hF'] at hA
  unfold offspringNumber
  have hs : 0 < p.νE + p.δE := by linarith
  field_simp
  field_simp at hA
  linarith

/-- **Only the extinction equilibrium when `𝒩 ≤ 1`.** If `offspringNumber p ≤ 1` and
`E ≥ 0`, then `(E, M, F)` is an equilibrium of the uncontrolled system exactly when
`E = M = F = 0`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1. -/
theorem isEquilibrium_iff_of_offspringNumber_le_one {p : Params}
    (hN : offspringNumber p ≤ 1) {E M F : ℝ} (hE : 0 ≤ E) :
    IsEquilibrium p E M F ↔ E = 0 ∧ M = 0 ∧ F = 0 := by
  constructor
  · intro h
    obtain ⟨hM, hF, hE'⟩ := eq_of_isEquilibrium h
    have hE0 : E = 0 := by
      by_contra hne
      have hpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hne)
      have h1 : offspringNumber p * (1 - E / p.K) - 1 = 0 := by
        rcases mul_eq_zero.1 hE' with h | h
        · exact absurd h hpos.ne'
        · exact h
      have hK : 0 < E / p.K := div_pos hpos p.K_pos
      have hN0 := offspringNumber_pos p
      nlinarith
    subst hE0
    refine ⟨rfl, by simp [hM], by simp [hF]⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [IsEquilibrium, aquaticField, maleField, femaleField]

/-- **The two nonnegative equilibria when `𝒩 > 1`.** If `1 < offspringNumber p` and
`E ≥ 0`, then `(E, M, F)` is an equilibrium of the uncontrolled system exactly when it is the
extinction state or `positiveEquilibrium p`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1 and Eq. (3). -/
theorem isEquilibrium_iff_of_one_lt_offspringNumber {p : Params}
    (hN : 1 < offspringNumber p) {E M F : ℝ} (hE : 0 ≤ E) :
    IsEquilibrium p E M F ↔ (E = 0 ∧ M = 0 ∧ F = 0) ∨ (E, M, F) = positiveEquilibrium p := by
  have hN0 := offspringNumber_pos p
  have := p.K_pos; have := p.δM_pos; have := p.δF_pos
  constructor
  · intro h
    obtain ⟨hM, hF, hE'⟩ := eq_of_isEquilibrium h
    rcases mul_eq_zero.1 hE' with h0 | h1
    · subst h0
      exact Or.inl ⟨rfl, by simp [hM], by simp [hF]⟩
    · right
      have hEeq : E = p.K * (1 - 1 / offspringNumber p) := by
        field_simp
        field_simp at h1
        linarith
      simp only [positiveEquilibrium, Prod.mk.injEq]
      refine ⟨hEeq, ?_, ?_⟩
      · rw [hM, hEeq]; ring
      · rw [hF, hEeq]; ring
  · rintro (⟨rfl, rfl, rfl⟩ | h)
    · simp [IsEquilibrium, aquaticField, maleField, femaleField]
    · simp only [positiveEquilibrium, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := p.βE_pos; have := p.νE_pos; have := p.δE_pos; have := p.ν_pos
      refine ⟨?_, ?_, ?_⟩
      · unfold aquaticField offspringNumber
        field_simp
        ring
      · unfold maleField; field_simp; ring
      · unfold femaleField; field_simp; ring

/-- **The positive equilibrium has positive entries.** If `1 < offspringNumber p`, the three
entries of `positiveEquilibrium p` are positive.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1 and Eq. (3). -/
theorem positiveEquilibrium_pos {p : Params} (hN : 1 < offspringNumber p) :
    0 < (positiveEquilibrium p).1 ∧ 0 < (positiveEquilibrium p).2.1 ∧
      0 < (positiveEquilibrium p).2.2 := by
  have h1 : 0 < 1 - 1 / offspringNumber p := by
    have : 1 / offspringNumber p < 1 := (div_lt_one (by linarith)).2 hN
    linarith
  have hK := p.K_pos
  have hν : 0 < 1 - p.ν := by linarith [p.ν_lt_one]
  have := p.νE_pos; have := p.δM_pos; have := p.δF_pos; have := p.ν_pos
  refine ⟨by simp only [positiveEquilibrium]; positivity, ?_, ?_⟩ <;>
    simp only [positiveEquilibrium] <;> positivity

/-! ### Exponential decay through a linear comparison system -/

private theorem le_exp_mul_sub {V V' : ℝ → ℝ} {a T : ℝ} (hT : 0 ≤ T)
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (V' t) (Ici 0) t)
    (hb : ∀ t, T ≤ t → V' t ≤ -a * V t) {t : ℝ} (ht : T ≤ t) :
    V t ≤ exp (-a * (t - T)) * V T := by
  have hanti : AntitoneOn (fun τ => exp (a * τ) * V τ) (Ici T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (f' := fun τ => exp (a * τ) * (a * 1) * V τ + exp (a * τ) * V' τ) ?_ ?_ ?_
    · intro x hx
      have hx0 : 0 ≤ x := hT.trans hx
      have he : HasDerivAt (fun τ => exp (a * τ)) (exp (a * x) * (a * 1)) x :=
        ((hasDerivAt_id' x).const_mul a).exp
      exact he.continuousAt.continuousWithinAt.mul
        ((hV x hx0).continuousWithinAt.mono (Ici_subset_Ici.2 hT))
    · intro x hx
      rw [interior_Ici] at hx ⊢
      have hx0 : 0 ≤ x := hT.trans hx.le
      have he : HasDerivAt (fun τ => exp (a * τ)) (exp (a * x) * (a * 1)) x :=
        ((hasDerivAt_id' x).const_mul a).exp
      exact he.hasDerivWithinAt.mul
        ((hV x hx0).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 hT)))
    · intro x hx
      rw [interior_Ici] at hx
      have h1 := hb x hx.le
      have h2 := exp_pos (a * x)
      have h3 := mul_le_mul_of_nonneg_left h1 h2.le
      nlinarith
  have h := hanti (Set.mem_Ici.2 le_rfl) ht ht
  have hV : V t = exp (-(a * t)) * (exp (a * t) * V t) := by
    rw [← mul_assoc, ← exp_add]; simp
  calc V t = exp (-(a * t)) * (exp (a * t) * V t) := hV
    _ ≤ exp (-(a * t)) * (exp (a * T) * V T) :=
        mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = exp (-a * (t - T)) * V T := by
        rw [← mul_assoc, ← exp_add, show -(a * t) + a * T = -a * (t - T) by ring]

private theorem aquaticField_le (p : Params) {E F : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F) :
    aquaticField p E F ≤ p.βE * F - (p.νE + p.δE) * E := by
  have : 0 ≤ p.βE * F * (E / p.K) := by
    have := p.βE_pos; have := p.K_pos; positivity
  simp only [aquaticField]
  nlinarith

private theorem clampedAquaticField_le (p : Params) {E F : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F) :
    clampedAquaticField p E F ≤ p.βE * F - (p.νE + p.δE) * E := by
  have h1 : max (1 - E / p.K) 0 ≤ 1 :=
    max_le (by linarith [div_nonneg hE p.K_pos.le]) zero_le_one
  have h2 : 0 ≤ p.βE * F := mul_nonneg p.βE_pos.le hF
  have := mul_le_mul_of_nonneg_left h1 h2
  simp only [clampedAquaticField]
  linarith

private theorem decay_core (p : Params) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ j k lam : ℝ, 0 < j ∧ 0 < k ∧ 0 < lam ∧
      ∀ (T : ℝ) (E M F dE dM dF : ℝ → ℝ), 0 ≤ T →
        (∀ t, 0 ≤ t → HasDerivWithinAt E (dE t) (Ici 0) t) →
        (∀ t, 0 ≤ t → HasDerivWithinAt M (dM t) (Ici 0) t) →
        (∀ t, 0 ≤ t → HasDerivWithinAt F (dF t) (Ici 0) t) →
        (∀ t, 0 ≤ t → 0 ≤ E t ∧ 0 ≤ M t ∧ 0 ≤ F t) →
        (∀ t, T ≤ t → dE t ≤ p.βE * F t - (p.νE + p.δE) * E t) →
        (∀ t, T ≤ t → dM t ≤ (1 - p.ν) * p.νE * E t - p.δM * M t) →
        (∀ t, T ≤ t → dF t ≤ θ * ((p.νE + p.δE) * p.δF / p.βE) * E t - p.δF * F t) →
        ∀ t, T ≤ t → E t + j * M t + k * F t ≤
          exp (-lam * (t - T)) * (E T + j * M T + k * F T) := by
  have hβ := p.βE_pos; have hd := p.δF_pos; have hδM := p.δM_pos
  have hs : 0 < p.νE + p.δE := add_pos p.νE_pos p.δE_pos
  have hc : 0 < (1 - p.ν) * p.νE := mul_pos (by linarith [p.ν_lt_one]) p.νE_pos
  have h1θ : 0 < 1 + θ := by linarith
  have h1θ' : 0 < 1 - θ := by linarith
  set s := p.νE + p.δE with hs_def
  set c := (1 - p.ν) * p.νE with hc_def
  set k := 2 * p.βE / (p.δF * (1 + θ)) with hk_def
  set j := s * (1 - θ) / (2 * (1 + θ) * c) with hj_def
  set l1 := s * (1 - θ) / (2 * (1 + θ)) with hl1_def
  set l3 := p.δF * (1 - θ) / 2 with hl3_def
  have hk : 0 < k := by positivity
  have hj : 0 < j := by positivity
  have hl1 : 0 < l1 := by positivity
  have hl3 : 0 < l3 := by positivity
  refine ⟨j, k, min l1 (min p.δM l3), hj, hk, lt_min hl1 (lt_min hδM hl3), ?_⟩
  intro T E M F dE dM dF hT hE hM hF hnn hdE hdM hdF t ht
  have e1 : -s + j * c + k * (θ * (s * p.δF / p.βE)) = -l1 := by
    rw [hj_def, hk_def, hl1_def]; field_simp; ring
  have e3 : p.βE - k * p.δF = -(l3 * k) := by
    rw [hk_def, hl3_def]; field_simp; ring
  refine le_exp_mul_sub (V := fun τ => E τ + j * M τ + k * F τ)
    (V' := fun τ => dE τ + j * dM τ + k * dF τ) hT ?_ ?_ ht
  · intro τ hτ
    exact ((hE τ hτ).add ((hM τ hτ).const_mul j)).add ((hF τ hτ).const_mul k)
  · intro τ hτ
    have hτ0 : 0 ≤ τ := hT.trans hτ
    obtain ⟨h1, h2, h3⟩ := hnn τ hτ0
    set lam := min l1 (min p.δM l3)
    have a1 : j * dM τ ≤ j * (c * E τ - p.δM * M τ) :=
      mul_le_mul_of_nonneg_left (hdM τ hτ) hj.le
    have a2 : k * dF τ ≤ k * (θ * (s * p.δF / p.βE) * E τ - p.δF * F τ) :=
      mul_le_mul_of_nonneg_left (hdF τ hτ) hk.le
    have b1 : lam * E τ ≤ l1 * E τ := mul_le_mul_of_nonneg_right (min_le_left _ _) h1
    have b2 : lam * (j * M τ) ≤ p.δM * (j * M τ) :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        (mul_nonneg hj.le h2)
    have b3 : lam * (k * F τ) ≤ l3 * (k * F τ) :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (mul_nonneg hk.le h3)
    have key1 : (-s + j * c + k * (θ * (s * p.δF / p.βE))) * E τ = -l1 * E τ := by rw [e1]
    have key3 : (p.βE - k * p.δF) * F τ = -(l3 * k) * F τ := by rw [e3]
    have := hdE τ hτ
    linarith

private theorem convergesExp_of_weighted {E M F : ℝ → ℝ} {j k lam T : ℝ} (hj : 0 < j)
    (hk : 0 < k) (hT : 0 ≤ T)
    (hcont : ∀ t, 0 ≤ t → ContinuousWithinAt E (Ici 0) t ∧ ContinuousWithinAt M (Ici 0) t ∧
      ContinuousWithinAt F (Ici 0) t)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ E t ∧ 0 ≤ M t ∧ 0 ≤ F t) (hlam : 0 < lam)
    (hdec : ∀ t, T ≤ t → E t + j * M t + k * F t ≤
      exp (-lam * (t - T)) * (E T + j * M T + k * F T)) :
    ConvergesExp E M F := by
  set V : ℝ → ℝ := fun t => E t + j * M t + k * F t with hV_def
  have hVc : ContinuousOn V (Icc 0 T) := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hcont t ht.1
    exact ((h1.add (continuousWithinAt_const.mul h2)).add
      (continuousWithinAt_const.mul h3)).mono Icc_subset_Ici_self
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hVc
  have hVnn : ∀ t, 0 ≤ t → 0 ≤ V t := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hnn t ht
    simp only [hV_def]; positivity
  set ψ := min 1 (min j k) with hψ_def
  have hψ : 0 < ψ := lt_min one_pos (lt_min hj hk)
  set D := max B (V T)
  have hD : 0 ≤ D := (hVnn T hT).trans (le_max_right _ _)
  have hVt : ∀ t, 0 ≤ t → V t ≤ D * exp (lam * T) * exp (-lam * t) := by
    intro t ht
    rcases le_total t T with h | h
    · have h1 := hB t ⟨ht, h⟩
      rw [Real.norm_eq_abs] at h1
      have hle : V t ≤ D := (le_abs_self _).trans (h1.trans (le_max_left _ _))
      have hexp : 1 ≤ exp (lam * T) * exp (-lam * t) := by
        rw [← exp_add]; exact one_le_exp (by nlinarith)
      nlinarith
    · have h1 := hdec t h
      have heq : exp (-lam * (t - T)) = exp (lam * T) * exp (-lam * t) := by
        rw [← exp_add]; congr 1; ring
      have h2 : V T ≤ D := le_max_right _ _
      have h3 : 0 ≤ exp (lam * T) * exp (-lam * t) := by positivity
      calc V t ≤ exp (-lam * (t - T)) * V T := h1
        _ = exp (lam * T) * exp (-lam * t) * V T := by rw [heq]
        _ ≤ exp (lam * T) * exp (-lam * t) * D := mul_le_mul_of_nonneg_left h2 h3
        _ = D * exp (lam * T) * exp (-lam * t) := by ring
  refine ⟨D / ψ * exp (lam * T), lam, hlam, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hnn t ht
  have hv := hVt t ht
  have hψ1 : ψ ≤ 1 := min_le_left _ _
  have hψj : ψ ≤ j := (min_le_right _ _).trans (min_le_left _ _)
  have hψk : ψ ≤ k := (min_le_right _ _).trans (min_le_right _ _)
  have hbound : ∀ x, 0 ≤ x → ψ * x ≤ V t → |x| ≤ D / ψ * exp (lam * T) * exp (-lam * t) := by
    intro x hx hxV
    rw [abs_of_nonneg hx, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hψ]
    nlinarith
  refine ⟨hbound _ h1 ?_, hbound _ h2 ?_, hbound _ h3 ?_⟩ <;> simp only [hV_def]
  · nlinarith [mul_le_mul_of_nonneg_right hψ1 h1, mul_nonneg hj.le h2, mul_nonneg hk.le h3]
  · nlinarith [mul_le_mul_of_nonneg_right hψj h2, mul_nonneg hk.le h3]
  · nlinarith [mul_le_mul_of_nonneg_right hψk h3, mul_nonneg hj.le h2]

/-- **Global exponential stability of extinction when `𝒩 < 1`.** If `offspringNumber p < 1`,
there are `C` and `lam > 0` such that every solution `(E, M, F)` of the uncontrolled system in
the nonnegative orthant satisfies `E t`, `M t`, `F t ≤ C * exp (-lam * t) * (E 0 + M 0 + F 0)`
for every `t ≥ 0`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1. -/
theorem exists_exp_bound_of_offspringNumber_lt_one {p : Params} (hN : offspringNumber p < 1) :
    ∃ C lam : ℝ, 0 < lam ∧ ∀ E M F : ℝ → ℝ, IsSolution p E M F → ∀ t, 0 ≤ t →
      E t ≤ C * exp (-lam * t) * (E 0 + M 0 + F 0) ∧
      M t ≤ C * exp (-lam * t) * (E 0 + M 0 + F 0) ∧
      F t ≤ C * exp (-lam * t) * (E 0 + M 0 + F 0) := by
  obtain ⟨j, k, lam, hj, hk, hlam, hcore⟩ := decay_core p (offspringNumber_pos p) hN
  set ψ := min 1 (min j k) with hψ_def
  have hψ : 0 < ψ := lt_min one_pos (lt_min hj hk)
  set Q := max 1 (max j k) with hQ_def
  refine ⟨Q / ψ, lam, hlam, fun E M F h t ht => ?_⟩
  have hdec := hcore 0 E M F (fun τ => aquaticField p (E τ) (F τ))
    (fun τ => maleField p (E τ) (M τ)) (fun τ => femaleField p (E τ) (F τ)) le_rfl
    (fun τ hτ => (h τ hτ).1) (fun τ hτ => (h τ hτ).2.1) (fun τ hτ => (h τ hτ).2.2.1)
    (fun τ hτ => ⟨(h τ hτ).2.2.2.1, (h τ hτ).2.2.2.2.1, (h τ hτ).2.2.2.2.2⟩)
    (fun τ hτ => aquaticField_le p (h τ hτ).2.2.2.1 (h τ hτ).2.2.2.2.2)
    (fun τ hτ => le_of_eq rfl)
    (fun τ hτ => by simp only [femaleField, ννE_eq p, le_refl]) t ht
  obtain ⟨-, -, -, h1, h2, h3⟩ := h t ht
  obtain ⟨-, -, -, g1, g2, g3⟩ := h 0 le_rfl
  rw [sub_zero] at hdec
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hQj : j ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hQk : k ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
  have hV0 : E 0 + j * M 0 + k * F 0 ≤ Q * (E 0 + M 0 + F 0) := by
    nlinarith [mul_le_mul_of_nonneg_right hQj g2, mul_le_mul_of_nonneg_right hQk g3]
  have hψ1 : ψ ≤ 1 := min_le_left _ _
  have hψj : ψ ≤ j := (min_le_right _ _).trans (min_le_left _ _)
  have hψk : ψ ≤ k := (min_le_right _ _).trans (min_le_right _ _)
  have he := exp_pos (-lam * t)
  have hVt : E t + j * M t + k * F t ≤ exp (-lam * t) * (Q * (E 0 + M 0 + F 0)) :=
    hdec.trans (mul_le_mul_of_nonneg_left hV0 he.le)
  have hbound : ∀ x, 0 ≤ x → ψ * x ≤ E t + j * M t + k * F t →
      x ≤ Q / ψ * exp (-lam * t) * (E 0 + M 0 + F 0) := by
    intro x hx hxV
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hψ]
    nlinarith
  refine ⟨hbound _ h1 ?_, hbound _ h2 ?_, hbound _ h3 ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hψ1 h1, mul_nonneg hj.le h2, mul_nonneg hk.le h3]
  · nlinarith [mul_le_mul_of_nonneg_right hψj h2, mul_nonneg hk.le h3]
  · nlinarith [mul_le_mul_of_nonneg_right hψk h3, mul_nonneg hj.le h2]

/-! ### The apparent reproduction number -/

private theorem convergesExp_aux (p : Params) {θ T : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hT : 0 ≤ T) {E M F Ms dE : ℝ → ℝ}
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (dE t) (Ici 0) t)
    (hM : ∀ t, 0 ≤ t → HasDerivWithinAt M (maleField p (E t) (M t)) (Ici 0) t)
    (hF : ∀ t, 0 ≤ t →
      HasDerivWithinAt F (controlledFemaleField p (E t) (M t) (F t) (Ms t)) (Ici 0) t)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ E t ∧ 0 ≤ M t ∧ 0 ≤ F t)
    (hdE : ∀ t, 0 ≤ t → dE t ≤ p.βE * F t - (p.νE + p.δE) * E t)
    (happ : ∀ t, T ≤ t → apparentNumber p (M t) (Ms t) ≤ θ) : ConvergesExp E M F := by
  obtain ⟨j, k, lam, hj, hk, hlam, hcore⟩ := decay_core p hθ0 hθ1
  have hβ := p.βE_pos; have hd := p.δF_pos
  have hs : 0 < p.νE + p.δE := add_pos p.νE_pos p.δE_pos
  have hdec := hcore T E M F dE (fun τ => maleField p (E τ) (M τ))
    (fun τ => controlledFemaleField p (E τ) (M τ) (F τ) (Ms τ)) hT hE hM hF hnn
    (fun τ hτ => hdE τ (hT.trans hτ)) (fun τ hτ => le_of_eq rfl)
    (fun τ hτ => by
      have hE0 := (hnn τ (hT.trans hτ)).1
      have h1 := happ τ hτ
      unfold apparentNumber at h1
      have hcoef : 0 ≤ (p.νE + p.δE) * p.δF / p.βE * E τ := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 hcoef
      simp only [controlledFemaleField]
      rw [ννE_eq p]
      nlinarith)
  exact convergesExp_of_weighted hj hk hT
    (fun t ht => ⟨(hE t ht).continuousWithinAt, (hM t ht).continuousWithinAt,
      (hF t ht).continuousWithinAt⟩) hnn hlam hdec

/-- **A subcritical apparent reproduction number forces elimination.** Let `(E, M, F, Ms)` solve
the controlled system with release rate `u` in the nonnegative orthant. If `0 < θ < 1`,
`0 ≤ T` and `apparentNumber p (M t) (Ms t) ≤ θ` for every `t ≥ T`, then `(E, M, F)` converges
exponentially to the extinction state: `ConvergesExp E M F`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-B, Theorem 2 and Eq. (4). -/
theorem IsControlledSolution.convergesExp_of_apparentNumber_le {p : Params}
    {u E M F Ms : ℝ → ℝ} (h : IsControlledSolution p u E M F Ms) {θ T : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hT : 0 ≤ T) (happ : ∀ t, T ≤ t → apparentNumber p (M t) (Ms t) ≤ θ) :
    ConvergesExp E M F :=
  convergesExp_aux p hθ0 hθ1 hT (fun t ht => (h t ht).2.1) (fun t ht => (h t ht).2.2.1)
    (fun t ht => (h t ht).2.2.2.1)
    (fun t ht => ⟨(h t ht).2.2.2.2.2.1, (h t ht).2.2.2.2.2.2.1, (h t ht).2.2.2.2.2.2.2.1⟩)
    (fun t ht => aquaticField_le p (h t ht).2.2.2.2.2.1 (h t ht).2.2.2.2.2.2.2.1) happ

private theorem apparentNumber_le_of_mul_le (p : Params) {α' M Ms : ℝ}
    (hα' : (offspringNumber p - 1) / p.γ < α') (hM : 0 ≤ M) (hr : α' * M ≤ Ms) :
    apparentNumber p M Ms ≤ offspringNumber p / (1 + p.γ * α') := by
  have hγ := p.γ_pos
  have hN := offspringNumber_pos p
  have h1 : offspringNumber p - 1 < p.γ * α' := by
    rw [div_lt_iff₀ hγ] at hα'; linarith
  have hden : 0 < 1 + p.γ * α' := by linarith
  unfold apparentNumber matingFraction
  rcases hM.eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [zero_div, mul_zero]; positivity
  · have hD : 0 < M + p.γ * Ms := by nlinarith
    rw [mul_div_assoc', div_le_div_iff₀ hD hden]
    nlinarith [mul_le_mul_of_nonneg_left hr (mul_nonneg hN.le hγ.le)]

private theorem theta_bounds (p : Params) {α' : ℝ} (hα' : (offspringNumber p - 1) / p.γ < α') :
    0 < offspringNumber p / (1 + p.γ * α') ∧ offspringNumber p / (1 + p.γ * α') < 1 := by
  have hγ := p.γ_pos
  have hN := offspringNumber_pos p
  have h1 : offspringNumber p - 1 < p.γ * α' := by
    rw [div_lt_iff₀ hγ] at hα'; linarith
  have hden : 0 < 1 + p.γ * α' := by linarith
  exact ⟨div_pos hN hden, (div_lt_one hden).2 (by linarith)⟩

private theorem convergesExp_of_ratio (p : Params) {E M F Ms dE : ℝ → ℝ}
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (dE t) (Ici 0) t)
    (hM : ∀ t, 0 ≤ t → HasDerivWithinAt M (maleField p (E t) (M t)) (Ici 0) t)
    (hF : ∀ t, 0 ≤ t →
      HasDerivWithinAt F (controlledFemaleField p (E t) (M t) (F t) (Ms t)) (Ici 0) t)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ E t ∧ 0 ≤ M t ∧ 0 ≤ F t)
    (hdE : ∀ t, 0 ≤ t → dE t ≤ p.βE * F t - (p.νE + p.δE) * E t) {α' : ℝ}
    (hα' : (offspringNumber p - 1) / p.γ < α')
    (hr : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → α' * M t ≤ Ms t) : ConvergesExp E M F := by
  obtain ⟨T, hT, hr⟩ := hr
  obtain ⟨hθ0, hθ1⟩ := theta_bounds p hα'
  exact convergesExp_aux p hθ0 hθ1 hT hE hM hF hnn hdE fun t ht =>
    apparentNumber_le_of_mul_le p hα' (hnn t (hT.trans ht)).2.1 (hr t ht)

/-! ### State feedback -/

/-- **The state feedback eliminates the wild population.** Let `(E, M, F, Ms)` solve the
controlled system with release rate `u` in the nonnegative orthant. If
`(offspringNumber p - 1) / γ < α`, `0 < ω` and `feedbackBound p α ω (E t) (M t) (Ms t) ≤ u t`
for every `t ≥ 0`, that is `u ≥ α max(M', 0) + ω α M + (δs - ω) Ms`, then `(E, M, F)`
converges exponentially to the extinction state: `ConvergesExp E M F`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section IV, Theorem 3 and Eq. (12). -/
theorem IsControlledSolution.convergesExp_of_feedback {p : Params} {u E M F Ms : ℝ → ℝ}
    (h : IsControlledSolution p u E M F Ms) {α ω : ℝ}
    (hα : (offspringNumber p - 1) / p.γ < α) (hω : 0 < ω)
    (hu : ∀ t, 0 ≤ t → feedbackBound p α ω (E t) (M t) (Ms t) ≤ u t) :
    ConvergesExp E M F := by
  set α' := ((offspringNumber p - 1) / p.γ + α) / 2 with hα'_def
  have hα'1 : (offspringNumber p - 1) / p.γ < α' := by linarith
  have hα'2 : α' < α := by linarith
  refine convergesExp_of_ratio p (fun t ht => (h t ht).2.1) (fun t ht => (h t ht).2.2.1)
    (fun t ht => (h t ht).2.2.2.1)
    (fun t ht => ⟨(h t ht).2.2.2.2.2.1, (h t ht).2.2.2.2.2.2.1, (h t ht).2.2.2.2.2.2.2.1⟩)
    (fun t ht => aquaticField_le p (h t ht).2.2.2.2.2.1 (h t ht).2.2.2.2.2.2.2.1) hα'1 ?_
  by_cases hpos : 0 < α'
  · exact MathlibExt.Analysis.ODE.FeedbackRatioBound.exists_forall_mul_le_of_feedback
      (m' := fun t => maleField p (E t) (M t)) (s' := fun t => sterileField p (u t) (Ms t))
      (by linarith) hω hα'2 (fun t ht => (h t ht).2.2.1) (fun t ht => (h t ht).2.2.2.2.1)
      (h 0 le_rfl).2.2.2.2.2.2.2.2 (fun t ht => (h t ht).2.2.2.2.2.2.1) (fun t ht => by
        have := hu t ht
        simp only [feedbackBound] at this
        simp only [sterileField]
        linarith)
  · exact ⟨0, le_rfl, fun t ht => (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hpos)
      (h t ht).2.2.2.2.2.2.1).trans (h t ht).2.2.2.2.2.2.2.2⟩

/-- **Robustness of the state feedback.** Let `(E, M, F, Ms)` solve the controlled system with
release rate `u` in the nonnegative orthant. Let `0 < γL ≤ γ`, `offspringNumber p ≤ NU`,
`νL ≤ ν`, `νE ≤ νEU`, `δML ≤ δM` and `δs ≤ δsU`, let `(NU - 1) / γL < α`, `0 < ω`,
`δML ≤ ω` and `δsU ≤ ω`, and let `E t ≤ EU t`, `M t ≤ MU t` and `MsL t ≤ Ms t` for every
`t ≥ 0`. If for every `t ≥ 0` the release rate `u t` is at least the maximum of
`α (1 - νL) νEU EU t + α (ω - δML) MU t + (δsU - ω) MsL t`, of
`ω α MU t + (δsU - ω) MsL t` and of `0`, then `(E, M, F)` converges exponentially to the
extinction state: `ConvergesExp E M F`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section V-A, Theorem 4. -/
theorem IsControlledSolution.convergesExp_of_robustFeedback {p : Params}
    {u E M F Ms EU MU MsL : ℝ → ℝ} (h : IsControlledSolution p u E M F Ms)
    {α ω γL NU νL νEU δML δsU : ℝ} (hγL : 0 < γL) (hγ : γL ≤ p.γ)
    (hNU : offspringNumber p ≤ NU) (hν : νL ≤ p.ν) (hνE : p.νE ≤ νEU) (hδM : δML ≤ p.δM)
    (hδs : p.δs ≤ δsU) (hα : (NU - 1) / γL < α) (hω : 0 < ω) (hωM : δML ≤ ω)
    (hωs : δsU ≤ ω) (hEU : ∀ t, 0 ≤ t → E t ≤ EU t) (hMU : ∀ t, 0 ≤ t → M t ≤ MU t)
    (hMsL : ∀ t, 0 ≤ t → MsL t ≤ Ms t)
    (hu : ∀ t, 0 ≤ t →
      max (α * (1 - νL) * νEU * EU t + α * (ω - δML) * MU t + (δsU - ω) * MsL t)
        (max (ω * α * MU t + (δsU - ω) * MsL t) 0) ≤ u t) :
    ConvergesExp E M F := by
  rcases lt_or_ge (offspringNumber p) 1 with hN1 | hN1
  · refine h.convergesExp_of_apparentNumber_le (offspringNumber_pos p) hN1 le_rfl
      fun t ht => ?_
    obtain ⟨-, -, -, -, -, -, hM0, -, hMs0⟩ := h t ht
    have hγ0 := p.γ_pos
    unfold apparentNumber matingFraction
    have hfr : M t / (M t + p.γ * Ms t) ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith) (by positivity)
    have hN0 := offspringNumber_pos p
    nlinarith
  · have h0 : (offspringNumber p - 1) / p.γ ≤ (NU - 1) / γL :=
      (div_le_div_of_nonneg_left (by linarith) hγL hγ).trans
        (div_le_div_of_nonneg_right (by linarith) hγL.le)
    have hαpos : 0 < α := lt_of_le_of_lt (div_nonneg (by linarith) hγL.le) hα
    refine h.convergesExp_of_feedback (lt_of_le_of_lt h0 hα) hω fun t ht => ?_
    obtain ⟨-, -, -, -, -, hE0, hM0, -, hMs0⟩ := h t ht
    refine le_trans ?_ (hu t ht)
    have hν1 : 1 - p.ν ≤ 1 - νL := by linarith
    have hνL : 0 ≤ 1 - νL := by linarith [p.ν_lt_one]
    have i1 : (1 - p.ν) * p.νE * E t ≤ (1 - νL) * νEU * EU t :=
      mul_le_mul (mul_le_mul hν1 hνE p.νE_pos.le hνL) (hEU t ht) hE0
        (mul_nonneg hνL (p.νE_pos.le.trans hνE))
    have i2 : (ω - p.δM) * M t ≤ (ω - δML) * MU t :=
      calc (ω - p.δM) * M t ≤ (ω - δML) * M t := mul_le_mul_of_nonneg_right (by linarith) hM0
        _ ≤ (ω - δML) * MU t := mul_le_mul_of_nonneg_left (hMU t ht) (by linarith)
    have i3 : (p.δs - ω) * Ms t ≤ (δsU - ω) * MsL t :=
      calc (p.δs - ω) * Ms t ≤ (δsU - ω) * Ms t := mul_le_mul_of_nonneg_right (by linarith) hMs0
        _ ≤ (δsU - ω) * MsL t := mul_le_mul_of_nonpos_left (hMsL t ht) (by linarith)
    have i4 := mul_le_mul_of_nonneg_left (hMU t ht) (mul_nonneg hω.le hαpos.le)
    unfold feedbackBound maleField
    rcases le_total 0 ((1 - p.ν) * p.νE * E t - p.δM * M t) with hm | hm
    · rw [max_eq_left hm]
      refine le_trans ?_ (le_max_left _ _)
      nlinarith [mul_le_mul_of_nonneg_left i1 hαpos.le, mul_le_mul_of_nonneg_left i2 hαpos.le]
    · rw [max_eq_right hm]
      refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      nlinarith

/-! ### Output feedback through an interval observer -/

/-- **Output feedback through an interval observer.** Let `(E, M, F, Ms)` solve the clamped
system (16a) with release rate `u` in the nonnegative orthant, and let `(EU, MU, FU, MsL)` be a
trajectory of the interval observer (16b) with gain `ωM`, driven by the measured total male
count `M t + Ms t`. Let `(offspringNumber p - 1) / γ < α` and `0 < ω`, and suppose that for
every `t ≥ 0` the release rate satisfies
`u t ≥ α max(MU'(t), 0) + ω α MU t + (δs - ω) MsL t`, where
`MU'(t) = observerMaleField p ωM (M t + Ms t) (EU t) (MU t) (MsL t)`. If `M t ≤ MU t` and
`MsL t ≤ Ms t` for every `t ≥ 0` and `0 ≤ MsL 0`, then `(E, M, F)` converges exponentially to
the extinction state: `ConvergesExp E M F`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section VI-B, Theorem 6 and Eqs. (16)–(18). -/
theorem IsClampedSolution.convergesExp_of_observerFeedback {p : Params}
    {u E M F Ms EU MU FU MsL : ℝ → ℝ} {ωM α ω : ℝ} (h : IsClampedSolution p u E M F Ms)
    (hobs : IsObserver p ωM u (fun t => M t + Ms t) EU MU FU MsL)
    (hα : (offspringNumber p - 1) / p.γ < α) (hω : 0 < ω)
    (hu : ∀ t, 0 ≤ t →
      α * max (observerMaleField p ωM (M t + Ms t) (EU t) (MU t) (MsL t)) 0 +
        ω * α * MU t + (p.δs - ω) * MsL t ≤ u t)
    (horder : ∀ t, 0 ≤ t → M t ≤ MU t ∧ MsL t ≤ Ms t) (hMsL0 : 0 ≤ MsL 0) :
    ConvergesExp E M F := by
  set α' := ((offspringNumber p - 1) / p.γ + α) / 2 with hα'_def
  have hα'1 : (offspringNumber p - 1) / p.γ < α' := by linarith
  have hα'2 : α' < α := by linarith
  refine convergesExp_of_ratio p (fun t ht => (h t ht).2.1) (fun t ht => (h t ht).2.2.1)
    (fun t ht => (h t ht).2.2.2.1)
    (fun t ht => ⟨(h t ht).2.2.2.2.2.1, (h t ht).2.2.2.2.2.2.1, (h t ht).2.2.2.2.2.2.2.1⟩)
    (fun t ht => clampedAquaticField_le p (h t ht).2.2.2.2.2.1 (h t ht).2.2.2.2.2.2.2.1) hα'1 ?_
  by_cases hpos : 0 < α'
  · obtain ⟨T, hT, hr⟩ :=
      MathlibExt.Analysis.ODE.FeedbackRatioBound.exists_forall_mul_le_of_feedback
        (m' := fun t => observerMaleField p ωM (M t + Ms t) (EU t) (MU t) (MsL t))
        (s' := fun t => sterileField p (u t) (MsL t)) (by linarith) hω hα'2
        (fun t ht => (hobs t ht).2.1) (fun t ht => (hobs t ht).2.2.2) hMsL0
        (fun t ht => (h t ht).2.2.2.2.2.2.1.trans (horder t ht).1) (fun t ht => by
          have := hu t ht
          simp only [sterileField]
          linarith)
    refine ⟨T, hT, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := hT.trans ht
    calc α' * M t ≤ α' * MU t := mul_le_mul_of_nonneg_left (horder t ht0).1 hpos.le
      _ ≤ MsL t := hr t ht
      _ ≤ Ms t := (horder t ht0).2
  · exact ⟨0, le_rfl, fun t ht => (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hpos)
      (h t ht).2.2.2.2.2.2.1).trans (h t ht).2.2.2.2.2.2.2.2⟩

end Domains.Biology.Epidemiology.SterileInsectRelease
