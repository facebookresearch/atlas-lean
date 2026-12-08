/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration of tumour malignancy under phenotype-structured immune pressure

Kaid, Pouchol and Clairambault model tumour cells `n(t, x)` with a malignancy trait
`x ∈ [0, 1]`, effector lymphocytes `ℓ(t, y)` and naive or inactive lymphocytes `p(t, y)` with an
aggressiveness trait `y ∈ [0, 1]`. Without treatment (or with a constant checkpoint-inhibitor
dose absorbed into `ν`) the system is

* `∂ₜn(t, x) = [r(x) - d(x) ρ(t) - μ(x) φ(t, x)] n(t, x)`,
* `∂ₜℓ(t, y) = p(t, y) - (ν(y) ρ(t) + k₁) ℓ(t, y)`,
* `∂ₜp(t, y) = χ(t, y) p(t, y) - k₂ p(t, y)²`,

with tumour mass `ρ(t) = ∫₀¹ n(t, x) dx`, immune pressure `φ(t, x) = ∫₀¹ Ψ(x, y) ℓ(t, y) dy`
and stimulation `χ(t, y) = ∫₀¹ ω(x, y) n(t, x) dx`. The innate (non-adaptive) response is the
case `Ψ(x, y) = ψ(y)`, where the pressure `φ(t) = ∫₀¹ ψ(y) ℓ(t, y) dy` does not depend on `x`.

## Conventions

* The model functions `r, d, μ, ν` are continuous and positive on `[0, 1]`, the kernels `Ψ, ω`
  are continuous and positive on `[0, 1]²`, and `k₁, k₂ > 0` (`Hypotheses`).
* A solution is classical: `n, ℓ, p` are jointly continuous on `[0, ∞) × [0, 1]` and solve the
  equations pointwise in the trait for `t > 0` (`IsSolution`). The initial data satisfy
  `n(0, ·) > 0`, `ℓ(0, ·) ≥ 0` and `p(0, ·) > 0` on `[0, 1]`.
* Weak convergence of `n(t, ·)` to a finite measure `n^∞` carried by `[0, 1]` means convergence
  of `∫₀¹ g(x) n(t, x) dx` to `∫ g dn^∞` for every continuous `g` (`TendstoWeakly`); this is
  convergence in the space of measures on `[0, 1]`, since every continuous function on `[0, 1]`
  extends continuously to `ℝ`.
* The a priori bounds are `ρ⋆ = max (r / d)` (`carryingCapacity`),
  `ℓ̄(y) = ω^M(y) ρ⋆ / (k₁ k₂)` with `ω^M(y) = max_x ω(x, y)` (`effectorBound`) and
  `φ̄ = ∫₀¹ ψ ℓ̄` (`pressureBound`).

## Main results

* `tendsto_lymphocytes`: if `n(t, ·)` converges weakly to `n^∞`, then for every `y ∈ [0, 1]`,
  `p(t, y) → p^∞(y) = (1/k₂) ∫ ω(x, y) dn^∞(x)` and `ℓ(t, y) → p^∞(y) / (ν(y) ρ^∞ + k₁)`, where
  `ρ^∞ = n^∞([0, 1])`.
* `innate_concentration`: in the innate case, under the unique-maximizer assumption on the
  fitness `x ↦ r(x) - d(x) ρ - μ(x) φ` for `0 < ρ ≤ ρ⋆`, `0 < φ ≤ φ̄`, the weak limit is
  `n^∞ = ρ^∞ δ_{x^∞}` with `ρ^∞ > 0`, where `x^∞` is the unique fittest trait at
  `(ρ^∞, φ^∞)`, the pressure converges to `φ^∞`, and `(ρ^∞, φ^∞)` solves
  `ρ = max_x (r(x) - μ(x) φ) / d(x)`,
  `φ = (ρ / k₂) ∫₀¹ ψ(y) ω(x^∞, y) / (ν(y) ρ + k₁) dy`; moreover
  `ρ^∞ ≥ min_x (r(x) - μ(x) φ̄) / d(x)`.
* `adaptive_concentration`: for a general kernel `Ψ`, under the unique-maximizer assumption on
  `x ↦ r(x) - d(x) ρ - μ(x) ∫₀¹ Ψ(x, y) ℓ(y) dy` for `0 < ρ ≤ ρ⋆` and continuous
  `0 ≤ ℓ ≤ ℓ̄`, the weak limit is `ρ^∞ δ_{x^∞}` with `ρ^∞ > 0`, and `(ρ^∞, ℓ^∞)` solves
  `ρ = max_x (r(x) - μ(x) ∫₀¹ Ψ(x, y) ℓ(y) dy) / d(x)`,
  `ℓ(y) = (ρ / k₂) ω(x^∞, y) / (ν(y) ρ + k₁)` with `ℓ^∞` continuous on `[0, 1]`.

## References

* Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
  tumour-immune response*, arXiv:2301.05473v3 (2023), Section 3.4, system (3.6); Section 4.1,
  system (4.8), assumptions (4.9)–(4.10), a priori bounds of Section 4.1.2 with (4.11)–(4.12),
  Lemma 1 with (4.13), assumption (4.15), Remark 4.1, Theorem 4.1 with (4.16), Remark 4.2; and
  Section 4.1.4, assumption (4.18) and Theorem 4.2.
  https://doi.org/10.48550/arXiv.2301.05473
-/

@[expose] public section

open MeasureTheory Filter Set Topology Real

namespace Domains.Biology.CancerGenomics.PhenotypeStructuredTumourImmune

/-- **Phenotype-structured tumour–immune model.** The coefficients of the system: proliferation
`r(x)`, competition `d(x)`, susceptibility to immune killing `μ(x)`, pressure kernel `Ψ(x, y)`,
immunoediting rate `ν(y)`, stimulation kernel `ω(x, y)`, effector decay rate `k₁` and naive
self-limitation rate `k₂`. The innate response is the case `Ψ(x, y) = ψ(y)`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Sections 3.3–3.4 and 4.1. -/
structure Model where
  /-- The proliferation rate `r(x)`. -/
  r : ℝ → ℝ
  /-- The competition rate `d(x)`. -/
  d : ℝ → ℝ
  /-- The susceptibility `μ(x)` to immune killing. -/
  μ : ℝ → ℝ
  /-- The pressure kernel `Ψ(x, y)`. -/
  Ψ : ℝ → ℝ → ℝ
  /-- The immunoediting rate `ν(y)`. -/
  ν : ℝ → ℝ
  /-- The stimulation kernel `ω(x, y)`. -/
  ω : ℝ → ℝ → ℝ
  /-- The effector decay rate `k₁`. -/
  k₁ : ℝ
  /-- The naive self-limitation rate `k₂`. -/
  k₂ : ℝ

/-- **Standing hypotheses on the model.** `r, d, μ, ν` are continuous and positive on `[0, 1]`,
`Ψ` and `ω` are continuous and positive on `[0, 1]²`, and `k₁, k₂ > 0`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1, assumption (4.10). -/
structure Model.Hypotheses (M : Model) : Prop where
  continuousOn_r : ContinuousOn M.r (Icc 0 1)
  continuousOn_d : ContinuousOn M.d (Icc 0 1)
  continuousOn_μ : ContinuousOn M.μ (Icc 0 1)
  continuousOn_ν : ContinuousOn M.ν (Icc 0 1)
  continuousOn_Ψ : ContinuousOn (Function.uncurry M.Ψ) (Icc 0 1 ×ˢ Icc 0 1)
  continuousOn_ω : ContinuousOn (Function.uncurry M.ω) (Icc 0 1 ×ˢ Icc 0 1)
  r_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < M.r x
  d_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < M.d x
  μ_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < M.μ x
  ν_pos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < M.ν y
  Ψ_pos : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 0 < M.Ψ x y
  ω_pos : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 0 < M.ω x y
  k₁_pos : 0 < M.k₁
  k₂_pos : 0 < M.k₂

/-- **Tumour mass.** `ρ = ∫₀¹ u(x) dx` for a trait profile `u`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 3.4. -/
noncomputable def mass (u : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, u x

/-- **Immune pressure.** `φ(x) = ∫₀¹ Ψ(x, y) ℓ(y) dy` for an effector profile `ℓ`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 3.3, (3.2)–(3.3). -/
noncomputable def pressure (M : Model) (ℓ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, M.Ψ x y * ℓ y

/-- **Stimulation of naive lymphocytes.** `χ(y) = ∫₀¹ ω(x, y) n(x) dx` for a tumour profile `n`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 3.3, (3.5). -/
noncomputable def stimulation (M : Model) (n : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, M.ω x y * n x

/-- **Classical solution of the untreated system.** `n, ℓ, p` are jointly continuous on
`[0, ∞) × [0, 1]` and, for every `t > 0` and trait in `[0, 1]`,
`∂ₜn = (r - d ρ(t) - μ φ(t, ·)) n`, `∂ₜℓ = p - (ν ρ(t) + k₁) ℓ` and `∂ₜp = χ(t, ·) p - k₂ p²`,
with `ρ(t) = mass (n t)`, `φ(t, ·) = pressure M (ℓ t)` and `χ(t, ·) = stimulation M (n t)`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1, system (4.8). -/
structure IsSolution (M : Model) (n ℓ p : ℝ → ℝ → ℝ) : Prop where
  continuousOn_n : ContinuousOn (Function.uncurry n) (Ici 0 ×ˢ Icc 0 1)
  continuousOn_ℓ : ContinuousOn (Function.uncurry ℓ) (Ici 0 ×ˢ Icc 0 1)
  continuousOn_p : ContinuousOn (Function.uncurry p) (Ici 0 ×ˢ Icc 0 1)
  hasDerivAt_n : ∀ t, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => n s x)
    ((M.r x - M.d x * mass (n t) - M.μ x * pressure M (ℓ t) x) * n t x) t
  hasDerivAt_ℓ : ∀ t, 0 < t → ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => ℓ s y)
    (p t y - (M.ν y * mass (n t) + M.k₁) * ℓ t y) t
  hasDerivAt_p : ∀ t, 0 < t → ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => p s y)
    (stimulation M (n t) y * p t y - M.k₂ * p t y ^ 2) t

/-- **Weak convergence of tumour densities.** `nInf` is a finite measure with
`nInf ([0, 1]ᶜ) = 0`, and `∫₀¹ g(x) n(t, x) dx → ∫ g dnInf` as `t → ∞` for every continuous
`g : ℝ → ℝ`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.3, Lemma 1. -/
structure TendstoWeakly (n : ℝ → ℝ → ℝ) (nInf : Measure ℝ) : Prop where
  isFiniteMeasure : IsFiniteMeasure nInf
  measure_compl : nInf (Icc 0 1)ᶜ = 0
  tendsto : ∀ g : ℝ → ℝ, Continuous g →
    Tendsto (fun t => ∫ x in (0 : ℝ)..1, g x * n t x) atTop (𝓝 (∫ x, g x ∂nInf))

/-- **Limit tumour mass.** `ρ^∞ = nInf(ℝ)`, as a real number.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.3, Lemma 1. -/
noncomputable def limitMass (nInf : Measure ℝ) : ℝ := nInf.real univ

/-- **Limit naive density.** `p^∞(y) = (1/k₂) ∫ ω(x, y) dnInf(x)`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.3, Lemma 1, (4.13). -/
noncomputable def naiveLimit (M : Model) (nInf : Measure ℝ) (y : ℝ) : ℝ :=
  (∫ x, M.ω x y ∂nInf) / M.k₂

/-- **Limit effector density.** `ℓ^∞(y) = p^∞(y) / (ν(y) ρ^∞ + k₁)`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.3, Lemma 1, (4.13). -/
noncomputable def effectorLimit (M : Model) (nInf : Measure ℝ) (y : ℝ) : ℝ :=
  naiveLimit M nInf y / (M.ν y * limitMass nInf + M.k₁)

/-- **Tumour carrying capacity.** `ρ⋆ = sSup {r(x) / d(x) | x ∈ [0, 1]}`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.1 and Section 4.1.2. -/
noncomputable def carryingCapacity (M : Model) : ℝ := sSup ((fun x => M.r x / M.d x) '' Icc 0 1)

/-- **Maximal stimulation.** `ω^M(y) = sSup {ω(x, y) | x ∈ [0, 1]}`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.2. -/
noncomputable def stimulationMax (M : Model) (y : ℝ) : ℝ := sSup ((fun x => M.ω x y) '' Icc 0 1)

/-- **Effector bound.** `ℓ̄(y) = ω^M(y) ρ⋆ / (k₁ k₂)`, that is `p̄(y) / k₁` with
`p̄(y) = ω^M(y) ρ⋆ / k₂`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.2, (4.11). -/
noncomputable def effectorBound (M : Model) (y : ℝ) : ℝ :=
  stimulationMax M y * carryingCapacity M / (M.k₁ * M.k₂)

/-- **Pressure bound.** `φ̄ = ∫₀¹ ψ(y) ℓ̄(y) dy` for an innate weight `ψ`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.2. -/
noncomputable def pressureBound (M : Model) (ψ : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ψ y * effectorBound M y

/-- **Fitness.** `r(x) - d(x) ρ - μ(x) φ` at tumour mass `ρ` and pressure `φ`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.3, (4.15). -/
noncomputable def fitness (M : Model) (ρ φ x : ℝ) : ℝ := M.r x - M.d x * ρ - M.μ x * φ

/-- **Strict maximizer on the unit interval.** `x₀ ∈ [0, 1]` and `f x < f x₀` for every other
`x ∈ [0, 1]`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.3, (4.15). -/
def IsStrictArgmax (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  x₀ ∈ Icc (0 : ℝ) 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, x ≠ x₀ → f x < f x₀

/-- **Unique fittest trait, innate case.** For all `0 < ρ ≤ ρ⋆` and `0 < φ ≤ φ̄`, the fitness
`x ↦ r(x) - d(x) ρ - μ(x) φ` has a strict maximizer on `[0, 1]`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.3, (4.15). -/
def HasUniqueFittestTrait (M : Model) (ψ : ℝ → ℝ) : Prop :=
  ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ carryingCapacity M → 0 < φ → φ ≤ pressureBound M ψ →
    ∃ x₀, IsStrictArgmax (fitness M ρ φ) x₀

/-- **Unique fittest trait, adaptive case.** For all `0 < ρ ≤ ρ⋆` and every `ℓ` continuous on
`[0, 1]` with `0 ≤ ℓ ≤ ℓ̄` there, `x ↦ r(x) - d(x) ρ - μ(x) ∫₀¹ Ψ(x, y) ℓ(y) dy` has a strict
maximizer on `[0, 1]`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.4, (4.18). -/
def HasUniqueFittestTraitAdaptive (M : Model) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ carryingCapacity M → ∀ ℓ : ℝ → ℝ, ContinuousOn ℓ (Icc 0 1) →
    (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ y ∧ ℓ y ≤ effectorBound M y) →
    ∃ x₀, IsStrictArgmax (fun x => fitness M ρ (pressure M ℓ x) x) x₀

/-! ### Scalar comparison -/

private lemma sub_le_of_deriv_le {z z' : ℝ → ℝ} {T a b : ℝ} (hb : b ≠ 0)
    (hz : ∀ t, T ≤ t → HasDerivAt z (z' t) t) (hle : ∀ t, T < t → z' t ≤ a - b * z t)
    {t : ℝ} (ht : T ≤ t) : z t - a / b ≤ (z T - a / b) * exp (-b * (t - T)) := by
  have hderiv : ∀ s, T ≤ s → HasDerivAt (fun s => (z s - a / b) * exp (b * s))
      (z' s * exp (b * s) + (z s - a / b) * (exp (b * s) * b)) s := by
    intro s hs
    have h2 : HasDerivAt (fun s => exp (b * s)) (exp (b * s) * b) s := by
      simpa using ((hasDerivAt_id' s).const_mul b).exp
    exact ((hz s hs).sub_const (a / b)).mul h2
  have hanti : AntitoneOn (fun s => (z s - a / b) * exp (b * s)) (Ici T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (f' := fun s => z' s * exp (b * s) + (z s - a / b) * (exp (b * s) * b))
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt) (fun s hs => ?_)
      (fun s hs => ?_)
    · rw [interior_Ici] at hs
      exact (hderiv s (le_of_lt hs)).hasDerivWithinAt
    · rw [interior_Ici] at hs
      have h1 := hle s hs
      have hab : a / b * b = a := div_mul_cancel₀ a hb
      have h3 : z' s * exp (b * s) + (z s - a / b) * (exp (b * s) * b)
          = exp (b * s) * (z' s - (a - b * z s)) := by
        linear_combination (-exp (b * s)) * hab
      rw [h3]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
  have key := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hE : exp (-b * (t - T)) = exp (b * T) / exp (b * t) := by
    rw [← exp_sub]; congr 1; ring
  rw [hE, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]
  exact key

private lemma le_sub_of_le_deriv {z z' : ℝ → ℝ} {T a b : ℝ} (hb : b ≠ 0)
    (hz : ∀ t, T ≤ t → HasDerivAt z (z' t) t) (hle : ∀ t, T < t → a - b * z t ≤ z' t)
    {t : ℝ} (ht : T ≤ t) : (z T - a / b) * exp (-b * (t - T)) ≤ z t - a / b := by
  have h : -z t - -a / b ≤ (-z T - -a / b) * exp (-b * (t - T)) :=
    sub_le_of_deriv_le (z := fun s => -z s) (z' := fun s => -z' s) (a := -a) hb
      (fun s hs => (hz s hs).neg) (fun s hs => by linarith [hle s hs]) ht
  have e : (-z T - -a / b) * exp (-b * (t - T)) = -((z T - a / b) * exp (-b * (t - T))) := by
    ring
  linarith [neg_div b a]

private lemma growth_lower {z z' : ℝ → ℝ} {T c : ℝ} (hc : c ≠ 0)
    (hz : ∀ t, T ≤ t → HasDerivAt z (z' t) t) (hle : ∀ t, T < t → c * z t ≤ z' t)
    {t : ℝ} (ht : T ≤ t) : z T * exp (c * (t - T)) ≤ z t := by
  have h := le_sub_of_le_deriv (a := 0) (b := -c) (neg_ne_zero.2 hc) hz
    (fun s hs => by have := hle s hs; linarith) ht
  simpa using h

private lemma growth_upper {z z' : ℝ → ℝ} {T c : ℝ} (hc : c ≠ 0)
    (hz : ∀ t, T ≤ t → HasDerivAt z (z' t) t) (hle : ∀ t, T < t → z' t ≤ c * z t)
    {t : ℝ} (ht : T ≤ t) : z t ≤ z T * exp (c * (t - T)) := by
  have h := sub_le_of_deriv_le (a := 0) (b := -c) (neg_ne_zero.2 hc) hz
    (fun s hs => by have := hle s hs; linarith) ht
  simpa using h

private lemma exp_neg_mul_sub_le_one {b T t : ℝ} (hb : 0 ≤ b) (ht : T ≤ t) :
    exp (-b * (t - T)) ≤ 1 :=
  exp_le_one_iff.2 (by nlinarith)

private lemma tendsto_mul_exp_neg {b : ℝ} (hb : 0 < b) (T C : ℝ) :
    Tendsto (fun t => C * exp (-b * (t - T))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => t - T) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-T) tendsto_id).congr fun t => by
      simp [sub_eq_add_neg]
  have h1 : Tendsto (fun t : ℝ => -b * (t - T)) atTop atBot :=
    h0.const_mul_atTop_of_neg (by linarith)
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C

private lemma eventually_lt_of_deriv_le {z z' : ℝ → ℝ} {T a b u : ℝ} (hb : 0 < b)
    (hu : a / b < u) (hz : ∀ t, T ≤ t → HasDerivAt z (z' t) t)
    (hle : ∀ t, T < t → z' t ≤ a - b * z t) : ∀ᶠ t in atTop, z t < u := by
  filter_upwards [eventually_ge_atTop T,
    (tendsto_mul_exp_neg hb T (z T - a / b)).eventually (gt_mem_nhds (sub_pos.2 hu))]
    with t ht h2
  have := sub_le_of_deriv_le hb.ne' hz hle ht
  linarith

private lemma eventually_gt_of_le_deriv {z z' : ℝ → ℝ} {T a b u : ℝ} (hb : 0 < b)
    (hu : u < a / b) (hz : ∀ t, T ≤ t → HasDerivAt z (z' t) t)
    (hle : ∀ t, T < t → a - b * z t ≤ z' t) : ∀ᶠ t in atTop, u < z t := by
  filter_upwards [eventually_ge_atTop T,
    (tendsto_mul_exp_neg hb T (z T - a / b)).eventually (lt_mem_nhds (sub_neg.2 hu))]
    with t ht h2
  have := le_sub_of_le_deriv hb.ne' hz hle ht
  linarith

private lemma le_max_of_sub_le {x x₀ c e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (h : x - c ≤ (x₀ - c) * e) : x ≤ max x₀ c := by
  rcases le_total x₀ c with h1 | h1
  · have : (x₀ - c) * e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) he0
    exact le_max_of_le_right (by linarith)
  · have : (x₀ - c) * e ≤ x₀ - c := by nlinarith
    exact le_max_of_le_left (by linarith)

private lemma min_le_of_le_sub {x x₀ c e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (h : (x₀ - c) * e ≤ x - c) : min x₀ c ≤ x := by
  rcases le_total x₀ c with h1 | h1
  · have : x₀ - c ≤ (x₀ - c) * e := by nlinarith
    exact min_le_of_left_le (by linarith)
  · have : 0 ≤ (x₀ - c) * e := mul_nonneg (by linarith) he0
    exact min_le_of_right_le (by linarith)

/-- Convergence for a nonnegative solution of `z' = A - B z` with `A → Ā`, `B → B̄ > 0`. -/
private lemma tendsto_of_affine {z A B : ℝ → ℝ} {T Abar Bbar : ℝ} (hB : 0 < Bbar)
    (hz : ∀ t, T ≤ t → HasDerivAt z (A t - B t * z t) t) (hz0 : ∀ t, T ≤ t → 0 ≤ z t)
    (hA : Tendsto A atTop (𝓝 Abar)) (hBt : Tendsto B atTop (𝓝 Bbar)) :
    Tendsto z atTop (𝓝 (Abar / Bbar)) := by
  set L := Abar / Bbar with hL
  have hAL : Abar = L * Bbar := by rw [hL]; field_simp
  have hε : ∀ δ > 0, ∃ ε > 0, ε ≤ Bbar / 2 ∧ ε * (1 + |L|) ≤ δ * Bbar / 4 := by
    intro δ hδ
    have h1 : 0 < 1 + |L| := by positivity
    refine ⟨min (Bbar / 2) (δ * Bbar / (4 * (1 + |L|))), by positivity, min_le_left _ _, ?_⟩
    calc min (Bbar / 2) (δ * Bbar / (4 * (1 + |L|))) * (1 + |L|)
        ≤ δ * Bbar / (4 * (1 + |L|)) * (1 + |L|) := by gcongr; exact min_le_right _ _
      _ = δ * Bbar / 4 := by field_simp
  have hev : ∀ ε > 0, ∃ T₁, T ≤ T₁ ∧ ∀ t, T₁ ≤ t → |A t - Abar| ≤ ε ∧ |B t - Bbar| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hA.eventually (Metric.closedBall_mem_nhds Abar hε)).and
      (hBt.eventually (Metric.closedBall_mem_nhds Bbar hε)))
    refine ⟨max N T, le_max_right _ _, fun t ht => ?_⟩
    have := hN t (le_trans (le_max_left _ _) ht)
    simpa [Metric.mem_closedBall, Real.dist_eq] using this
  rw [tendsto_order]
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨ε, hε0, hε1, hε2⟩ := hε (L - u) (by linarith)
    obtain ⟨T₁, hT₁, hT⟩ := hev ε hε0
    refine eventually_gt_of_le_deriv (a := Abar - ε) (b := Bbar + ε) (T := T₁) (by linarith) ?_
      (fun t ht => hz t (hT₁.trans ht)) (fun t ht => ?_)
    · rw [lt_div_iff₀ (by linarith)]
      have h1 := mul_le_mul_of_nonneg_left (le_abs_self L) hε0.le
      have h2 := mul_pos (sub_pos.2 hu) hB
      have h3 := mul_pos (sub_pos.2 hu) hε0
      nlinarith
    · have h := hT t ht.le
      have hzt := hz0 t (hT₁.trans ht.le)
      have hA1 := (abs_le.1 h.1).1
      have hB2 := (abs_le.1 h.2).2
      nlinarith [mul_nonneg (show 0 ≤ Bbar + ε - B t by linarith) hzt]
  · obtain ⟨ε, hε0, hε1, hε2⟩ := hε (u - L) (by linarith)
    obtain ⟨T₁, hT₁, hT⟩ := hev ε hε0
    refine eventually_lt_of_deriv_le (a := Abar + ε) (b := Bbar - ε) (T := T₁) (by linarith) ?_
      (fun t ht => hz t (hT₁.trans ht)) (fun t ht => ?_)
    · rw [div_lt_iff₀ (by linarith)]
      have h1 := mul_le_mul_of_nonneg_left (le_abs_self L) hε0.le
      have h2 := mul_pos (sub_pos.2 hu) hB
      have h3 := mul_le_mul_of_nonneg_left hε1 (sub_pos.2 hu).le
      nlinarith
    · have h := hT t ht.le
      have hzt := hz0 t (hT₁.trans ht.le)
      have hA2 := (abs_le.1 h.1).2
      have hB1 := (abs_le.1 h.2).1
      nlinarith [mul_nonneg (show 0 ≤ B t - (Bbar - ε) by linarith) hzt]

/-- A solution of `z' ≥ c z` with `c` continuous is at least `z(0) exp (∫₀ᵗ c)`. -/
private lemma mul_exp_le {z z' c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0))
    (hzc : ContinuousOn z (Ici 0)) (hz : ∀ t, 0 < t → HasDerivAt z (z' t) t)
    (hle : ∀ t, 0 < t → c t * z t ≤ z' t) {t : ℝ} (ht : 0 ≤ t) :
    z 0 * exp (∫ s in (0 : ℝ)..t, c s) ≤ z t := by
  set E : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, c u with hEdef
  have hE : ∀ s, 0 < s → HasDerivAt E (c s) s := fun s hs =>
    intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable (hc.mono fun u hu => by
        rw [uIcc_of_le hs.le] at hu; exact hu.1))
      ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs)
      (hc.continuousAt (Ici_mem_nhds hs))
  have hEc : ContinuousOn E (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t) (μ := volume)
      (f := c) (by rw [uIcc_of_le ht]; exact (hc.mono Icc_subset_Ici_self).integrableOn_Icc)
    rwa [uIcc_of_le ht] at this
  have hmono : MonotoneOn (fun s => z s * exp (-E s)) (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (f' := fun s => z' s * exp (-E s) + z s * (exp (-E s) * -c s))
      ((hzc.mono Icc_subset_Ici_self).mul (hEc.neg.rexp)) (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      exact ((hz s hs.1).mul (hE s hs.1).neg.exp).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have h1 := hle s hs.1
      have h2 : z' s * exp (-E s) + z s * (exp (-E s) * -c s)
          = exp (-E s) * (z' s - c s * z s) := by ring
      rw [h2]
      exact mul_nonneg (exp_pos _).le (by linarith)
  have key := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [hEdef, intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at key
  calc z 0 * exp (∫ s in (0 : ℝ)..t, c s)
      ≤ z t * exp (-∫ s in (0 : ℝ)..t, c s) * exp (∫ s in (0 : ℝ)..t, c s) := by gcongr
    _ = z t := by rw [mul_assoc, ← exp_add]; simp

/-! ### Continuity helpers -/

/-- Projection of `ℝ` onto `[0, 1]`. -/
private noncomputable def clamp (x : ℝ) : ℝ := max 0 (min x 1)

private lemma clamp_mem (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma clamp_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp x = x := by
  simp [clamp, min_eq_left hx.2, max_eq_right hx.1]

private lemma continuous_clamp : Continuous clamp := by
  unfold clamp; fun_prop

private lemma intervalIntegrable_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])

private lemma continuousOn_integral_of_prod {G : ℝ → ℝ → ℝ} {S : Set ℝ} {c : ℝ → ℝ}
    (hc : Continuous c) (hcS : ∀ t, c t ∈ S) (hcid : ∀ t ∈ S, c t = t)
    (hG : ContinuousOn (Function.uncurry G) (S ×ˢ Icc 0 1)) :
    ContinuousOn (fun t => ∫ y in (0 : ℝ)..1, G t y) S := by
  have hH : Continuous (Function.uncurry fun t y => G (c t) (clamp y)) :=
    hG.comp_continuous (f := fun q : ℝ × ℝ => (c q.1, clamp q.2))
      ((hc.comp continuous_fst).prodMk (continuous_clamp.comp continuous_snd))
      (fun q => ⟨hcS q.1, clamp_mem q.2⟩)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH 0
    1).continuousOn.congr fun t ht => intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le zero_le_one] at hy
  simp only [hcid t ht, clamp_eq hy]

private lemma continuousOn_slice {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 1)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (u t) (Icc 0 1) :=
  hu.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨ht, hx⟩

private lemma continuousOn_time {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun t => u t x) (Ici 0) :=
  hu.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht, hx⟩

private lemma continuousOn_weighted {u : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 1)) (hK : ContinuousOn K (Icc 0 1)) :
    ContinuousOn (fun t => ∫ y in (0 : ℝ)..1, K y * u t y) (Ici 0) :=
  continuousOn_integral_of_prod (c := fun t => max t 0) (by fun_prop) (fun t => le_max_right t 0)
    (fun _ ht => max_eq_left ht) ((hK.comp continuous_snd.continuousOn
      (show MapsTo Prod.snd (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) from fun _ hq => hq.2)).mul hu)

private lemma continuousOn_mass {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Icc 0 1)) :
    ContinuousOn (fun t => mass (u t)) (Ici 0) := by
  have := continuousOn_weighted hu (K := fun _ => 1) continuousOn_const
  simpa [mass] using this

private lemma Model.Hypotheses.continuousOn_ω_left {M : Model} (hM : M.Hypotheses) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun x => M.ω x y) (Icc 0 1) :=
  hM.continuousOn_ω.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, hy⟩

private lemma Model.Hypotheses.continuousOn_Ψ_right {M : Model} (hM : M.Hypotheses) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun y => M.Ψ x y) (Icc 0 1) :=
  hM.continuousOn_Ψ.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨hx, hy⟩

/-! ### Positivity of solutions -/

section Positivity

variable {M : Model} {n ℓ p : ℝ → ℝ → ℝ}

private lemma IsSolution.n_pos (hM : M.Hypotheses) (hs : IsSolution M n ℓ p)
    (hn₀ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < n 0 x) {t : ℝ} (ht : 0 ≤ t) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 < n t x := by
  have hc : ContinuousOn (fun s => M.r x - M.d x * mass (n s) - M.μ x * pressure M (ℓ s) x)
      (Ici 0) :=
    (continuousOn_const.sub (continuousOn_const.mul (continuousOn_mass hs.continuousOn_n))).sub
      (continuousOn_const.mul
        (continuousOn_weighted hs.continuousOn_ℓ (hM.continuousOn_Ψ_right hx)))
  have h := mul_exp_le hc (continuousOn_time hs.continuousOn_n hx)
    (fun s hs' => hs.hasDerivAt_n s hs' x hx) (fun _ _ => le_rfl) ht
  exact lt_of_lt_of_le (mul_pos (hn₀ x hx) (exp_pos _)) h

private lemma IsSolution.p_pos (hM : M.Hypotheses) (hs : IsSolution M n ℓ p)
    (hp₀ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < p 0 y) {t : ℝ} (ht : 0 ≤ t) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : 0 < p t y := by
  have hc : ContinuousOn (fun s => stimulation M (n s) y - M.k₂ * p s y) (Ici 0) :=
    (continuousOn_weighted hs.continuousOn_n (hM.continuousOn_ω_left hy)).sub
      (continuousOn_const.mul (continuousOn_time hs.continuousOn_p hy))
  have h := mul_exp_le hc (continuousOn_time hs.continuousOn_p hy)
    (fun s hs' => hs.hasDerivAt_p s hs' y hy) (fun _ _ => le_of_eq (by ring)) ht
  exact lt_of_lt_of_le (mul_pos (hp₀ y hy) (exp_pos _)) h

private lemma IsSolution.ℓ_nonneg (hM : M.Hypotheses) (hs : IsSolution M n ℓ p)
    (hℓ₀ : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ 0 y) (hp₀ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < p 0 y) {t : ℝ}
    (ht : 0 ≤ t) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ ℓ t y := by
  have hc : ContinuousOn (fun s => -(M.ν y * mass (n s) + M.k₁)) (Ici 0) :=
    ((continuousOn_const.mul (continuousOn_mass hs.continuousOn_n)).add continuousOn_const).neg
  have h := mul_exp_le hc (continuousOn_time hs.continuousOn_ℓ hy)
    (fun s hs' => hs.hasDerivAt_ℓ s hs' y hy)
    (fun s hs' => by have := hs.p_pos hM hp₀ hs'.le hy; linarith) ht
  exact le_trans (mul_nonneg (hℓ₀ y hy) (exp_pos _).le) h

end Positivity

/-! ### Weak convergence -/

section Weak

variable {n : ℝ → ℝ → ℝ} {nInf : Measure ℝ}

private lemma TendstoWeakly.ae_mem (h : TendstoWeakly n nInf) :
    ∀ᵐ x ∂nInf, x ∈ Icc (0 : ℝ) 1 :=
  mem_ae_iff.2 h.measure_compl

private lemma TendstoWeakly.tendsto_mass (h : TendstoWeakly n nInf) :
    Tendsto (fun t => mass (n t)) atTop (𝓝 (limitMass nInf)) := by
  have := h.tendsto (fun _ => 1) continuous_const
  simpa [mass, limitMass] using this

private lemma TendstoWeakly.tendsto_stimulation {M : Model} (hM : M.Hypotheses)
    (h : TendstoWeakly n nInf) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t => stimulation M (n t) y) atTop (𝓝 (∫ x, M.ω x y ∂nInf)) := by
  have hg : Continuous fun x => M.ω (clamp x) y :=
    hM.continuousOn_ω.comp_continuous (f := fun x => (clamp x, y))
      (continuous_clamp.prodMk continuous_const) (fun x => ⟨clamp_mem x, hy⟩)
  have := h.tendsto _ hg
  have e1 : ∀ t, ∫ x in (0 : ℝ)..1, M.ω (clamp x) y * n t x = stimulation M (n t) y :=
    fun t => intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx; simp only [clamp_eq hx]
  have e2 : ∫ x, M.ω (clamp x) y ∂nInf = ∫ x, M.ω x y ∂nInf :=
    integral_congr_ae (h.ae_mem.mono fun x hx => by simp only [clamp_eq hx])
  simpa only [e1, e2] using this

end Weak

/-- **Convergence of the lymphocyte densities (Lemma 1).** Assume the standing hypotheses
(`r, d, μ, ν` continuous and positive on `[0, 1]`, `Ψ, ω` continuous and positive on
`[0, 1]²`, `k₁, k₂ > 0`), let `(n, ℓ, p)` be a classical solution with `ℓ(0, ·) ≥ 0` and
`p(0, ·) > 0` on `[0, 1]`, and suppose `n(t, ·)` converges weakly to a finite measure `n^∞`
carried by `[0, 1]`. Then for every `y ∈ [0, 1]`, `p(t, y) → p^∞(y) = (1/k₂) ∫ ω(x, y) dn^∞(x)`
and `ℓ(t, y) → ℓ^∞(y) = p^∞(y) / (ν(y) ρ^∞ + k₁)` as `t → ∞`, where `ρ^∞ = n^∞(ℝ)`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.3, Lemma 1, (4.13). -/
theorem tendsto_lymphocytes {M : Model} (hM : M.Hypotheses) {n ℓ p : ℝ → ℝ → ℝ}
    (hs : IsSolution M n ℓ p) (hℓ₀ : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ 0 y)
    (hp₀ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < p 0 y) {nInf : Measure ℝ} (hconv : TendstoWeakly n nInf)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t => p t y) atTop (𝓝 (naiveLimit M nInf y)) ∧
      Tendsto (fun t => ℓ t y) atTop (𝓝 (effectorLimit M nInf y)) := by
  have := hconv.isFiniteMeasure
  have hk₂ := hM.k₂_pos
  have hχ := hconv.tendsto_stimulation hM hy
  set χbar := ∫ x, M.ω x y ∂nInf with hχbar
  have hχ0 : 0 ≤ χbar :=
    integral_nonneg_of_ae (hconv.ae_mem.mono fun x hx => (hM.ω_pos x hx y hy).le)
  have hppos : ∀ t, 0 ≤ t → 0 < p t y := fun t ht => hs.p_pos hM hp₀ ht hy
  have hq : ∀ t, 1 ≤ t → HasDerivAt (fun s => (p s y)⁻¹)
      (M.k₂ - stimulation M (n t) y * (p t y)⁻¹) t := by
    intro t ht
    have hp := hppos t (by linarith)
    have h := (hs.hasDerivAt_p t (by linarith) y hy).inv hp.ne'
    convert h using 1
    field_simp
    ring
  have hp_lim : Tendsto (fun t => p t y) atTop (𝓝 (naiveLimit M nInf y)) := by
    rcases hχ0.lt_or_eq with hpos | hzero
    · have hql := tendsto_of_affine (z := fun s => (p s y)⁻¹) (A := fun _ => M.k₂)
        (B := fun t => stimulation M (n t) y) (T := 1) hpos hq
        (fun t ht => (inv_pos.2 (hppos t (by linarith))).le) tendsto_const_nhds hχ
      have := hql.inv₀ (div_ne_zero hk₂.ne' hpos.ne')
      simp only [inv_inv, inv_div] at this
      simpa [naiveLimit, ← hχbar] using this
    · have hnl : naiveLimit M nInf y = 0 := by
        simp only [naiveLimit, ← hχbar, ← hzero, zero_div]
      rw [hnl, tendsto_order]
      refine ⟨fun u hu => eventually_atTop.2 ⟨0, fun t ht => hu.trans (hppos t ht)⟩,
        fun u hu => ?_⟩
      set ε := M.k₂ * u / 2 with hεdef
      have hε : 0 < ε := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hχ.eventually (ge_mem_nhds (hzero ▸ hε)))
      have hev := eventually_gt_of_le_deriv (z := fun s => (p s y)⁻¹) (a := M.k₂) (b := ε)
        (T := max N 1) (u := u⁻¹) hε ?_ (fun t ht => hq t ((le_max_right _ _).trans ht))
        (fun t ht => ?_)
      · filter_upwards [hev, eventually_ge_atTop 0] with t h1 h2
        exact (inv_lt_inv₀ hu (hppos t h2)).1 h1
      · rw [hεdef, inv_eq_one_div, div_lt_div_iff₀ hu (by positivity)]
        nlinarith [mul_pos hk₂ hu]
      · have h1 := hN t ((le_max_left _ _).trans ht.le)
        have h2 := (inv_pos.2 (hppos t (by linarith [le_max_right N 1]))).le
        nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  refine ⟨hp_lim, ?_⟩
  have hB : Tendsto (fun t => M.ν y * mass (n t) + M.k₁) atTop
      (𝓝 (M.ν y * limitMass nInf + M.k₁)) :=
    (hconv.tendsto_mass.const_mul _).add_const _
  have hBpos : 0 < M.ν y * limitMass nInf + M.k₁ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (hM.ν_pos y hy).le measureReal_nonneg) hM.k₁_pos
  have := tendsto_of_affine (z := fun t => ℓ t y) (A := fun t => p t y)
    (B := fun t => M.ν y * mass (n t) + M.k₁) (T := 1) hBpos
    (fun t ht => hs.hasDerivAt_ℓ t (by linarith) y hy)
    (fun t ht => hs.ℓ_nonneg hM hℓ₀ hp₀ (by linarith) hy) hp_lim hB
  simpa [effectorLimit] using this

private lemma tendsto_sub_right_atTop (T : ℝ) : Tendsto (fun t : ℝ => t - T) atTop atTop :=
  (tendsto_atTop_add_const_right atTop (-T) tendsto_id).congr fun t => by
    simp [sub_eq_add_neg]

private lemma intervalIntegrable_of_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])

/-- Weak limits concentrate where the limit fitness vanishes. -/
private lemma selection {n rate : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {nInf : Measure ℝ}
    (hF : ContinuousOn F (Icc 0 1))
    (hn : ∀ t, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => n s x) (rate t x * n t x) t)
    (hpos : ∀ t, 0 ≤ t → ∀ x ∈ Icc (0 : ℝ) 1, 0 < n t x)
    (hcont : ∀ t, 0 ≤ t → ContinuousOn (n t) (Icc 0 1))
    (hunif : ∀ ε > 0, ∃ T, 1 ≤ T ∧ ∀ t, T ≤ t → ∀ x ∈ Icc (0 : ℝ) 1, |rate t x - F x| ≤ ε)
    (hconv : TendstoWeakly n nInf) :
    (∀ x ∈ Icc (0 : ℝ) 1, F x ≤ 0) ∧ ((∀ x ∈ Icc (0 : ℝ) 1, F x < 0) → nInf = 0) ∧
      ∀ x₀, (∀ x ∈ Icc (0 : ℝ) 1, x ≠ x₀ → F x < 0) → nInf = nInf univ • Measure.dirac x₀ := by
  have := hconv.isFiniteMeasure
  have hρ := hconv.tendsto_mass
  have hgrow : ∀ T, 1 ≤ T → ∀ c, c ≠ 0 → ∀ x ∈ Icc (0 : ℝ) 1, (∀ t, T ≤ t → c ≤ rate t x) →
      ∀ t, T ≤ t → n T x * exp (c * (t - T)) ≤ n t x := by
    intro T hT c hc x hx hr t ht
    exact growth_lower hc (fun s hs => hn s (by linarith) x hx)
      (fun s hs => mul_le_mul_of_nonneg_right (hr s hs.le) (hpos s (by linarith) x hx).le) ht
  have hdecay : ∀ T, 1 ≤ T → ∀ c, c ≠ 0 → ∀ x ∈ Icc (0 : ℝ) 1, (∀ t, T ≤ t → rate t x ≤ c) →
      ∀ t, T ≤ t → n t x ≤ n T x * exp (c * (t - T)) := by
    intro T hT c hc x hx hr t ht
    exact growth_upper hc (fun s hs => hn s (by linarith) x hx)
      (fun s hs => mul_le_mul_of_nonneg_right (hr s hs.le) (hpos s (by linarith) x hx).le) ht
  have hmass0 : ∀ t, 0 ≤ t → 0 ≤ mass (n t) := fun t ht =>
    intervalIntegral.integral_nonneg zero_le_one fun x hx => (hpos t ht x hx).le
  -- the limit fitness is nonpositive
  have hle0 : ∀ x ∈ Icc (0 : ℝ) 1, F x ≤ 0 := by
    intro x₀ hx₀
    by_contra hneg
    have hF0 : 0 < F x₀ := not_le.1 hneg
    have hε0 : 0 < F x₀ / 4 := by positivity
    obtain ⟨δ, hδ, hδF⟩ := Metric.continuousWithinAt_iff.1 (hF x₀ hx₀) (F x₀ / 2) (by positivity)
    obtain ⟨T, hT1, hT⟩ := hunif (F x₀ / 4) hε0
    obtain ⟨a', b', hab, ha0, hb1, hclose⟩ : ∃ a' b' : ℝ, a' < b' ∧ 0 ≤ a' ∧ b' ≤ 1 ∧
        ∀ x ∈ Icc a' b', dist x x₀ < δ := by
      refine ⟨max 0 (x₀ - δ / 2), min 1 (x₀ + δ / 2), ?_, le_max_left _ _, min_le_left _ _,
        fun x hx => ?_⟩
      · simp only [lt_min_iff, max_lt_iff]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hx₀.1, hx₀.2]
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2, le_max_right 0 (x₀ - δ / 2),
          min_le_right 1 (x₀ + δ / 2)]
    have hsub : Icc a' b' ⊆ Icc 0 1 := Icc_subset_Icc ha0 hb1
    have hrate : ∀ x ∈ Icc a' b', ∀ t, T ≤ t → F x₀ / 4 ≤ rate t x := by
      intro x hx t ht
      have h1 := hδF (hsub hx) (hclose x hx)
      rw [Real.dist_eq, abs_lt] at h1
      have h2 := abs_le.1 (hT t ht x (hsub hx))
      linarith [h1.1, h2.1]
    have hT0 : (0 : ℝ) ≤ T := by linarith
    have hc0 : 0 < ∫ x in a'..b', n T x :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (intervalIntegrable_of_continuousOn_Icc hab.le ((hcont T hT0).mono hsub))
        (fun x hx => hpos T hT0 x (hsub (Ioo_subset_Icc_self hx))) hab
    have hlow : ∀ t, T ≤ t → (∫ x in a'..b', n T x) * exp (F x₀ / 4 * (t - T)) ≤ mass (n t) := by
      intro t ht
      have ht0 : (0 : ℝ) ≤ t := by linarith
      rw [← intervalIntegral.integral_mul_const]
      calc ∫ x in a'..b', n T x * exp (F x₀ / 4 * (t - T))
          ≤ ∫ x in a'..b', n t x :=
            intervalIntegral.integral_mono_on hab.le
              (intervalIntegrable_of_continuousOn_Icc hab.le
                (((hcont T hT0).mono hsub).mul continuousOn_const))
              (intervalIntegrable_of_continuousOn_Icc hab.le ((hcont t ht0).mono hsub))
              (fun x hx => hgrow T hT1 _ hε0.ne' x (hsub hx) (fun s hs => hrate x hx s hs) t ht)
        _ ≤ mass (n t) :=
            intervalIntegral.integral_mono_interval ha0 hab.le hb1
              (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
                (hpos t ht0 x (Ioc_subset_Icc_self hx)).le)
              (intervalIntegrable_of_continuousOn (hcont t ht0))
    have hbig : Tendsto (fun t => (∫ x in a'..b', n T x) * exp (F x₀ / 4 * (t - T))) atTop
        atTop :=
      (Real.tendsto_exp_atTop.comp
        ((tendsto_sub_right_atTop T).const_mul_atTop hε0)).const_mul_atTop hc0
    obtain ⟨t, ht1, ht2, ht3⟩ := ((hbig.eventually_gt_atTop (limitMass nInf + 1)).and
      ((hρ.eventually (gt_mem_nhds (lt_add_one _))).and (eventually_ge_atTop T))).exists
    linarith [hlow t ht3]
  -- if the limit fitness is negative everywhere, the limit vanishes
  have hzero : (∀ x ∈ Icc (0 : ℝ) 1, F x < 0) → nInf = 0 := by
    intro hneg
    obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hF
    have hε0 : 0 < -F xm / 2 := by have := hneg xm hxm; linarith
    obtain ⟨T, hT1, hT⟩ := hunif (-F xm / 2) hε0
    have hT0 : (0 : ℝ) ≤ T := by linarith
    have hup : ∀ t, T ≤ t → mass (n t) ≤ mass (n T) * exp (-(-F xm / 2) * (t - T)) := by
      intro t ht
      have hpt : ∀ x ∈ Icc (0 : ℝ) 1, n t x ≤ n T x * exp (-(-F xm / 2) * (t - T)) :=
        fun x hx => hdecay T hT1 _ (by linarith) x hx (fun s hs => by
          have h1 := (abs_le.1 (hT s hs x hx)).2
          have h2 : F x ≤ F xm := isMaxOn_iff.1 hmax x hx
          linarith) t ht
      calc mass (n t) ≤ ∫ x in (0 : ℝ)..1, n T x * exp (-(-F xm / 2) * (t - T)) :=
            intervalIntegral.integral_mono_on zero_le_one
              (intervalIntegrable_of_continuousOn (hcont t (by linarith)))
              (intervalIntegrable_of_continuousOn ((hcont T hT0).mul continuousOn_const)) hpt
        _ = mass (n T) * exp (-(-F xm / 2) * (t - T)) := intervalIntegral.integral_mul_const _ _
    have hlim0 : Tendsto (fun t => mass (n t)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_mul_exp_neg hε0 T (mass (n T)))
        (eventually_atTop.2 ⟨0, fun t ht => hmass0 t ht⟩) (eventually_atTop.2 ⟨T, hup⟩)
    have h0 : nInf.real univ = 0 := tendsto_nhds_unique hρ hlim0
    rw [← Measure.measure_univ_eq_zero]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  refine ⟨hle0, hzero, fun x₀ hx₀ => ?_⟩
  -- away from `x₀` the limit carries no mass
  have hS : ∀ δ > 0, nInf {x | δ ≤ |x - x₀|} = 0 := by
    intro δ hδ
    have hK : IsCompact (Icc (0 : ℝ) 1 ∩ {x | δ / 2 ≤ |x - x₀|}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
    obtain ⟨ε, hε0, hεK⟩ : ∃ ε > 0, ∀ x ∈ Icc (0 : ℝ) 1 ∩ {x | δ / 2 ≤ |x - x₀|},
        F x ≤ -(2 * ε) := by
      rcases (Icc (0 : ℝ) 1 ∩ {x | δ / 2 ≤ |x - x₀|}).eq_empty_or_nonempty with hE | hne
      · exact ⟨1, one_pos, by simp [hE]⟩
      · obtain ⟨xm, hxm, hmax⟩ := hK.exists_isMaxOn hne (hF.mono inter_subset_left)
        have hxne : xm ≠ x₀ := by
          intro h
          have := hxm.2
          simp only [mem_ofPred_eq, h, sub_self, abs_zero] at this
          linarith
        have hlt : F xm < 0 := hx₀ xm hxm.1 hxne
        exact ⟨-F xm / 2, by linarith, fun x hx => by
          have := isMaxOn_iff.1 hmax x hx; linarith⟩
    obtain ⟨T, hT1, hT⟩ := hunif ε hε0
    have hT0 : (0 : ℝ) ≤ T := by linarith
    obtain ⟨N0, hN0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont T hT0)
    have hN00 : 0 ≤ N0 := (norm_nonneg _).trans (hN0 0 ⟨le_rfl, zero_le_one⟩)
    have hdec : ∀ t, T ≤ t → ∀ x ∈ Icc (0 : ℝ) 1, δ / 2 ≤ |x - x₀| →
        n t x ≤ N0 * exp (-ε * (t - T)) := by
      intro t ht x hx hxδ
      have h1 := hdecay T hT1 (-ε) (by linarith) x hx (fun s hs => by
        have := (abs_le.1 (hT s hs x hx)).2
        have := hεK x ⟨hx, hxδ⟩
        linarith) t ht
      have h2 : n T x ≤ N0 := (le_abs_self _).trans (by simpa using hN0 x hx)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
    set g : ℝ → ℝ := fun x => max 0 (min 1 ((2 * |x - x₀| - δ) / δ)) with hg
    have hgc : Continuous g := by
      simp only [hg]
      exact continuous_const.max (continuous_const.min
        (((continuous_const.mul (continuous_id.sub continuous_const).abs).sub
          continuous_const).div_const δ))
    have hg0 : ∀ x, 0 ≤ g x := fun x => le_max_left _ _
    have hg1 : ∀ x, g x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
    have hgz : ∀ x, |x - x₀| < δ / 2 → g x = 0 := by
      intro x hx
      have : (2 * |x - x₀| - δ) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
      exact max_eq_left ((min_le_right _ _).trans this.le)
    have hgo : ∀ x, δ ≤ |x - x₀| → g x = 1 := by
      intro x hx
      have : 1 ≤ (2 * |x - x₀| - δ) / δ := by rw [le_div_iff₀ hδ]; linarith
      simp only [hg, min_eq_left this, max_eq_right zero_le_one]
    have hlim : Tendsto (fun t => ∫ x in (0 : ℝ)..1, g x * n t x) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_mul_exp_neg hε0 T N0) (eventually_atTop.2 ⟨T, fun t ht => ?_⟩)
        (eventually_atTop.2 ⟨T, fun t ht => ?_⟩)
      · exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
          mul_nonneg (hg0 x) (hpos t (by linarith) x hx).le
      · calc ∫ x in (0 : ℝ)..1, g x * n t x ≤ ∫ _ in (0 : ℝ)..1, N0 * exp (-ε * (t - T)) :=
              intervalIntegral.integral_mono_on zero_le_one
                (intervalIntegrable_of_continuousOn
                  (hgc.continuousOn.mul (hcont t (by linarith))))
                intervalIntegrable_const (fun x hx => ?_)
          _ = N0 * exp (-ε * (t - T)) := by simp
        rcases lt_or_ge |x - x₀| (δ / 2) with h | h
        · rw [hgz x h, zero_mul]; exact mul_nonneg hN00 (exp_pos _).le
        · calc g x * n t x ≤ 1 * n t x :=
                mul_le_mul_of_nonneg_right (hg1 x) (hpos t (by linarith) x hx).le
            _ ≤ N0 * exp (-ε * (t - T)) := by rw [one_mul]; exact hdec t ht x hx h
    have hint : ∫ x, g x ∂nInf = 0 := tendsto_nhds_unique (hconv.tendsto g hgc) hlim
    have hmeas : MeasurableSet {x : ℝ | δ ≤ |x - x₀|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hle : nInf.real {x | δ ≤ |x - x₀|} ≤ ∫ x, g x ∂nInf := by
      rw [← integral_indicator_one hmeas]
      refine integral_mono ((integrable_const 1).indicator hmeas) ?_ fun x => ?_
      · exact Integrable.mono' (integrable_const 1) hgc.aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hg1 x)
      · by_cases hx : x ∈ {x : ℝ | δ ≤ |x - x₀|}
        · rw [indicator_of_mem hx, Pi.one_apply, hgo x hx]
        · rw [indicator_of_notMem hx]; exact hg0 x
    have h0 : nInf.real {x | δ ≤ |x - x₀|} = 0 :=
      le_antisymm (hle.trans hint.le) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  have hcompl : nInf {x₀}ᶜ = 0 := by
    refine measure_mono_null (fun x hx => ?_)
      (measure_iUnion_null fun k : ℕ => hS (1 / ((k : ℝ) + 1)) (by positivity))
    have hpos' : 0 < |x - x₀| := abs_pos.2 (sub_ne_zero.2 hx)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos'
    exact mem_iUnion.2 ⟨k, hk.le⟩
  have h1 : nInf.restrict {x₀} = nInf := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hcompl)
  have h2 : nInf univ = nInf {x₀} := by
    conv_lhs => rw [← h1]
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [h2, ← Measure.restrict_singleton, h1]

private lemma Model.Hypotheses.continuousOn_stimulationMax {M : Model} (hM : M.Hypotheses) :
    ContinuousOn (stimulationMax M) (Icc 0 1) := by
  have hωc : Continuous (Function.uncurry fun y x => M.ω (clamp x) (clamp y)) :=
    hM.continuousOn_ω.comp_continuous (f := fun q : ℝ × ℝ => (clamp q.2, clamp q.1))
      ((continuous_clamp.comp continuous_snd).prodMk (continuous_clamp.comp continuous_fst))
      (fun q => ⟨clamp_mem q.2, clamp_mem q.1⟩)
  refine (IsCompact.continuous_sSup (K := Icc (0 : ℝ) 1)
    (f := fun (y x : ℝ) => M.ω (clamp x) (clamp y)) isCompact_Icc hωc).continuousOn.congr
    fun y hy => ?_
  simp only [stimulationMax]
  congr 1
  exact image_congr fun x hx => by simp only [clamp_eq hx, clamp_eq hy]

/-- The common part of both concentration theorems. -/
private theorem core {M : Model} (hM : M.Hypotheses) {n ℓ p : ℝ → ℝ → ℝ}
    (hs : IsSolution M n ℓ p) (hn₀ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < n 0 x)
    (hℓ₀ : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ 0 y) (hp₀ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < p 0 y)
    {nInf : Measure ℝ} (hconv : TendstoWeakly n nInf) :
    ContinuousOn (effectorLimit M nInf) (Icc 0 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun t => pressure M (ℓ t) x) atTop
      (𝓝 (pressure M (effectorLimit M nInf) x))) ∧
    0 < limitMass nInf ∧ limitMass nInf ≤ carryingCapacity M ∧
    (∀ y ∈ Icc (0 : ℝ) 1, 0 < effectorLimit M nInf y ∧
      effectorLimit M nInf y ≤ effectorBound M y) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      fitness M (limitMass nInf) (pressure M (effectorLimit M nInf) x) x ≤ 0) ∧
    ∀ x₀, IsStrictArgmax
        (fun x => fitness M (limitMass nInf) (pressure M (effectorLimit M nInf) x) x) x₀ →
      fitness M (limitMass nInf) (pressure M (effectorLimit M nInf) x₀) x₀ = 0 ∧
      nInf = nInf univ • Measure.dirac x₀ := by
  have := hconv.isFiniteMeasure
  set R0 := limitMass nInf with hR0
  set L0 := effectorLimit M nInf with hL0
  have hR0nn : 0 ≤ R0 := measureReal_nonneg
  have hk₁ := hM.k₁_pos
  have hk₂ := hM.k₂_pos
  have hρ := hconv.tendsto_mass
  have hlim := fun y (hy : y ∈ Icc (0 : ℝ) 1) => tendsto_lymphocytes hM hs hℓ₀ hp₀ hconv hy
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨Wω, hWω⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hM.continuousOn_ω
  obtain ⟨WΨ, hWΨ⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hM.continuousOn_Ψ
  obtain ⟨Wd, hWd⟩ := isCompact_Icc.exists_bound_of_continuousOn hM.continuousOn_d
  obtain ⟨Wμ, hWμ⟩ := isCompact_Icc.exists_bound_of_continuousOn hM.continuousOn_μ
  have hωle : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |M.ω x y| ≤ Wω := fun x hx y hy => by
    simpa using hWω (x, y) ⟨hx, hy⟩
  have hΨle : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |M.Ψ x y| ≤ WΨ := fun x hx y hy => by
    simpa using hWΨ (x, y) ⟨hx, hy⟩
  have hdle : ∀ x ∈ Icc (0 : ℝ) 1, |M.d x| ≤ Wd := fun x hx => by simpa using hWd x hx
  have hμle : ∀ x ∈ Icc (0 : ℝ) 1, |M.μ x| ≤ Wμ := fun x hx => by simpa using hWμ x hx
  have hWω0 : 0 ≤ Wω := (abs_nonneg _).trans (hωle 0 hI 0 hI)
  have hWΨ0 : 0 ≤ WΨ := (abs_nonneg _).trans (hΨle 0 hI 0 hI)
  have hWμ0 : 0 ≤ Wμ := (abs_nonneg _).trans (hμle 0 hI)
  have hnpos : ∀ t, 0 ≤ t → ∀ x ∈ Icc (0 : ℝ) 1, 0 < n t x := fun t ht x hx =>
    hs.n_pos hM hn₀ ht hx
  have hppos : ∀ t, 0 ≤ t → ∀ y ∈ Icc (0 : ℝ) 1, 0 < p t y := fun t ht y hy =>
    hs.p_pos hM hp₀ ht hy
  have hℓnn : ∀ t, 0 ≤ t → ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ t y := fun t ht y hy =>
    hs.ℓ_nonneg hM hℓ₀ hp₀ ht hy
  have hmass0 : ∀ t, 0 ≤ t → 0 ≤ mass (n t) := fun t ht =>
    intervalIntegral.integral_nonneg zero_le_one fun x hx => (hnpos t ht x hx).le
  -- continuity and bounds of the limit profiles
  have hωc : Continuous (Function.uncurry fun x y => M.ω (clamp x) (clamp y)) :=
    hM.continuousOn_ω.comp_continuous (f := fun q : ℝ × ℝ => (clamp q.1, clamp q.2))
      ((continuous_clamp.comp continuous_fst).prodMk (continuous_clamp.comp continuous_snd))
      (fun q => ⟨clamp_mem q.1, clamp_mem q.2⟩)
  have hNc : Continuous fun y => ∫ x, M.ω (clamp x) (clamp y) ∂nInf := by
    refine continuous_of_dominated (bound := fun _ => Wω) (fun y => ?_)
      (fun y => ae_of_all _ fun x => ?_) (integrable_const _) (ae_of_all _ fun x => ?_)
    · exact (hωc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · simpa using hωle _ (clamp_mem x) _ (clamp_mem y)
    · exact hωc.comp (continuous_const.prodMk continuous_id)
  have hωint : ∀ y ∈ Icc (0 : ℝ) 1, Integrable (fun x => M.ω x y) nInf := fun y hy =>
    Integrable.mono' (integrable_const Wω)
      ((hωc.comp (continuous_id.prodMk
        (continuous_const : Continuous fun _ : ℝ => y))).aestronglyMeasurable.congr
        (hconv.ae_mem.mono fun x hx => by simp [clamp_eq hx, clamp_eq hy]))
      (hconv.ae_mem.mono fun x hx => by simpa using hωle x hx y hy)
  have hnaive_c : ContinuousOn (naiveLimit M nInf) (Icc 0 1) :=
    ((hNc.div_const M.k₂).continuousOn).congr fun y hy => by
      simp only [naiveLimit]
      congr 1
      exact integral_congr_ae (hconv.ae_mem.mono fun x hx => by
        simp only [clamp_eq hx, clamp_eq hy])
  have hD : ∀ y ∈ Icc (0 : ℝ) 1, 0 < M.ν y * R0 + M.k₁ := fun y hy =>
    add_pos_of_nonneg_of_pos (mul_nonneg (hM.ν_pos y hy).le hR0nn) hk₁
  have hL0c : ContinuousOn L0 (Icc 0 1) :=
    hnaive_c.div ((hM.continuousOn_ν.mul continuousOn_const).add continuousOn_const)
      fun y hy => (hD y hy).ne'
  have hnaive0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ naiveLimit M nInf y := fun y hy =>
    div_nonneg (integral_nonneg_of_ae (hconv.ae_mem.mono fun x hx =>
      (hM.ω_pos x hx y hy).le)) hk₂.le
  have hL0nn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ L0 y := fun y hy =>
    div_nonneg (hnaive0 y hy) (hD y hy).le
  -- eventual uniform bounds on the lymphocytes
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hρ.eventually (ge_mem_nhds (lt_add_one R0)))
  obtain ⟨T0, hT01, hmassT⟩ : ∃ T0 : ℝ, 1 ≤ T0 ∧ ∀ t, T0 ≤ t → mass (n t) ≤ R0 + 1 :=
    ⟨max N 1, le_max_right _ _, fun t ht => hN t ((le_max_left _ _).trans ht)⟩
  have hT00 : (0 : ℝ) ≤ T0 := by linarith
  have hX0 : 0 < Wω * (R0 + 1) + 1 := by positivity
  have hχX : ∀ t, T0 ≤ t → ∀ y ∈ Icc (0 : ℝ) 1,
      stimulation M (n t) y ≤ Wω * (R0 + 1) + 1 := by
    intro t ht y hy
    have ht0 : 0 ≤ t := by linarith
    calc stimulation M (n t) y ≤ ∫ x in (0 : ℝ)..1, Wω * n t x :=
          intervalIntegral.integral_mono_on zero_le_one
            (intervalIntegrable_of_continuousOn
              ((hM.continuousOn_ω_left hy).mul (continuousOn_slice hs.continuousOn_n ht0)))
            (intervalIntegrable_of_continuousOn
              (continuousOn_const.mul (continuousOn_slice hs.continuousOn_n ht0)))
            (fun x hx => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hωle x hx y hy))
              (hnpos t ht0 x hx).le)
      _ = Wω * mass (n t) := intervalIntegral.integral_const_mul _ _
      _ ≤ Wω * (R0 + 1) := mul_le_mul_of_nonneg_left (hmassT t ht) hWω0
      _ ≤ Wω * (R0 + 1) + 1 := by linarith
  obtain ⟨Pm, hPm⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_slice hs.continuousOn_p hT00)
  have hpP : ∀ t, T0 ≤ t → ∀ y ∈ Icc (0 : ℝ) 1,
      p t y ≤ max Pm ((Wω * (R0 + 1) + 1) / M.k₂) := by
    intro t ht y hy
    have hq : ∀ s, T0 ≤ s → HasDerivAt (fun s => (p s y)⁻¹)
        (M.k₂ - stimulation M (n s) y * (p s y)⁻¹) s := by
      intro s hs'
      have hp := hppos s (by linarith) y hy
      have h := (hs.hasDerivAt_p s (by linarith) y hy).inv hp.ne'
      convert h using 1
      field_simp
      ring
    have h := le_sub_of_le_deriv (a := M.k₂) (b := Wω * (R0 + 1) + 1) hX0.ne' hq
      (fun s hs' => ?_) ht
    · beta_reduce at h
      have hmin := min_le_of_le_sub (exp_pos _).le (exp_neg_mul_sub_le_one hX0.le ht) h
      have hpT := hppos T0 hT00 y hy
      have hm0 : 0 < min (p T0 y)⁻¹ (M.k₂ / (Wω * (R0 + 1) + 1)) :=
        lt_min (inv_pos.2 hpT) (div_pos hk₂ hX0)
      have := inv_anti₀ hm0 hmin
      rw [inv_inv] at this
      refine this.trans ?_
      rcases min_cases (p T0 y)⁻¹ (M.k₂ / (Wω * (R0 + 1) + 1)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, inv_inv]
        exact le_max_of_le_left ((le_abs_self _).trans (by simpa using hPm y hy))
      · rw [hm, inv_div]
        exact le_max_right _ _
    · show M.k₂ - (Wω * (R0 + 1) + 1) * (p s y)⁻¹ ≤ M.k₂ - stimulation M (n s) y * (p s y)⁻¹
      have := mul_le_mul_of_nonneg_right (hχX s hs'.le y hy)
        (inv_pos.2 (hppos s (by linarith) y hy)).le
      linarith
  obtain ⟨Lm, hLm⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_slice hs.continuousOn_ℓ hT00)
  set P := max Pm ((Wω * (R0 + 1) + 1) / M.k₂) with hP
  set Lb := max Lm (P / M.k₁) with hLb
  have hℓL : ∀ t, T0 ≤ t → ∀ y ∈ Icc (0 : ℝ) 1, ℓ t y ≤ Lb := by
    intro t ht y hy
    have h := sub_le_of_deriv_le (z := fun s => ℓ s y) (a := P) (b := M.k₁) hk₁.ne'
      (fun s hs' => hs.hasDerivAt_ℓ s (by linarith) y hy) (fun s hs' => ?_) ht
    · have hmax := le_max_of_sub_le (exp_pos _).le (exp_neg_mul_sub_le_one hk₁.le ht) h
      exact hmax.trans (max_le_max ((le_abs_self _).trans (by simpa using hLm y hy)) le_rfl)
    · show p s y - (M.ν y * mass (n s) + M.k₁) * ℓ s y ≤ P - M.k₁ * ℓ s y
      have h1 := hpP s hs'.le y hy
      have h2 := mul_nonneg (mul_nonneg (hM.ν_pos y hy).le (hmass0 s (by linarith)))
        (hℓnn s (by linarith) y hy)
      nlinarith
  have hL0L : ∀ y ∈ Icc (0 : ℝ) 1, L0 y ≤ Lb := fun y hy =>
    le_of_tendsto (hlim y hy).2 (eventually_atTop.2 ⟨T0, fun t ht => hℓL t ht y hy⟩)
  -- uniform convergence of the pressure
  have hsub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have he : Tendsto (fun t => ∫ y in (0 : ℝ)..1, |ℓ t y - L0 y|) atTop (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Lb)
      (F := fun t y => |ℓ t y - L0 y|) (f := fun _ => 0) (μ := volume) (a := 0) (b := 1)
      (eventually_atTop.2 ⟨T0, fun t ht =>
        ((((continuousOn_slice hs.continuousOn_ℓ (by linarith)).sub hL0c).abs).mono
          hsub).aestronglyMeasurable measurableSet_uIoc⟩)
      (eventually_atTop.2 ⟨T0, fun t ht => ae_of_all _ fun y hy => by
        have hy' := hsub hy
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_sub_le_iff.2 ⟨by linarith [hℓL t ht y hy', hL0nn y hy'],
          by linarith [hℓnn t (by linarith) y hy', hL0L y hy']⟩⟩)
      intervalIntegrable_const
      (ae_of_all _ fun y hy => by
        simpa [hL0] using ((hlim y (hsub hy)).2.sub_const (L0 y)).abs)
    simpa using this
  have hpress : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t, T0 ≤ t →
      |pressure M (ℓ t) x - pressure M L0 x| ≤ WΨ * ∫ y in (0 : ℝ)..1, |ℓ t y - L0 y| := by
    intro x hx t ht
    have hΨx := hM.continuousOn_Ψ_right hx
    have hℓt := continuousOn_slice hs.continuousOn_ℓ (by linarith : (0 : ℝ) ≤ t)
    rw [pressure, pressure, ← intervalIntegral.integral_sub
      (intervalIntegrable_of_continuousOn (f := fun y => M.Ψ x y * ℓ t y) (hΨx.mul hℓt))
      (intervalIntegrable_of_continuousOn (f := fun y => M.Ψ x y * L0 y) (hΨx.mul hL0c)),
      ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_of_continuousOn ((hΨx.mul hℓt).sub (hΨx.mul hL0c)).abs)
        (intervalIntegrable_of_continuousOn (continuousOn_const.mul (hℓt.sub hL0c).abs))
        fun y hy => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hΨle x hx y hy) (abs_nonneg _)
  have hpress_lim : ∀ x ∈ Icc (0 : ℝ) 1,
      Tendsto (fun t => pressure M (ℓ t) x) atTop (𝓝 (pressure M L0 x)) := by
    intro x hx
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
      (eventually_atTop.2 ⟨T0, fun t ht => ?_⟩) (by simpa using he.const_mul WΨ)
    rw [Real.norm_eq_abs]
    exact hpress x hx t ht
  -- the selection principle
  set F : ℝ → ℝ := fun x => fitness M R0 (pressure M L0 x) x with hFdef
  have hPc : ContinuousOn (fun x => pressure M L0 x) (Icc 0 1) :=
    continuousOn_integral_of_prod (c := clamp) continuous_clamp clamp_mem (fun _ hx => clamp_eq hx)
      (hM.continuousOn_Ψ.mul (hL0c.comp continuous_snd.continuousOn
        (show MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) from
          fun _ hq => hq.2)))
  have hFc : ContinuousOn F (Icc 0 1) :=
    (hM.continuousOn_r.sub (hM.continuousOn_d.mul continuousOn_const)).sub
      (hM.continuousOn_μ.mul hPc)
  have hg : Tendsto (fun t => Wd * |mass (n t) - R0| +
      Wμ * (WΨ * ∫ y in (0 : ℝ)..1, |ℓ t y - L0 y|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => |mass (n t) - R0|) atTop (𝓝 0) := by
      simpa [hR0] using (hρ.sub_const R0).abs
    simpa using (h1.const_mul Wd).add ((he.const_mul WΨ).const_mul Wμ)
  have hunif : ∀ ε > 0, ∃ T, 1 ≤ T ∧ ∀ t, T ≤ t → ∀ x ∈ Icc (0 : ℝ) 1,
      |(M.r x - M.d x * mass (n t) - M.μ x * pressure M (ℓ t) x) - F x| ≤ ε := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hg.eventually (ge_mem_nhds hε))
    refine ⟨max N1 T0, hT01.trans (le_max_right _ _), fun t ht x hx => ?_⟩
    have htT0 : T0 ≤ t := (le_max_right _ _).trans ht
    have hb := hN1 t ((le_max_left _ _).trans ht)
    have e1 : (M.r x - M.d x * mass (n t) - M.μ x * pressure M (ℓ t) x) - F x =
        -(M.d x * (mass (n t) - R0) + M.μ x * (pressure M (ℓ t) x - pressure M L0 x)) := by
      simp only [hFdef, fitness]; ring
    rw [e1, abs_neg]
    calc |M.d x * (mass (n t) - R0) + M.μ x * (pressure M (ℓ t) x - pressure M L0 x)|
        ≤ |M.d x * (mass (n t) - R0)| + |M.μ x * (pressure M (ℓ t) x - pressure M L0 x)| :=
          abs_add_le _ _
      _ = |M.d x| * |mass (n t) - R0| + |M.μ x| * |pressure M (ℓ t) x - pressure M L0 x| := by
          rw [abs_mul, abs_mul]
      _ ≤ Wd * |mass (n t) - R0| + Wμ * (WΨ * ∫ y in (0 : ℝ)..1, |ℓ t y - L0 y|) :=
          add_le_add (mul_le_mul_of_nonneg_right (hdle x hx) (abs_nonneg _))
            (mul_le_mul (hμle x hx) (hpress x hx t htT0) (abs_nonneg _) hWμ0)
      _ ≤ ε := hb
  obtain ⟨hle0, hzero, hdirac⟩ := selection
    (rate := fun t x => M.r x - M.d x * mass (n t) - M.μ x * pressure M (ℓ t) x)
    hFc (fun t ht x hx => hs.hasDerivAt_n t ht x hx) hnpos
    (fun t ht => continuousOn_slice hs.continuousOn_n ht) hunif hconv
  -- the limit is not the zero measure
  have hne : nInf ≠ 0 := by
    intro h0
    have hR : R0 = 0 := by simp [hR0, limitMass, h0]
    have hL : ∀ y, L0 y = 0 := fun y => by simp [hL0, effectorLimit, naiveLimit, h0]
    have hP0 : pressure M L0 0 = 0 := by simp [pressure, hL]
    have := hle0 0 hI
    simp only [hFdef, fitness, hR, hP0, mul_zero, sub_zero] at this
    linarith [hM.r_pos 0 hI]
  have hR0pos : 0 < R0 := by
    rw [hR0, limitMass, measureReal_def]
    exact ENNReal.toReal_pos (fun h => hne (Measure.measure_univ_eq_zero.1 h))
      (measure_ne_top _ _)
  obtain ⟨xs, hxs, hFxs⟩ : ∃ x ∈ Icc (0 : ℝ) 1, F x = 0 := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    exact hne (hzero fun x hx => lt_of_le_of_ne (hle0 x hx) (hcon x hx))
  have hRcap : R0 ≤ carryingCapacity M := by
    have hP0 : 0 ≤ pressure M L0 xs := intervalIntegral.integral_nonneg zero_le_one
      fun y hy => mul_nonneg (hM.Ψ_pos xs hxs y hy).le (hL0nn y hy)
    have h1 : R0 ≤ M.r xs / M.d xs := by
      rw [le_div_iff₀ (hM.d_pos xs hxs)]
      simp only [hFdef, fitness] at hFxs
      nlinarith [mul_nonneg (hM.μ_pos xs hxs).le hP0]
    have hbdd : BddAbove ((fun x => M.r x / M.d x) '' Icc 0 1) :=
      isCompact_Icc.bddAbove_image
        (hM.continuousOn_r.div hM.continuousOn_d fun x hx => (hM.d_pos x hx).ne')
    exact h1.trans (le_csSup hbdd (mem_image_of_mem _ hxs))
  have hωM : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, M.ω x y ≤ stimulationMax M y :=
    fun x hx y hy =>
      le_csSup (isCompact_Icc.bddAbove_image (hM.continuousOn_ω_left hy)) (mem_image_of_mem _ hx)
  have hL0le : ∀ y ∈ Icc (0 : ℝ) 1, L0 y ≤ effectorBound M y := by
    intro y hy
    have hI1 : ∫ x, M.ω x y ∂nInf ≤ stimulationMax M y * R0 := by
      have := integral_mono_ae (μ := nInf) (f := fun x => M.ω x y)
        (g := fun _ => stimulationMax M y) (hωint y hy) (integrable_const _)
        (hconv.ae_mem.mono fun x hx => hωM x hx y hy)
      simpa [hR0, limitMass, mul_comm] using this
    have hωM0 : 0 ≤ stimulationMax M y := (hM.ω_pos 0 hI y hy).le.trans (hωM 0 hI y hy)
    have h1 : L0 y ≤ naiveLimit M nInf y / M.k₁ :=
      div_le_div_of_nonneg_left (hnaive0 y hy) hk₁
        (by nlinarith [mul_nonneg (hM.ν_pos y hy).le hR0nn])
    have h2 : naiveLimit M nInf y ≤ stimulationMax M y * carryingCapacity M / M.k₂ :=
      div_le_div_of_nonneg_right (hI1.trans (mul_le_mul_of_nonneg_left hRcap hωM0)) hk₂.le
    calc L0 y ≤ naiveLimit M nInf y / M.k₁ := h1
      _ ≤ stimulationMax M y * carryingCapacity M / M.k₂ / M.k₁ :=
          div_le_div_of_nonneg_right h2 hk₁.le
      _ = effectorBound M y := by rw [effectorBound, div_div, mul_comm M.k₂ M.k₁]
  obtain ⟨q0, hq0, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨((0 : ℝ), (0 : ℝ)), hI, hI⟩ hM.continuousOn_ω
  have hm0 : 0 < Function.uncurry M.ω q0 := hM.ω_pos q0.1 hq0.1 q0.2 hq0.2
  have hL0pos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < L0 y := by
    intro y hy
    have h1 : Function.uncurry M.ω q0 * R0 ≤ ∫ x, M.ω x y ∂nInf := by
      have := integral_mono_ae (μ := nInf) (f := fun _ => Function.uncurry M.ω q0)
        (g := fun x => M.ω x y) (integrable_const _) (hωint y hy)
        (hconv.ae_mem.mono fun x hx => isMinOn_iff.1 hmin (x, y) ⟨hx, hy⟩)
      simpa [hR0, limitMass, mul_comm] using this
    exact div_pos (div_pos (lt_of_lt_of_le (mul_pos hm0 hR0pos) h1) hk₂) (hD y hy)
  refine ⟨hL0c, hpress_lim, hR0pos, hRcap, fun y hy => ⟨hL0pos y hy, hL0le y hy⟩, hle0,
    fun x₀ hx₀ => ?_⟩
  have hF0 : F x₀ = 0 := by
    refine le_antisymm (hle0 x₀ hx₀.1) ?_
    rcases eq_or_ne xs x₀ with h | h
    · rw [← h, hFxs]
    · linarith [hx₀.2 xs hxs h]
  exact ⟨hF0, hdirac x₀ fun x hx hne => by linarith [hx₀.2 x hx hne]⟩

/-- **Concentration on a single trait under innate immune pressure (Theorem 4.1).** Assume the
standing hypotheses (`r, d, μ, ν` continuous and positive on `[0, 1]`, `Ψ, ω` continuous and
positive on `[0, 1]²`, `k₁, k₂ > 0`), an innate pressure kernel `Ψ(x, y) = ψ(y)`, and that for
all `0 < ρ ≤ ρ⋆` and `0 < φ ≤ φ̄` the fitness `x ↦ r(x) - d(x) ρ - μ(x) φ` has a strict
maximizer on `[0, 1]`. Let `(n, ℓ, p)` be a classical solution with `n(0, ·) > 0`,
`ℓ(0, ·) ≥ 0` and `p(0, ·) > 0` on `[0, 1]`, and suppose `n(t, ·)` converges weakly to a finite
measure `n^∞` carried by `[0, 1]`. Write `ρ^∞ = n^∞(ℝ)`, `ℓ^∞ = effectorLimit M n^∞` and
`φ^∞ = ∫₀¹ ψ ℓ^∞`. Then:

1. for every `y ∈ [0, 1]`, `p(t, y) → (1/k₂) ∫ ω(x, y) dn^∞(x)` and `ℓ(t, y) → ℓ^∞(y)`;
2. the pressure `∫₀¹ ψ(y) ℓ(t, y) dy` tends to `φ^∞`;
3. `n^∞ = ρ^∞ δ_{x^∞}` with `ρ^∞ > 0`, where `x^∞` is the strict maximizer of
   `x ↦ r(x) - d(x) ρ^∞ - μ(x) φ^∞` on `[0, 1]`;
4. `ρ^∞ = max_{x ∈ [0, 1]} (r(x) - μ(x) φ^∞) / d(x)` and
   `φ^∞ = (ρ^∞ / k₂) ∫₀¹ ψ(y) ω(x^∞, y) / (ν(y) ρ^∞ + k₁) dy`;
5. `ρ^∞ ≥ (r(x) - μ(x) φ̄) / d(x)` for every `x ∈ [0, 1]`, that is,
   `ρ^∞ ≥ max_x (r(x) - μ(x) φ̄) / d(x)`; in particular
   `ρ^∞ ≥ min_x (r(x) - μ(x) φ̄) / d(x)`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.3, Lemma 1, assumption (4.15),
Theorem 4.1 with (4.16) and (4.17), Remark 4.2 with (4.12). -/
theorem innate_concentration {M : Model} (hM : M.Hypotheses) {ψ : ℝ → ℝ}
    (hψ : ∀ x y, M.Ψ x y = ψ y) (hfit : HasUniqueFittestTrait M ψ) {n ℓ p : ℝ → ℝ → ℝ}
    (hs : IsSolution M n ℓ p) (hn₀ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < n 0 x)
    (hℓ₀ : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ 0 y) (hp₀ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < p 0 y)
    {nInf : Measure ℝ} (hconv : TendstoWeakly n nInf) :
    (∀ y ∈ Icc (0 : ℝ) 1, Tendsto (fun t => p t y) atTop (𝓝 (naiveLimit M nInf y)) ∧
      Tendsto (fun t => ℓ t y) atTop (𝓝 (effectorLimit M nInf y))) ∧
    Tendsto (fun t => ∫ y in (0 : ℝ)..1, ψ y * ℓ t y) atTop
      (𝓝 (∫ y in (0 : ℝ)..1, ψ y * effectorLimit M nInf y)) ∧
    ∃ x₀, nInf = nInf univ • Measure.dirac x₀ ∧ 0 < limitMass nInf ∧
      IsStrictArgmax
        (fitness M (limitMass nInf) (∫ y in (0 : ℝ)..1, ψ y * effectorLimit M nInf y)) x₀ ∧
      IsGreatest ((fun x => (M.r x - M.μ x * ∫ y in (0 : ℝ)..1, ψ y * effectorLimit M nInf y) /
        M.d x) '' Icc 0 1) (limitMass nInf) ∧
      ∫ y in (0 : ℝ)..1, ψ y * effectorLimit M nInf y =
        limitMass nInf / M.k₂ *
          ∫ y in (0 : ℝ)..1, ψ y * M.ω x₀ y / (M.ν y * limitMass nInf + M.k₁) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, (M.r x - M.μ x * pressureBound M ψ) / M.d x ≤ limitMass nInf := by
  obtain ⟨hL0c, hpress, hR0pos, hRcap, hL0b, hle0, hmax⟩ := core hM hs hn₀ hℓ₀ hp₀ hconv
  have hpr : ∀ (u : ℝ → ℝ) x, pressure M u x = ∫ y in (0 : ℝ)..1, ψ y * u y := fun u x => by
    simp only [pressure, hψ]
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hψc : ContinuousOn ψ (Icc 0 1) :=
    (hM.continuousOn_Ψ_right hI).congr fun y _ => (hψ 0 y).symm
  have hψpos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < ψ y := fun y hy => hψ 0 y ▸ hM.Ψ_pos 0 hI y hy
  have hφpos : 0 < ∫ y in (0 : ℝ)..1, ψ y * effectorLimit M nInf y :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_of_continuousOn (hψc.mul hL0c))
      (fun y hy => mul_pos (hψpos y (Ioo_subset_Icc_self hy))
        (hL0b y (Ioo_subset_Icc_self hy)).1) zero_lt_one
  have hφle : ∫ y in (0 : ℝ)..1, ψ y * effectorLimit M nInf y ≤ pressureBound M ψ :=
    intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_of_continuousOn (hψc.mul hL0c))
      (intervalIntegrable_of_continuousOn
        (hψc.mul ((hM.continuousOn_stimulationMax.mul continuousOn_const).div_const _)))
      (fun y hy => mul_le_mul_of_nonneg_left (hL0b y hy).2 (hψpos y hy).le)
  obtain ⟨x₀, hx₀⟩ := hfit _ _ hR0pos hRcap hφpos hφle
  have hfun : (fun x => fitness M (limitMass nInf) (pressure M (effectorLimit M nInf) x) x) =
      fitness M (limitMass nInf) (∫ y in (0 : ℝ)..1, ψ y * effectorLimit M nInf y) :=
    funext fun x => by rw [hpr]
  obtain ⟨hF0, hdirac⟩ := hmax x₀ (hfun ▸ hx₀)
  have hint : ∀ y, ∫ x, M.ω x y ∂nInf = limitMass nInf * M.ω x₀ y := fun y => by
    conv_lhs => rw [hdirac]
    rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    rfl
  have hL0eq : ∀ y, effectorLimit M nInf y =
      limitMass nInf / M.k₂ * (M.ω x₀ y / (M.ν y * limitMass nInf + M.k₁)) := fun y => by
    rw [effectorLimit, naiveLimit, hint]; ring
  refine ⟨fun y hy => tendsto_lymphocytes hM hs hℓ₀ hp₀ hconv hy, ?_, x₀, hdirac, hR0pos, hx₀,
    ⟨⟨x₀, hx₀.1, ?_⟩, ?_⟩, ?_, fun x hx => ?_⟩
  · simpa only [hpr] using hpress 0 hI
  · have h := hF0
    simp only [fitness, hpr] at h
    rw [div_eq_iff (hM.d_pos x₀ hx₀.1).ne']
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    have h := hle0 x hx
    simp only [fitness, hpr] at h
    rw [div_le_iff₀ (hM.d_pos x hx)]
    linarith
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ => by rw [hL0eq y]; ring
  · have h := hle0 x hx
    simp only [fitness, hpr] at h
    rw [div_le_iff₀ (hM.d_pos x hx)]
    nlinarith [mul_le_mul_of_nonneg_left hφle (hM.μ_pos x hx).le]

/-- **Concentration on a single trait under adaptive immune pressure (Theorem 4.2).** Assume
the standing hypotheses (`r, d, μ, ν` continuous and positive on `[0, 1]`, `Ψ, ω` continuous
and positive on `[0, 1]²`, `k₁, k₂ > 0`), and that for all `0 < ρ ≤ ρ⋆` and every `ℓ`
continuous on `[0, 1]` with `0 ≤ ℓ ≤ ℓ̄` there, the fitness
`x ↦ r(x) - d(x) ρ - μ(x) ∫₀¹ Ψ(x, y) ℓ(y) dy` has a strict maximizer on `[0, 1]`. Let
`(n, ℓ, p)` be a classical solution with `n(0, ·) > 0`, `ℓ(0, ·) ≥ 0` and `p(0, ·) > 0` on
`[0, 1]`, and suppose `n(t, ·)` converges weakly to a finite measure `n^∞` carried by
`[0, 1]`. Write `ρ^∞ = n^∞(ℝ)` and `ℓ^∞ = effectorLimit M n^∞`. Then:

1. for every `y ∈ [0, 1]`, `p(t, y) → (1/k₂) ∫ ω(x, y) dn^∞(x)` and `ℓ(t, y) → ℓ^∞(y)`;
2. `ℓ^∞` is continuous on `[0, 1]`;
3. `n^∞ = ρ^∞ δ_{x^∞}` with `ρ^∞ > 0`, where `x^∞` is the strict maximizer of
   `x ↦ r(x) - d(x) ρ^∞ - μ(x) ∫₀¹ Ψ(x, y) ℓ^∞(y) dy` on `[0, 1]`;
4. `ρ^∞ = max_{x ∈ [0, 1]} (r(x) - μ(x) ∫₀¹ Ψ(x, y) ℓ^∞(y) dy) / d(x)` and
   `ℓ^∞(y) = (ρ^∞ / k₂) ω(x^∞, y) / (ν(y) ρ^∞ + k₁)` for every `y ∈ [0, 1]`.

Source: Z. Kaid, C. Pouchol and J. Clairambault, *A phenotype-structured model for the
tumour-immune response*, arXiv:2301.05473v3 (2023), Section 4.1.4, assumption (4.18) and
Theorem 4.2. -/
theorem adaptive_concentration {M : Model} (hM : M.Hypotheses)
    (hfit : HasUniqueFittestTraitAdaptive M) {n ℓ p : ℝ → ℝ → ℝ} (hs : IsSolution M n ℓ p)
    (hn₀ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < n 0 x) (hℓ₀ : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ 0 y)
    (hp₀ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < p 0 y) {nInf : Measure ℝ} (hconv : TendstoWeakly n nInf) :
    (∀ y ∈ Icc (0 : ℝ) 1, Tendsto (fun t => p t y) atTop (𝓝 (naiveLimit M nInf y)) ∧
      Tendsto (fun t => ℓ t y) atTop (𝓝 (effectorLimit M nInf y))) ∧
    ContinuousOn (effectorLimit M nInf) (Icc 0 1) ∧
    ∃ x₀, nInf = nInf univ • Measure.dirac x₀ ∧ 0 < limitMass nInf ∧
      IsStrictArgmax
        (fun x => fitness M (limitMass nInf) (pressure M (effectorLimit M nInf) x) x) x₀ ∧
      IsGreatest ((fun x => (M.r x - M.μ x * pressure M (effectorLimit M nInf) x) / M.d x) ''
        Icc 0 1) (limitMass nInf) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, effectorLimit M nInf y =
        limitMass nInf / M.k₂ * (M.ω x₀ y / (M.ν y * limitMass nInf + M.k₁)) := by
  obtain ⟨hL0c, -, hR0pos, hRcap, hL0b, hle0, hmax⟩ := core hM hs hn₀ hℓ₀ hp₀ hconv
  obtain ⟨x₀, hx₀⟩ := hfit _ hR0pos hRcap _ hL0c fun y hy => ⟨(hL0b y hy).1.le, (hL0b y hy).2⟩
  obtain ⟨hF0, hdirac⟩ := hmax x₀ hx₀
  have hint : ∀ y, ∫ x, M.ω x y ∂nInf = limitMass nInf * M.ω x₀ y := fun y => by
    conv_lhs => rw [hdirac]
    rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    rfl
  refine ⟨fun y hy => tendsto_lymphocytes hM hs hℓ₀ hp₀ hconv hy, hL0c, x₀, hdirac, hR0pos, hx₀,
    ⟨⟨x₀, hx₀.1, ?_⟩, ?_⟩, fun y _ => ?_⟩
  · have h := hF0
    simp only [fitness] at h
    rw [div_eq_iff (hM.d_pos x₀ hx₀.1).ne']
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    have h := hle0 x hx
    simp only [fitness] at h
    rw [div_le_iff₀ (hM.d_pos x hx)]
    linarith
  · rw [effectorLimit, naiveLimit, hint]; ring

end Domains.Biology.CancerGenomics.PhenotypeStructuredTumourImmune
