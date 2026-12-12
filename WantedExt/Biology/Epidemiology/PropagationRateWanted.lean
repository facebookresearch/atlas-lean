/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Propagation rate of a compartment model with immigration of infectives -/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PropagationRateWanted

open Filter Set
open scoped Topology RealInnerProductSpace

/-- The state space `ℝⁿ × ℝᵐ` of a compartment model with `n` disease-free variables `x` and `m`
disease variables `y`, with the Euclidean norm and inner product. The coordinate
`Sum.inl i` is `xᵢ` and `Sum.inr j` is `yⱼ`.

Source: Guarello, Aguirre and Flores, arXiv:2308.01988v1, Sections 2 and 3.1. -/
abbrev State (n m : ℕ) : Type := EuclideanSpace ℝ (Fin n ⊕ Fin m)

/-- The vector field `X = Π p + (f, g)` of a compartment model with immigration: for a total
immigration rate `inflow` (`Π`), proportions `p` of immigrants entering each compartment, and
right-hand sides `f` of the `n` disease-free variables and `g` of the `m` disease variables,
`xᵢ' = Π pᵢ + fᵢ(x, y)` and `yⱼ' = Π p_{n+j} + gⱼ(x, y)`.

Source: Guarello, Aguirre and Flores, arXiv:2308.01988v1, system (2) in Section 2. -/
noncomputable def immigrationField {n m : ℕ} (inflow : ℝ) (p : Fin n ⊕ Fin m → ℝ)
    (f : State n m → Fin n → ℝ) (g : State n m → Fin m → ℝ) (q : State n m) : State n m :=
  WithLp.toLp 2 fun k => inflow * p k + Sum.elim (f q) (g q) k

/-- The vector `u = (0, …, 0, u₁, …, uₘ)` orthogonal to the disease-free hyperplane `{y = 0}`,
built from the weights `u₁, …, uₘ` on the disease stages. (It is a unit vector when
`∑ uⱼ² = 1`.)

Source: Guarello, Aguirre and Flores, arXiv:2308.01988v1, (7) in Section 3.1. -/
def diseaseDirection {n m : ℕ} (u : Fin m → ℝ) : State n m :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) u)

/-- The propagation rate `X^u(q) = ⟨X(q), u⟩ / ‖X(q)‖` of a vector field `X` in the direction `u`
at the state `q` (Euclidean inner product and norm). At an equilibrium (`X q = 0`), Lean's
convention `x / 0 = 0` gives the value `0`; this is a convention of the formalization.

Source: Guarello, Aguirre and Flores, arXiv:2308.01988v1, (6) and (8) in Section 3.1.

Source claims: "Therefore, (6) will have values in the range [−1, 1]" (Section 3.1, after (6)).
The source is an unrefereed preprint. -/
noncomputable def propagationRate {ι : Type*} [Fintype ι]
    (X : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u q : EuclideanSpace ℝ ι) : ℝ :=
  ⟪X q, u⟫ / ‖X q‖

/-- A curve `γ : ℝ → E` converges to `pStar` strongly fast with respect to the rate `rate` when
`‖γ t - pStar‖ ≤ C e^{r t}` for all `t ≥ 0`, for some constant `C` and some `r < rate`.

Source: Guarello, Aguirre and Flores, arXiv:2308.01988v1, Section 6, which describes the strong
stable manifold geometrically; the source does not define this rate. -/
def ConvergesStrongly {E : Type*} [NormedAddCommGroup E] (γ : ℝ → E) (pStar : E)
    (rate : ℝ) : Prop :=
  ∃ r < rate, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖γ t - pStar‖ ≤ C * Real.exp (r * t)

/-- The half-basin of the equilibrium `pStar` of the autonomous vector field `X` on
`EuclideanSpace ℝ ι`, with leading eigenvalue `rate`, for the coordinate `k` and the sign
condition `P`: the set of initial states `p` whose forward solution `γ` (an integral curve of `X`
on `[0, ∞)` with `γ 0 = p`) converges to `pStar`, does not converge strongly fast (see
`ConvergesStrongly`), and has `P (X (γ t) k)`, i.e. `P` of the time derivative of the `k`-th
coordinate, for all sufficiently large `t`.

Source: Guarello, Aguirre and Flores, arXiv:2308.01988v1, Definition 1 in Section 6. The source
uses the local basin `B(p*) ∩ V` and a fixed large time `τ`, and excludes the strong stable
manifold; this definition uses the whole basin, some `τ`, and excludes the curves that converge
strongly fast. -/
def halfBasin {ι : Type*} [Fintype ι] (X : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (pStar : EuclideanSpace ℝ ι) (rate : ℝ) (k : ι) (P : ℝ → Prop) : Set (EuclideanSpace ℝ ι) :=
  {p | ∃ γ : ℝ → EuclideanSpace ℝ ι,
    IsIntegralCurveOn γ (fun _ => X) (Ici 0) ∧ γ 0 = p ∧ Tendsto γ atTop (𝓝 pStar) ∧
    ¬ ConvergesStrongly γ pStar rate ∧ ∃ τ : ℝ, ∀ t > τ, P (X (γ t) k)}

/-- The half-basin `ℬ₊` of `pStar` (`halfBasin` with the coordinate `k` eventually increasing).

Source: Guarello, Aguirre and Flores, arXiv:2308.01988v1, Definition 1 in Section 6, with the
differences described at `halfBasin`. -/
def halfBasinPos {ι : Type*} [Fintype ι] (X : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (pStar : EuclideanSpace ℝ ι) (rate : ℝ) (k : ι) : Set (EuclideanSpace ℝ ι) :=
  halfBasin X pStar rate k (0 < ·)

/-- The half-basin `ℬ₋` of `pStar` (`halfBasin` with the coordinate `k` eventually decreasing).

Source: Guarello, Aguirre and Flores, arXiv:2308.01988v1, Definition 1 in Section 6, with the
differences described at `halfBasin`. -/
def halfBasinNeg {ι : Type*} [Fintype ι] (X : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (pStar : EuclideanSpace ℝ ι) (rate : ℝ) (k : ι) : Set (EuclideanSpace ℝ ι) :=
  halfBasin X pStar rate k (· < 0)

/-- **Asymptotic propagation rate for compartment models with immigration of infectives.**

The state is `(x, y) ∈ ℝⁿ × ℝᵐ` (`m ≥ 1`) with the Euclidean norm, and the vector field is
`X = Π p + (f, g)`, i.e. `xᵢ' = Π pᵢ + fᵢ(x, y)` and `yⱼ' = Π p_{n+j} + gⱼ(x, y)` where `Π` is the
immigration rate (`inflow`) and `p` the proportions of immigrants entering each compartment; the
source takes `f`, `g` of class `C^r`, `r ≥ 1`, which is assumed here as `C¹`. The source's standing
assumptions on `Π` and `p` (`pₖ ≥ 0`, `∑ pₖ = 1` and `∑ⱼ p_{n+j} > 0`, so that infectives
immigrate) and its assumptions (C1) and (C2) on `f` and `g` (the disease-free hyperplane is
invariant, and the disease-free subsystem has an asymptotically stable equilibrium) are neither
assumed nor needed by this statement, which therefore holds for every `Π`, `p`, `f` and `g` of
class `C¹`.

Let `p*` (`pStar`) be an equilibrium of `X`, and let `A` be the Jacobian of `X` at `p*`. Its
eigenvalues, listed with multiplicity as the roots of the characteristic polynomial over `ℂ`, are
a real `λ₁ < 0` (`lam₁`) together with eigenvalues of real part `< λ₁`, i.e.
`Re λ_d ≤ … ≤ Re λ₂ < λ₁ < 0`; in particular `p*` is hyperbolic and attracting, and `λ₁` is
a simple, real leading eigenvalue. Let `v₁ = (a₁, …, aₙ, b₁, …, bₘ)` be a unit eigenvector of `A`
for `λ₁` with last disease component `bₘ > 0`. Let `u = (0, …, 0, u₁, …, uₘ)` with `uⱼ ≥ 0` and
`∑ uⱼ² = 1`, a unit vector orthogonal to the disease-free hyperplane `{y = 0}`
(`diseaseDirection u`). The conclusion does not need `uⱼ ≥ 0` or `∑ uⱼ² = 1` (the limit is
`±⟨v₁, u⟩` for every `u`, with `+` on `ℬ₊` and `-` on `ℬ₋`); they are kept, named `_hu₀` and
`_hu₁`, because the source and the page assume them of `u`.

Forward solutions are integral curves of `X` on `[0, ∞)`; since `X` is `C¹` they are unique, so
neither the half-basins nor the conclusion depends on the choice of the solution through a point.
`halfBasinPos` and `halfBasinNeg` are the half-basins `ℬ₊` and `ℬ₋` of `p*`: the initial states
whose solution converges to `p*` but not strongly fast, i.e. not along the non-leading
eigendirections (the strong stable manifold; see `ConvergesStrongly`), and whose last disease
variable `yₘ` is eventually increasing, respectively decreasing: there is `τ` such that
`yₘ'(t) > 0`, respectively `< 0`, for all `t > τ`.

Then along the solution `φ_{p₀}` from every `p₀ ∈ ℬ₊`, the propagation rate
`X^u(φ_{p₀}(t)) = ⟨X, u⟩ / ‖X‖` tends to `u₁ b₁ + ⋯ + uₘ bₘ` as `t → ∞`, and along the solution
from every `p₀ ∈ ℬ₋` it tends to `-(u₁ b₁ + ⋯ + uₘ bₘ)`.

Source: S. Guarello, P. Aguirre and I. Flores, "Quantifying the spread of communicable diseases
with immigration of infectious individuals", arXiv:2308.01988v1 (2023),
https://doi.org/10.48550/arXiv.2308.01988: the system (2) and assumption (C3) in Section 2, the
propagation rate (6) and (8) in Section 3.1, and Lemma 1 (which fixes the local basin
`B = B(p*) ∩ V` for a sufficiently small neighbourhood `V` of `p*`), Definition 1 and Theorem 1 in
Section 6. The equation, section and statement numbers are those of arXiv v1. The published
version, S. Guarello, N. González, I. Flores and P. Aguirre, "A geometric approach to the impact
of immigration of people infected with communicable diseases", Mathematical Biosciences 378
(2024), 109320, https://doi.org/10.1016/j.mbs.2024.109320, is not cited by number. The source
defines the half-basins inside the local basin `B` and for a fixed large time `τ`; this statement
uses the whole basin of `p*` and "for some `τ`", which is equivalent since a convergent solution
stays in `V` from some time on and the sign condition does not depend on a time shift. The source
does not describe the strong stable manifold by an exponential rate; `ConvergesStrongly` is that
description in the spectral gap `Re λ₂ < λ₁`. -/
public theorem_wanted asymptotic_propagation_rate
    {n m : ℕ} [NeZero m] (inflow : ℝ) (p : Fin n ⊕ Fin m → ℝ)
    (f : State n m → Fin n → ℝ) (g : State n m → Fin m → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (pStar : State n m) (hpStar : immigrationField inflow p f g pStar = 0)
    (lam₁ : ℝ) (hlam₁ : lam₁ < 0)
    (hspec : ∃ M : Multiset ℂ,
      ((LinearMap.charpoly
        (fderiv ℝ (immigrationField inflow p f g) pStar).toLinearMap).map
          (algebraMap ℝ ℂ)).roots = (lam₁ : ℂ) ::ₘ M ∧ ∀ μ ∈ M, μ.re < lam₁)
    (v₁ : State n m)
    (hv₁ : fderiv ℝ (immigrationField inflow p f g) pStar v₁ = lam₁ • v₁) (hnorm : ‖v₁‖ = 1)
    (hb : 0 < v₁ (Sum.inr ⟨m - 1, Nat.sub_lt (Nat.pos_of_neZero m) Nat.one_pos⟩))
    (u : Fin m → ℝ) (_hu₀ : ∀ j, 0 ≤ u j) (_hu₁ : ∑ j, u j ^ 2 = 1) :
    (∀ p₀ ∈ halfBasinPos (immigrationField inflow p f g) pStar lam₁
        (Sum.inr ⟨m - 1, Nat.sub_lt (Nat.pos_of_neZero m) Nat.one_pos⟩),
      ∀ γ : ℝ → State n m,
        IsIntegralCurveOn γ (fun _ => immigrationField inflow p f g) (Ici 0) → γ 0 = p₀ →
        Tendsto (fun t => propagationRate (immigrationField inflow p f g) (diseaseDirection u)
          (γ t)) atTop (𝓝 (∑ j, u j * v₁ (Sum.inr j)))) ∧
    (∀ p₀ ∈ halfBasinNeg (immigrationField inflow p f g) pStar lam₁
        (Sum.inr ⟨m - 1, Nat.sub_lt (Nat.pos_of_neZero m) Nat.one_pos⟩),
      ∀ γ : ℝ → State n m,
        IsIntegralCurveOn γ (fun _ => immigrationField inflow p f g) (Ici 0) → γ 0 = p₀ →
        Tendsto (fun t => propagationRate (immigrationField inflow p f g) (diseaseDirection u)
          (γ t)) atTop (𝓝 (-∑ j, u j * v₁ (Sum.inr j))))

end WantedExt.Biology.Epidemiology.PropagationRateWanted
