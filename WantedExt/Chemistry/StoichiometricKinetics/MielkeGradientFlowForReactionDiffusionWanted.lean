/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ComplexDetailedBalance
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Mielke's gradient-flow structure for detailed-balanced reaction–diffusion systems

On a bounded smooth domain `Ω ⊆ ℝ^d`, the mass-action reaction–diffusion system
`∂_t c_i = δ_i Δ c_i - ∑_r κ_r (a_r - b_r) (α^r_i - β^r_i)` with no-flux boundary conditions,
where `a_r = c^{α^r} / (c*)^{α^r}`, `b_r = c^{β^r} / (c*)^{β^r}` and `c*` is a detailed-balance
equilibrium with `κ_r = k^r_+ (c*)^{α^r} = k^r_- (c*)^{β^r}`, is the gradient flow
`∂_t c = -𝕂(c) DE(c)` of the relative Boltzmann entropy
`E(c) = ∫_Ω ∑_i c*_i λ_B(c_i / c*_i)`, `λ_B(z) = z ln z - z + 1`, for the Onsager operator
`𝕂(c) ξ = -div(M(c) ∇ξ) + H(c) ξ`, `M(c) = diag(δ_i c_i)`,
`H(c) = ∑_r κ_r Λ(a_r, b_r) (α^r - β^r) ⊗ (α^r - β^r)`, with `Λ` the logarithmic mean.
`𝕂(c)` is symmetric and positive semidefinite, and the entropy dissipates.

Conventions: `Ω ⊆ EuclideanSpace ℝ (Fin d)` is a bounded domain (open, connected) whose
boundary is smooth, given by local smooth defining functions with nonvanishing gradient, and
`ν` is its outer unit normal. Species are indexed by `Fin m`, reactions by `Fin R`; the
monomial `c^y` is `Domains.Biology.Dynamics.ComplexDetailedBalance.monomial`. Fields on `Ω` are
required to be `C²` on an open neighborhood of `closure Ω` and positive on `closure Ω`.
Symmetry of `𝕂(c)` is stated on `C²` fields satisfying the no-flux condition
`ν · M(c) ∇ξ = 0` on `∂Ω`. Divergence and Laplacian use the standard orthonormal basis.

Sources: A. Mielke, *A gradient structure for reaction–diffusion systems and for
energy-drift-diffusion systems*, Nonlinearity 24 (2011), no. 4, 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016.
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open MeasureTheory Domains.Biology.Dynamics.ComplexDetailedBalance
open scoped Topology

/-- The divergence `div F (x) = ∑_k ⟨e_k, DF(x) e_k⟩` of a vector field on `ℝ^d`.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
noncomputable def mielkeDiv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ)) (fderiv ℝ F x (EuclideanSpace.single k 1))

/-- `Ω` is a bounded domain with smooth boundary and outer unit normal `ν`: `Ω` is open,
bounded and connected, and near every boundary point `x₀` there are a neighborhood `U` and a
smooth `φ` with `Ω ∩ U = {φ < 0} ∩ U`, `∇φ ≠ 0` on `U ∩ ∂Ω`, and `ν = ∇φ / ‖∇φ‖` there.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
def IsMielkeSmoothDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∀ x₀ ∈ frontier Ω, ∃ U ∈ 𝓝 x₀, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x ∈ U, (x ∈ Ω ↔ φ x < 0)) ∧
      ∀ x ∈ U ∩ frontier Ω, gradient φ x ≠ 0 ∧ ν x = ‖gradient φ x‖⁻¹ • gradient φ x

/-- The standing chemistry hypotheses: every reaction `α^r ⇌ β^r` has `α^r ≠ β^r` and rate
constants `k^r_± > 0`, the diffusion coefficients `δ_i` are positive, and `c* > 0` satisfies
detailed balance `k^r_+ (c*)^{α^r} = k^r_- (c*)^{β^r}` for every `r`.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
def MielkeDetailedBalance {m R : ℕ} (α β : Fin R → Fin m → ℕ) (kp km : Fin R → ℝ)
    (δ cstar : Fin m → ℝ) : Prop :=
  (∀ r, α r ≠ β r) ∧ (∀ r, 0 < kp r ∧ 0 < km r) ∧ (∀ i, 0 < δ i) ∧ (∀ i, 0 < cstar i) ∧
    ∀ r, kp r * monomial cstar (α r) = km r * monomial cstar (β r)

/-- The equilibrium reaction flux `κ_r = k^r_+ (c*)^{α^r}`.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
noncomputable def mielkeKappa {m R : ℕ} (α : Fin R → Fin m → ℕ) (kp : Fin R → ℝ)
    (cstar : Fin m → ℝ) (r : Fin R) : ℝ :=
  kp r * monomial cstar (α r)

/-- The normalized monomial `c^y / (c*)^y`.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
noncomputable def mielkeRatio {m : ℕ} (cstar : Fin m → ℝ) (y : Fin m → ℕ) (c : Fin m → ℝ) :
    ℝ :=
  monomial c y / monomial cstar y

/-- The logarithmic mean `Λ(a, b) = (a - b) / (ln a - ln b)` for `a ≠ b`, `Λ(a, a) = a`.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
noncomputable def mielkeLogMean (a b : ℝ) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

/-- The Boltzmann function `λ_B(z) = z ln z - z + 1`.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
noncomputable def mielkeLambdaB (z : ℝ) : ℝ :=
  z * Real.log z - z + 1

/-- The relative entropy `E(c) = ∫_Ω ∑_i c*_i λ_B(c_i / c*_i) dx`.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
noncomputable def mielkeEntropy {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (cstar : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : ℝ :=
  ∫ x in Ω, ∑ i, cstar i * mielkeLambdaB (c x i / cstar i)

/-- The entropy derivative `DE(c) = (ln(c_i / c*_i))_i`.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
noncomputable def mielkeDE {d m : ℕ} (cstar : Fin m → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : EuclideanSpace ℝ (Fin d) → Fin m → ℝ :=
  fun x i ↦ Real.log (c x i / cstar i)

/-- The reaction part of the Onsager operator at a concentration vector `c`:
`H(c) ξ = ∑_r κ_r Λ(a_r, b_r) ((α^r - β^r) · ξ) (α^r - β^r)`.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
noncomputable def mielkeH {m R : ℕ} (α β : Fin R → Fin m → ℕ) (kp : Fin R → ℝ)
    (cstar c ξ : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ ∑ r, mielkeKappa α kp cstar r *
    mielkeLogMean (mielkeRatio cstar (α r) c) (mielkeRatio cstar (β r) c) *
      ((α r i : ℝ) - (β r i : ℝ)) * ∑ j, ((α r j : ℝ) - (β r j : ℝ)) * ξ j

/-- The Onsager operator `(𝕂(c) ξ)_i = -div(δ_i c_i ∇ξ_i) + (H(c) ξ)_i`.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
noncomputable def mielkeOnsager {d m R : ℕ} (α β : Fin R → Fin m → ℕ) (kp : Fin R → ℝ)
    (δ cstar : Fin m → ℝ) (c ξ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  fun i ↦ -mielkeDiv (fun y ↦ (δ i * c y i) • gradient (fun z ↦ ξ z i) y) x +
    mielkeH α β kp cstar (c x) (ξ x) i

/-- The right-hand side `δ_i Δ c_i - ∑_r κ_r (a_r - b_r) (α^r_i - β^r_i)` of the
reaction–diffusion system.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
noncomputable def mielkeRDField {d m R : ℕ} (α β : Fin R → Fin m → ℕ) (kp : Fin R → ℝ)
    (δ cstar : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  fun i ↦ δ i * mielkeDiv (gradient fun z ↦ c z i) x -
    ∑ r, mielkeKappa α kp cstar r *
      (mielkeRatio cstar (α r) (c x) - mielkeRatio cstar (β r) (c x)) *
        ((α r i : ℝ) - (β r i : ℝ))

/-- The entropy dissipation
`∫_Ω ∑_i δ_i c_i |∇ ln c_i|² + ∫_Ω ∑_r κ_r (a_r - b_r) ln(a_r / b_r)`.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
noncomputable def mielkeDissipation {d m R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (α β : Fin R → Fin m → ℕ) (kp : Fin R → ℝ) (δ cstar : Fin m → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : ℝ :=
  (∫ x in Ω, ∑ i, δ i * c x i * ‖gradient (fun z ↦ Real.log (c z i)) x‖ ^ 2) +
    ∫ x in Ω, ∑ r, mielkeKappa α kp cstar r *
      (mielkeRatio cstar (α r) (c x) - mielkeRatio cstar (β r) (c x)) *
        Real.log (mielkeRatio cstar (α r) (c x) / mielkeRatio cstar (β r) (c x))

/-- An admissible concentration profile: `C²` on an open neighborhood of `closure Ω` and
componentwise positive on `closure Ω`.

Sources: A. Mielke, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
def MielkeAdmissible {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : Prop :=
  (∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 c U) ∧ ∀ x ∈ closure Ω, ∀ i, 0 < c x i

/-- Mielke, symmetry and positivity: for an admissible profile `c` and fields `ξ, η` that are
`C²` near `closure Ω` and satisfy the no-flux condition `ν · δ_i c_i ∇ξ_i = 0` on `∂Ω`,
`⟨η, 𝕂(c) ξ⟩_{L²(Ω)^m} = ⟨ξ, 𝕂(c) η⟩_{L²(Ω)^m}` and `⟨ξ, 𝕂(c) ξ⟩_{L²(Ω)^m} ≥ 0`.

Sources: A. Mielke, *A gradient structure for reaction–diffusion systems and for
energy-drift-diffusion systems*, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
public theorem_wanted mielke_onsager_symmetric_posSemidef {d m R : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β : Fin R → Fin m → ℕ) (kp km : Fin R → ℝ) (δ cstar : Fin m → ℝ) :
    IsMielkeSmoothDomain Ω ν → MielkeDetailedBalance α β kp km δ cstar →
      ∀ c ξ η : EuclideanSpace ℝ (Fin d) → Fin m → ℝ, MielkeAdmissible Ω c →
        (∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ξ U ∧ ContDiffOn ℝ 2 η U) →
        (∀ x ∈ frontier Ω, ∀ i,
          inner ℝ (ν x) ((δ i * c x i) • gradient (fun z ↦ ξ z i) x) = 0 ∧
            inner ℝ (ν x) ((δ i * c x i) • gradient (fun z ↦ η z i) x) = 0) →
          (∫ x in Ω, ∑ i, η x i * mielkeOnsager α β kp δ cstar c ξ x i) =
              ∫ x in Ω, ∑ i, ξ x i * mielkeOnsager α β kp δ cstar c η x i ∧
            0 ≤ ∫ x in Ω, ∑ i, ξ x i * mielkeOnsager α β kp δ cstar c ξ x i

/-- Mielke, gradient structure: for an admissible profile `c`, the reaction–diffusion
right-hand side equals `-𝕂(c) DE(c)` at every point of `Ω`, and on `∂Ω` the flux
`ν · M(c) ∇DE(c)` equals `(δ_i ν · ∇c_i)_i`, so the no-flux condition of `𝕂(c)` applied to
`DE(c)` is exactly the Neumann condition `ν · ∇c_i = 0`. Hence the system with no-flux
boundary conditions is `∂_t c = -𝕂(c) DE(c)`.

Sources: A. Mielke, *A gradient structure for reaction–diffusion systems and for
energy-drift-diffusion systems*, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
public theorem_wanted mielke_rd_eq_neg_onsager_entropy_derivative {d m R : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β : Fin R → Fin m → ℕ) (kp km : Fin R → ℝ) (δ cstar : Fin m → ℝ) :
    IsMielkeSmoothDomain Ω ν → MielkeDetailedBalance α β kp km δ cstar →
      ∀ c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ, MielkeAdmissible Ω c →
        (∀ x ∈ Ω, mielkeRDField α β kp δ cstar c x =
          -mielkeOnsager α β kp δ cstar c (mielkeDE cstar c) x) ∧
        ∀ x ∈ frontier Ω, ∀ i,
          inner ℝ (ν x) ((δ i * c x i) • gradient (fun z ↦ mielkeDE cstar c z i) x) =
            δ i * inner ℝ (ν x) (gradient (fun z ↦ c z i) x)

/-- Mielke, entropy dissipation: along every classical positive solution `c(t, x)` on a time
interval `(t₀, t₁)` (jointly `C²` on `(t₀, t₁) × U` with `U` an open neighborhood of
`closure Ω`, positive on `(t₀, t₁) × closure Ω`, solving the system in `Ω` with
`ν · ∇c_i = 0` on `∂Ω`), the entropy `E(c(t))` is differentiable with derivative minus the
dissipation, and the dissipation is nonnegative.

Sources: A. Mielke, *A gradient structure for reaction–diffusion systems and for
energy-drift-diffusion systems*, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
public theorem_wanted mielke_entropy_dissipation {d m R : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β : Fin R → Fin m → ℕ) (kp km : Fin R → ℝ) (δ cstar : Fin m → ℝ) :
    IsMielkeSmoothDomain Ω ν → MielkeDetailedBalance α β kp km δ cstar →
      ∀ (c : ℝ → EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (t₀ t₁ : ℝ),
        (∃ U, IsOpen U ∧ closure Ω ⊆ U ∧
          ContDiffOn ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ c p.1 p.2)
            (Set.Ioo t₀ t₁ ×ˢ U)) →
        (∀ t ∈ Set.Ioo t₀ t₁, ∀ x ∈ closure Ω, ∀ i, 0 < c t x i) →
        (∀ t ∈ Set.Ioo t₀ t₁, ∀ x ∈ Ω,
          HasDerivAt (fun τ ↦ c τ x) (mielkeRDField α β kp δ cstar (c t) x) t) →
        (∀ t ∈ Set.Ioo t₀ t₁, ∀ x ∈ frontier Ω, ∀ i,
          inner ℝ (ν x) (gradient (fun z ↦ c t z i) x) = 0) →
          ∀ t ∈ Set.Ioo t₀ t₁,
            HasDerivAt (fun τ ↦ mielkeEntropy Ω cstar (c τ))
                (-mielkeDissipation Ω α β kp δ cstar (c t)) t ∧
              0 ≤ mielkeDissipation Ω α β kp δ cstar (c t)

/-- Mielke, equality case: for an admissible profile `c`, the dissipation vanishes iff `c` is
spatially constant on `Ω` and every reaction is in equilibrium, `a_r = b_r` on `Ω`.

Sources: A. Mielke, *A gradient structure for reaction–diffusion systems and for
energy-drift-diffusion systems*, Nonlinearity 24 (2011), 1329–1346,
https://doi.org/10.1088/0951-7715/24/4/016. -/
public theorem_wanted mielke_dissipation_eq_zero_iff {d m R : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α β : Fin R → Fin m → ℕ) (kp km : Fin R → ℝ) (δ cstar : Fin m → ℝ) :
    IsMielkeSmoothDomain Ω ν → MielkeDetailedBalance α β kp km δ cstar →
      ∀ c : EuclideanSpace ℝ (Fin d) → Fin m → ℝ, MielkeAdmissible Ω c →
        (mielkeDissipation Ω α β kp δ cstar c = 0 ↔
          (∀ x ∈ Ω, ∀ y ∈ Ω, c x = c y) ∧
            ∀ x ∈ Ω, ∀ r, mielkeRatio cstar (α r) (c x) = mielkeRatio cstar (β r) (c x))

end WantedExt.Chemistry.StoichiometricKinetics
