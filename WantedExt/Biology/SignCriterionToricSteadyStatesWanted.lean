/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ToricSteadyStates
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Domains.Biology.Dynamics.ElementaryModes
public import Mathlib.Basic.Sign.Defs

/-!
# Sign criterion for multistationarity of networks with toric steady states
-/

@[expose] public section

namespace WantedExt.Biology.SignCriterionToricSteadyStatesWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.ToricSteadyStatesWanted

/-- Complex-pair rates obtained by summing the rates of the network's reactions with those
endpoints; absent reactions have rate zero. -/
noncomputable def complexPairRates {s r m : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (y : Fin m → Fin s → ℕ) (k : Fin r → ℝ) : Fin m → Fin m → ℝ := by
  classical
  exact fun c c' => ∑ j, if G.src j = y c ∧ G.prod j = y c' then k j else 0

/-- The stoichiometric matrix, with reaction displacement vectors as columns. -/
def stoichiometricMatrix {s r : ℕ} (G : ReactionNetwork (Fin s) (Fin r)) :
    Matrix (Fin s) (Fin r) ℝ :=
  fun i j => (G.prod j i : ℝ) - G.src j i

/-- Positive rates `k` and two distinct positive steady states `x₁ ≠ x₂` of the mass-action
system with rates `k`, with `x₁ - x₂ ∈ ker Zᵀ`. -/
def IsMultistationarityWitness {s r q : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (Z : Matrix (Fin s) (Fin q) ℤ) (k : Fin r → ℝ) (x₁ x₂ : Fin s → ℝ) : Prop :=
  (∀ j, 0 < k j) ∧ (∀ i, 0 < x₁ i) ∧ (∀ i, 0 < x₂ i) ∧ x₁ ≠ x₂ ∧
    G.massActionField k x₁ = 0 ∧ G.massActionField k x₂ = 0 ∧
    x₁ - x₂ ∈ (Matrix.mulVecLin (fun j i => (Z i j : ℝ))).ker

/-- Nonzero vectors in `im Aᵀ` and `ker Zᵀ` with equal coordinate signs, including zeros. -/
def IsSignWitness {s w q : ℕ} (A : Matrix (Fin w) (Fin s) ℤ)
    (Z : Matrix (Fin s) (Fin q) ℤ) (α σ : Fin s → ℝ) : Prop :=
  α ≠ 0 ∧ σ ≠ 0 ∧ α ∈ (Matrix.mulVecLin (fun i j => (A j i : ℝ))).range ∧
    σ ∈ (Matrix.mulVecLin (fun j i => (Z i j : ℝ))).ker ∧
    ∀ i, SignType.sign (α i) = SignType.sign (σ i)

/-- The first concentration vector: `x₁ᵢ = σᵢ / (e^{αᵢ} - 1)` where `αᵢ ≠ 0`, and `x₁ᵢ = aᵢ`
where `αᵢ = 0`. -/
noncomputable def firstState {s : ℕ} (α σ a : Fin s → ℝ) : Fin s → ℝ :=
  fun i => if α i = 0 then a i else σ i / (Real.exp (α i) - 1)

/-- **Sign criterion for multistationarity with toric steady states.** For a finite mass-action
network, a single partition of its complexes satisfies Condition 3.1 for every positive rate
vector. The integer matrix `A` has independent rows and kernel spanned by the within-block
complex differences, as in the monomial parametrization theorem. Let `Z` be any integer matrix
with a positive number of columns, as required in the source. If the nonnegative flux cone is
not contained in any coordinate hyperplane, some positive rates have two distinct positive
steady states compatible with `ker Zᵀ` exactly when `im Aᵀ` and `ker Zᵀ` contain nonzero vectors
with identical coordinate signs. Zero coordinates are allowed.

For every matrix `M` generating the flux cone by nonnegative combinations, a nonnegative `λ`
with strictly positive `Mλ` exists. Every sign witness and every such `λ` give the explicit
states `x₁ = firstState α σ a`, `x₂ᵢ = x₁ᵢ exp αᵢ`, and rates
`kⱼ = (Mλ)ⱼ / ∏ᵢ x₁ᵢ ^ (G.src j i)`. Values of `a` at zero coordinates of `α` are arbitrary
positive numbers; there `x₁ᵢ = x₂ᵢ = aᵢ`. These formulas give `x₂ - x₁ = σ`. Conversely,
every multistationarity witness has this representation with `α = log x₂ - log x₁`,
`σ = x₂ - x₁`, and suitable nonnegative flux coefficients.

Source: M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi,
"Chemical Reaction Systems with Toric Steady States", Bulletin of Mathematical Biology
74 (2012), 1027–1065, doi:10.1007/s11538-011-9685-x; arXiv:1102.1590,
Section 5, Proposition 5.2 and Theorem 5.5, equations (5.8)–(5.11). -/
theorem_wanted exists_multistationarity_iff_sign_witness
    {s r m d w q : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (y : Fin m → Fin s → ℕ) (hy : Function.Injective y)
    (hcomplexes : Set.range y = G.complexes) (part : Fin m → Fin d)
    (h31 : ∀ k : Fin r → ℝ, (∀ j, 0 < k j) →
      ∃ b : Module.Basis (Fin d) ℝ (LinearMap.ker (sigmaMap y (complexPairRates G y k))),
        Condition31 y (complexPairRates G y k) b part)
    (A : Matrix (Fin w) (Fin s) ℤ)
    (hA : LinearIndependent ℝ fun j i => (A j i : ℝ))
    (hker : ∀ v : Fin s → ℝ, (∀ j, ∑ i, (A j i : ℝ) * v i = 0) ↔
      v ∈ Submodule.span ℝ {u | ∃ c c', part c = part c' ∧
        u = fun i => (y c' i : ℝ) - y c i})
    (Z : Matrix (Fin s) (Fin q) ℤ) (hq : 0 < q)
    (hflux : ∀ j : Fin r, ∃ v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ,
      v j ≠ 0) :
    ((∃ k x₁ x₂, IsMultistationarityWitness G Z k x₁ x₂) ↔
      ∃ α σ, IsSignWitness A Z α σ) ∧
    ∀ (ℓ : ℕ) (M : Matrix (Fin r) (Fin ℓ) ℝ),
      (∀ v : Fin r → ℝ, v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ ↔
        ∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ M.mulVec lam = v) →
      (∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 < M.mulVec lam j)) ∧
      (∀ α σ : Fin s → ℝ, IsSignWitness A Z α σ →
        ∀ a : Fin s → ℝ, (∀ i, α i = 0 → 0 < a i) →
        ∀ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) → (∀ j, 0 < M.mulVec lam j) →
          let x₁ := firstState α σ a
          let x₂ := fun i => x₁ i * Real.exp (α i)
          let k := fun j => M.mulVec lam j / (∏ i, x₁ i ^ G.src j i)
          IsMultistationarityWitness G Z k x₁ x₂ ∧ x₂ - x₁ = σ ∧
            ∀ i, α i = 0 → x₁ i = a i ∧ x₂ i = a i) ∧
      (∀ (k : Fin r → ℝ) (x₁ x₂ : Fin s → ℝ),
        IsMultistationarityWitness G Z k x₁ x₂ →
          let α := fun i => Real.log (x₂ i) - Real.log (x₁ i)
          let σ := x₂ - x₁
          IsSignWitness A Z α σ ∧
            ∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 < M.mulVec lam j) ∧
              x₁ = firstState α σ x₁ ∧
              x₂ = (fun i => x₁ i * Real.exp (α i)) ∧
              k = (fun j => M.mulVec lam j / (∏ i, x₁ i ^ G.src j i)))

end WantedExt.Biology.SignCriterionToricSteadyStatesWanted
