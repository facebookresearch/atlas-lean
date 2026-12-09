/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.SignalStrengthening
public import WantedExt.Economics.SignalStrengtheningWanted
public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace MathlibExt.Economics.StrongBlackwellDominanceWanted

noncomputable def optimalDecisionValue {Ω E : Type*} [Fintype Ω] [Fintype E]
    (w : Ω → E → ℝ) (actions : Set (Ω → ℝ)) : EReal :=
  ⨆ d : E → actions, ((∑ e, ∑ ω, w ω e * (d e).val ω : ℝ) : EReal)

def IsExtension {Ω T₁ T₂ T₃ : Type*} [Fintype Ω] [Fintype T₁]
    [Fintype T₂] [Fintype T₃] (Q : Ω → T₁ → T₂ → ℝ)
    (Q' : Ω → T₁ → T₂ → T₃ → ℝ) : Prop :=
  (∀ ω t₁ t₂ t₃, 0 ≤ Q' ω t₁ t₂ t₃) ∧
    (∑ ω, ∑ t₁, ∑ t₂, ∑ t₃, Q' ω t₁ t₂ t₃) = 1 ∧
    ∀ ω t₁ t₂, (∑ t₃, Q' ω t₁ t₂ t₃) = Q ω t₁ t₂

def StrongBlackwellDominates {Ω T₁ T₂ : Type*} [Fintype Ω] [Fintype T₁]
    [Fintype T₂] (Q : Ω → T₁ → T₂ → ℝ) : Prop :=
  ∀ (T₃ : Type) (_ : Fintype T₃) (_ : Nonempty T₃)
    (Q' : Ω → T₁ → T₂ → T₃ → ℝ), IsExtension Q Q' →
    ∀ actions : Set (Ω → ℝ), actions.Nonempty →
      optimalDecisionValue (fun ω (e : T₂ × T₃) => ∑ t₁, Q' ω t₁ e.1 e.2) actions ≤
        optimalDecisionValue (fun ω (e : T₁ × T₃) => ∑ t₂, Q' ω e.1 t₂ e.2) actions

/-- **Strong Blackwell dominance in type spaces** (Brooks–Frankel–Kamenica,
*Comparisons of signals*, American Economic Review 114(9) (2024), 2981–3006,
Section V, p. 2996, the analog of Theorem 1;
https://doi.org/10.1257/aer.20230430).
For finite nonempty state and type spaces, let `Q` be a nonnegative joint law of total
mass one with strictly positive state marginal `μ₀`. Component one strongly Blackwell
dominates component two if and only if, for each `t₁`, either the positive support of
`Q(ω,t₁) = ∑ t₂, Q ω t₁ t₂` contains at most one state or the positive support of
`Q(t₁,t₂) = ∑ ω, Q ω t₁ t₂` contains at most one second-component type.
Extensions are arbitrary finite joint laws preserving every original joint atom.
A decision problem is any nonempty set of real utility vectors on the states; its
optimal value is the supremum in the extended reals of expected utility over all
policies depending only on the observed components. This convention includes
unbounded action sets and problems whose maximum is not attained. Finite extensions
have arbitrary cardinality and need not be independent of the original components. -/
theorem_wanted strongBlackwellDominance_iff_revealOrRefine
    (Ω T₁ T₂ : Type*) [Fintype Ω] [Nonempty Ω]
    [Fintype T₁] [Nonempty T₁] [Fintype T₂] [Nonempty T₂]
    (μ₀ : Ω → ℝ) (Q : Ω → T₁ → T₂ → ℝ)
    (hQ_nonneg : ∀ ω t₁ t₂, 0 ≤ Q ω t₁ t₂)
    (hQ_total : (∑ ω, ∑ t₁, ∑ t₂, Q ω t₁ t₂) = 1)
    (hQ_prior : ∀ ω, (∑ t₁, ∑ t₂, Q ω t₁ t₂) = μ₀ ω)
    (hμ₀_interior : ∀ ω, 0 < μ₀ ω) :
    StrongBlackwellDominates Q ↔
      ∀ t₁ : T₁,
        {ω : Ω | 0 < ∑ t₂, Q ω t₁ t₂}.Subsingleton ∨
          {t₂ : T₂ | 0 < ∑ ω, Q ω t₁ t₂}.Subsingleton

end MathlibExt.Economics.StrongBlackwellDominanceWanted
