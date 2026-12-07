/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Unification.Basic

/-!
# Two-inequality semi-unification

Simple types are `Term Empty`: variables are indexed by natural numbers, a binary node is
an arrow, and there are no constants or quantifiers. One substitution acts on all four input
types, followed by a separate matching substitution on each left-hand type only. The left-uniform
problem supplies the same type on both left-hand sides.

## References

- Andrej Dudenhefner, *The Undecidability of System F Typability and Type Checking for
  Reductionists*, Proceedings of the 36th Annual ACM/IEEE Symposium on Logic in Computer
  Science (LICS), 2021, § IV, Problems 30 and 34.
  https://ps.uni-saarland.de/Publications/documents/Dudenhefner_2021_SystemF.pdf
-/

@[expose] public section

namespace Cslib.Unification

/-- **Two-inequality semi-unification.** Given two pairs $(\sigma_1, \tau_1)$ and
$(\sigma_2, \tau_2)$ of simple types, the instance is solvable if there is a shared substitution
$\varphi$ and a matching substitution $\psi_i$ for each pair, satisfying
$\psi_i(\varphi(\sigma_i)) = \varphi(\tau_i)$ for $i = 1, 2$. Types are built from natural-number
variables by arrows alone. Each substitution maps every variable to a simple type and acts
homomorphically on arrows. The left-uniform restriction uses the same type $\sigma$ for
$\sigma_1$ and $\sigma_2$, i.e. `TwoInequalitySemiUnifiable σ τ₁ σ τ₂`.

See Andrej Dudenhefner, § IV, Problem 30 and, for the left-uniform restriction, Problem 34. -/
def TwoInequalitySemiUnifiable (σ₁ τ₁ σ₂ τ₂ : Term Empty) : Prop :=
  ∃ φ ψ₁ ψ₂ : Subst Empty,
    (σ₁.subst φ).subst ψ₁ = τ₁.subst φ ∧ (σ₂.subst φ).subst ψ₂ = τ₂.subst φ

/-- **Independent matching after a shared substitution.** Two pairs of simple types are
semi-unifiable if and only if some shared substitution $\varphi$ makes each substituted
right-hand type $\varphi(\tau_i)$ an instance of its corresponding left-hand type
$\varphi(\sigma_i)$, with each match witnessed independently by a substitution on simple types. -/
theorem twoInequalitySemiUnifiable_iff {σ₁ τ₁ σ₂ τ₂ : Term Empty} :
    TwoInequalitySemiUnifiable σ₁ τ₁ σ₂ τ₂ ↔
      ∃ φ : Subst Empty, (∃ ψ₁ : Subst Empty, (σ₁.subst φ).subst ψ₁ = τ₁.subst φ) ∧
        (∃ ψ₂ : Subst Empty, (σ₂.subst φ).subst ψ₂ = τ₂.subst φ) := by
  constructor
  · rintro ⟨φ, ψ₁, ψ₂, h₁, h₂⟩
    exact ⟨φ, ⟨ψ₁, h₁⟩, ⟨ψ₂, h₂⟩⟩
  · rintro ⟨φ, ⟨ψ₁, h₁⟩, ⟨ψ₂, h₂⟩⟩
    exact ⟨φ, ψ₁, ψ₂, h₁, h₂⟩

end Cslib.Unification
