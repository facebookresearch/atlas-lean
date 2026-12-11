/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InducedClassFunction
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Induced class functions: the full specification

The right-coset formula, the class-function property and the normalized average for the
induction of a class function on a subgroup, extended by zero.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InducedClassFunctionSpec

open MathlibExt.GroupTheory.ClassFunctionWanted MathlibExt.GroupTheory.InducedClassFunctionWanted

open scoped Classical in
/-- **Induced class function.** Let `G` be a finite group, `H` a subgroup, `k` an
algebraically closed field of characteristic zero, and `ψ : H → k` a class function.
Extend `ψ` by zero to `φ : G → k` and put `f = ClassFunction.induced H φ`.
For every choice `s` of representatives of the right cosets `σ = H s(σ)`,
`f(g)` is the sum of `ψ(s(σ) g s(σ)⁻¹)` over the cosets for which the conjugate
belongs to `H`. The function `f` is a class function on `G`, and
`f(g) = |H|⁻¹ ∑ x ∈ G, ψ(x g x⁻¹)`, with terms outside `H` omitted.

The field hypotheses are those of the source.

Sources: P. Etingof et al., Introduction to representation theory, January 10, 2011,
https://math.mit.edu/~etingof/replect.pdf, Theorem 4.32 and the following Remark,
p. 55; V. Serganova, Representation theory, week 4 (September 27, 2005),
https://math.berkeley.edu/~serganov/math252/notes4.pdf, Lemma 2.2 and the definition
after Theorem 2.4, with left coset representatives inverse to `s`, under the field
assumptions of week 2, https://math.berkeley.edu/~serganov/math252/notes2.pdf, p. 2. -/
public theorem induced_classFunction_spec (G : Type*) [Group G] [Fintype G]
    (H : Subgroup G) (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (ψ : H → k) (hψ : IsClassFunction ψ) :
    let φ : G → k := fun x => if hx : x ∈ H then ψ ⟨x, hx⟩ else 0
    let f : G → k := ClassFunction.induced H φ
    (∀ (s : Quotient (QuotientGroup.rightRel H) → G),
      (∀ σ, Quotient.mk _ (s σ) = σ) → ∀ g : G,
        f g = ∑ σ : Quotient (QuotientGroup.rightRel H),
          if hσ : s σ * g * (s σ)⁻¹ ∈ H then ψ ⟨s σ * g * (s σ)⁻¹, hσ⟩ else 0) ∧
    IsClassFunction f ∧
    (∀ g : G, f g = (Nat.card H : k)⁻¹ *
      ∑ x : G, if hx : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, hx⟩ else 0) := by
  intro φ f
  refine ⟨fun s hs g => induced_eq_sum_rightCosetRep G H k ψ hψ s hs g, fun g h => ?_, fun g => ?_⟩
  · change ClassFunction.induced H φ (h * g * h⁻¹) = ClassFunction.induced H φ g
    simpa only [inv_inv] using ClassFunction.induced_conj H φ h⁻¹ g
  · change ClassFunction.induced H φ g = _
    rw [ClassFunction.induced_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x => ?_
    by_cases hx : x⁻¹ * g * x ∈ H <;> simp [φ, hx]

end MathlibExt.GroupTheory.InducedClassFunctionSpec
