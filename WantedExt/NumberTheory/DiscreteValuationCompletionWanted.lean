/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.Topology.Algebra.Valued.WithVal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace Valuation

/-- **The completion of a discretely valued field.** Let `v` be a nontrivial rank-one discrete
valuation on a field `K`, and let `π` be a uniformizer in its valuation ring `A`. The completion
of `K` for `v` is complete, and the extended valuation `w` is discrete with the same value group.
Its valuation ring `Ahat` and maximal ideal `mhat` are the closures of `A` and its maximal
ideal `m`.
The image of `π` generates `mhat`, and for every `n ≥ 1` the canonical map
`A ⧸ m ^ n → Ahat ⧸ mhat ^ n` is an isomorphism. In particular, the residue fields agree by taking
`n = 1`. The equations on quotient representatives specify the completion-induced maps.

Mathlib uses multiplicative valuations: `A = {a | v a ≤ 1}` and
`m = {a : A | v (a : K) < 1}`, and likewise for `Ahat` and `mhat`. These correspond to the additive
conditions `v(a) ≥ 0` and `v(a) > 0`. `IsRankOneDiscrete` includes nontriviality and rank one,
as in the source's discrete valuation. `Completion v` uses the uniform structure induced by `v`.

Source: J. S. Milne, *Algebraic Number Theory*, version 3.08 (2020),
“Completions in the nonarchimedean case”, p. 116, and Lemma 7.25,
https://www.jmilne.org/math/CourseNotes/ANT.pdf. -/
theorem_wanted discreteValuation_completion {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) [v.IsRankOneDiscrete]
    (π : v.valuationSubring) (hπ : v.IsUniformizer (π : K)) :
    let w : Valuation v.Completion Γ₀ := Valued.extensionValuation (K := WithVal v)
    let ι : K →+* v.Completion :=
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv v).symm.toRingHom
    let A := v.valuationSubring
    let Ahat := w.valuationSubring
    let m := IsLocalRing.maximalIdeal A
    let mhat := IsLocalRing.maximalIdeal Ahat
    let j : A →+* Ahat := (ι.comp A.subtype).codRestrict Ahat (by
      intro a
      change Valued.extensionValuation (K := WithVal v)
        ((WithVal.toVal v (a : K) : WithVal v) : v.Completion) ≤ 1
      rw [Valued.extensionValuation_apply_coe, WithVal.valued_toVal]
      exact a.property)
    (∀ a : K, w (ι a) = v a) ∧
      CompleteSpace v.Completion ∧ w.IsRankOneDiscrete ∧ w.valueGroup = v.valueGroup ∧
      (Ahat : Set v.Completion) = closure (ι '' (A : Set K)) ∧
      Ahat.subtype '' (mhat : Set Ahat) = closure ((ι.comp A.subtype) '' (m : Set A)) ∧
      mhat = Ideal.span {j π} ∧
      ∀ n : ℕ, 1 ≤ n → ∃ e : (A ⧸ m ^ n) ≃+* (Ahat ⧸ mhat ^ n),
        ∀ a : A, e (Ideal.Quotient.mk (m ^ n) a) = Ideal.Quotient.mk (mhat ^ n) (j a)

end Valuation
