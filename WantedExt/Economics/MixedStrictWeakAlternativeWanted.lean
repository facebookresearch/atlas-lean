/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Theorem of the alternative for mixed strict and weak linear inequalities (wanted)

Either the mixed system `zᵢ ⬝ᵥ y < Zᵢ` (strict block), `zᵢ ⬝ᵥ y ≤ Zᵢ` (weak
block) has a solution, or there is a nonzero-on-the-strict-block nonnegative
multiplier certificate `lam` with `∑ i, lam i • z i = 0` and
`∑ i, lam i * Z i ≤ 0`; some weak constraints may be imposed as equations,
dropping the sign restriction on their multipliers.
-/

@[expose] public section

namespace WantedExt.Economics.MixedStrictWeakAlternativeWanted

open scoped Matrix

def mixedStrictSol {N m : ℕ} (ℓ : ℕ) (z : Fin m → Fin N → ℝ)
    (Z : Fin m → ℝ) (E : Finset (Fin m)) : Prop :=
  ∃ y : Fin N → ℝ, (∀ i, i.val < ℓ → (z i) ⬝ᵥ y < Z i) ∧
    (∀ i, ℓ ≤ i.val → i ∉ E → (z i) ⬝ᵥ y ≤ Z i) ∧
    ∀ i ∈ E, (z i) ⬝ᵥ y = Z i

def dualCertificate {N m : ℕ} (ℓ : ℕ) (z : Fin m → Fin N → ℝ)
    (Z : Fin m → ℝ) (E : Finset (Fin m)) : Prop :=
  ∃ lam : Fin m → ℝ, (∀ i, i ∉ E → 0 ≤ lam i) ∧
    (∃ i, i.val < ℓ ∧ lam i ≠ 0) ∧
    (∑ i, lam i • z i) = 0 ∧ ∑ i, lam i * Z i ≤ 0

/-- **Theorem of the alternative for mixed strict and weak linear inequalities.**
Let `z₁, …, zₘ ∈ ℝ^N` (`z : Fin m → Fin N → ℝ`), `Z₁, …, Zₘ ∈ ℝ` and
`1 ≤ ℓ ≤ m`, and let `E` index the weak constraints imposed as equations
(`hE : E ⊆ {i : ℓ ≤ i.val}`). Suppose the system of weak inequalities and
equations for the indices `i ≥ ℓ` has a solution (`hfeas`). Then exactly one
of the following holds: (a) `mixedStrictSol`, i.e. there is `y ∈ ℝ^N` with
`zᵢ ⬝ᵥ y < Zᵢ` for `i < ℓ`, `zᵢ ⬝ᵥ y ≤ Zᵢ` for the remaining weak indices and
`zᵢ ⬝ᵥ y = Zᵢ` on `E`; (b) `dualCertificate`, i.e. there are multipliers
`lamᵢ ≥ 0` off `E` (no sign restriction on `E`), not all zero on the strict
block (`∃ i < ℓ, lam i ≠ 0`), with `∑ i, lam i • z i = 0` and
`∑ i, lam i * Z i ≤ 0`. The case `E = ∅` is the primary theorem; general `E`
is the variant with equations.

Source: E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven
preferences", _Review of Economic Studies_ 76 (2009), 937–971,
https://doi.org/10.1111/j.1467-937X.2009.00560.x, Appendix E, Lemma 10
(p. 967), quoted from Rockafellar (1970, Theorem 22.2). -/
public theorem_wanted mixedStrictWeak_alternative
    (N m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    (z : Fin m → Fin N → ℝ) (Z : Fin m → ℝ)
    (E : Finset (Fin m)) (hE : ∀ i ∈ E, ℓ ≤ i.val)
    (hfeas : ∃ y : Fin N → ℝ, (∀ i, ℓ ≤ i.val → i ∉ E → (z i) ⬝ᵥ y ≤ Z i) ∧
      ∀ i ∈ E, (z i) ⬝ᵥ y = Z i) :
    (mixedStrictSol ℓ z Z E ∧ ¬ dualCertificate ℓ z Z E) ∨
      (¬ mixedStrictSol ℓ z Z E ∧ dualCertificate ℓ z Z E)

end WantedExt.Economics.MixedStrictWeakAlternativeWanted
