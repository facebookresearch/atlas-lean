/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua, Avocado
-/
module

public import MathlibExt.RingTheory.Valuation.DiscreteOrder
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Valuation.Extension

/-!
# Valuation extensions with a specified ramification index

For fields `K` and `L` with `Algebra K L`, valuations `vK : Valuation K ℤᵐ⁰`
and `vL : Valuation L ℤᵐ⁰`, and `e : ℕ`, this file introduces
`Valuation.HasExtensionWithIndex vK vL e`: the proposition that `e` is positive
and restriction along `algebraMap K L` raises values to the `e`-th power.

The API provides the unfolding characterization, reflexivity at index `1`, the
implication to the existing `Valuation.HasExtension`, composition in towers with
multiplied indices, index uniqueness under a genuine nontriviality hypothesis,
and the canonical bridge for height-one prime valuations stated with the
current `Ideal.ramificationIdx`.
-/

@[expose] public section

open scoped WithZero

namespace Valuation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A valuation extension with specified positive ramification index.

`HasExtensionWithIndex vK vL e` asserts `0 < e` together with the exact
restriction formula `vL (algebraMap K L x) = vK x ^ e` for every base
element `x`.  Arguments are base-first: `vK`, then `vL`, then `e`. -/
structure HasExtensionWithIndex (vK : Valuation K ℤᵐ⁰) (vL : Valuation L ℤᵐ⁰)
    (e : ℕ) : Prop where
  /-- The ramification index is positive. -/
  index_pos : 0 < e
  /-- Exact restriction formula along `algebraMap K L`. -/
  val_map : ∀ x : K, vL (algebraMap K L x) = vK x ^ e

/-- Unfolding characterization of `HasExtensionWithIndex`. -/
theorem HasExtensionWithIndex_iff {vK : Valuation K ℤᵐ⁰} {vL : Valuation L ℤᵐ⁰}
    {e : ℕ} :
    HasExtensionWithIndex vK vL e ↔
      0 < e ∧ ∀ x : K, vL (algebraMap K L x) = vK x ^ e :=
  ⟨fun h => ⟨h.index_pos, h.val_map⟩, fun h => ⟨h.1, h.2⟩⟩

namespace HasExtensionWithIndex

/-- Powering by a positive exponent preserves and reflects `≤` on `ℤᵐ⁰`. -/
private theorem pow_le_pow_iff_of_pos {e : ℕ} (he : 0 < e) (a b : ℤᵐ⁰) :
    a ^ e ≤ b ^ e ↔ a ≤ b := by
  have hpow_ne : ∀ x : ℤᵐ⁰, x ≠ 0 → x ^ e ≠ 0 := by
    intro x hx
    rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul]
    exact WithZero.exp_ne_zero
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_pow he.ne']
    exact iff_of_true zero_le zero_le
  · rcases eq_or_ne b 0 with rfl | hb
    · rw [zero_pow he.ne']
      exact iff_of_false
        (fun h => hpow_ne a ha (le_antisymm h zero_le))
        (fun h => ha (le_antisymm h zero_le))
    · rw [← WithZero.log_le_log (hpow_ne a ha) (hpow_ne b hb),
        WithZero.log_pow, WithZero.log_pow, ← WithZero.log_le_log ha hb]
      exact smul_le_smul_iff_of_pos_left he

/-- Every valuation extends itself with ramification index `1`. -/
theorem refl (v : Valuation K ℤᵐ⁰) : HasExtensionWithIndex v v 1 :=
  ⟨one_pos, fun x => by rw [Algebra.algebraMap_self_apply, pow_one]⟩

/-- An indexed extension is an extension in the sense of `HasExtension`. -/
theorem toHasExtension {vK : Valuation K ℤᵐ⁰} {vL : Valuation L ℤᵐ⁰} {e : ℕ}
    (h : HasExtensionWithIndex vK vL e) : vK.HasExtension vL where
  val_isEquiv_comap r s := by
    simp only [Valuation.comap_apply, h.val_map r, h.val_map s]
    exact (pow_le_pow_iff_of_pos h.index_pos _ _).symm

/-- An indexed extension scales the discrete integer order of every
base-field unit by its index. -/
theorem discreteOrder_map {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}
    {e : ℕ} (h : HasExtensionWithIndex v w e) (a : Kˣ) :
    w.discreteOrder (Units.map (algebraMap K L).toMonoidHom a) =
      (e : ℤ) * v.discreteOrder a := by
  rw [discreteOrder_eq, discreteOrder_eq]
  have hval :
      w (Units.map (algebraMap K L).toMonoidHom a) = v a ^ e := by
    exact h.val_map a
  rw [hval, WithZero.log_pow]
  simp only [nsmul_eq_mul]
  ring

section Tower

variable {M : Type*} [Field M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M]

/-- Indexed extensions compose in towers with multiplied indices. -/
theorem trans {vK : Valuation K ℤᵐ⁰} {vL : Valuation L ℤᵐ⁰}
    {vM : Valuation M ℤᵐ⁰} {e₁ e₂ : ℕ}
    (h₁ : HasExtensionWithIndex vK vL e₁)
    (h₂ : HasExtensionWithIndex vL vM e₂) :
    HasExtensionWithIndex vK vM (e₁ * e₂) :=
  ⟨Nat.mul_pos h₁.index_pos h₂.index_pos, fun x => by
    rw [IsScalarTower.algebraMap_apply K L M x, h₂.val_map, h₁.val_map,
      ← pow_mul]⟩

end Tower

/-- The ramification index is unique once `vK` takes a value other than
`0` or `1` somewhere.  Without such a nontriviality hypothesis uniqueness is
false: every positive index satisfies the restriction formula for the trivial
valuation. -/
theorem unique {vK : Valuation K ℤᵐ⁰} {vL : Valuation L ℤᵐ⁰} {e₁ e₂ : ℕ}
    (h₁ : HasExtensionWithIndex vK vL e₁)
    (h₂ : HasExtensionWithIndex vK vL e₂) {x : K}
    (hx0 : vK x ≠ 0) (hx1 : vK x ≠ 1) : e₁ = e₂ := by
  have heq : vK x ^ e₁ = vK x ^ e₂ := by
    rw [← h₁.val_map x, ← h₂.val_map x]
  have hlog :
      e₁ • WithZero.log (vK x) = e₂ • WithZero.log (vK x) := by
    have hcongr := congrArg WithZero.log heq
    rwa [WithZero.log_pow, WithZero.log_pow] at hcongr
  have hne : WithZero.log (vK x) ≠ 0 := by
    intro h0
    apply hx1
    rw [← WithZero.exp_log hx0, h0, WithZero.exp_zero]
  rw [nsmul_eq_mul, nsmul_eq_mul] at hlog
  have hcast : (e₁ : ℤ) = (e₂ : ℤ) := mul_right_cancel₀ hne hlog
  exact Nat.cast_injective hcast

section Bridge

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B]
variable {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L']
  [Algebra A K'] [IsFractionRing A K'] [Algebra A L'] [IsScalarTower A K' L']
  [Algebra B L'] [IsFractionRing B L'] [IsScalarTower A B L']

/-- Canonical bridge: the height-one prime valuations attached to primes lying
over each other form an indexed extension with the current
`Ideal.ramificationIdx`.  This combines `valuation_liesOver` with
`ramificationIdx_pos_of_isDedekindDomain'` at the nonzero base prime. -/
theorem ofHeightOneSpectrum (v : IsDedekindDomain.HeightOneSpectrum A)
    (w : IsDedekindDomain.HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal] :
    HasExtensionWithIndex (v.valuation K')
      (w.valuation L') (w.asIdeal.ramificationIdx A) := by
  refine ⟨Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot,
    fun x => ?_⟩
  exact (IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L' v w x).symm

end Bridge

end HasExtensionWithIndex

end Valuation
