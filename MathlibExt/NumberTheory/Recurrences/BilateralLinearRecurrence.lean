/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bilateral solutions of linear recurrences

For a linear recurrence `E` over `ℂ`, this module defines the space `bilateral E` of solutions
indexed by all integers, the restriction `tail E n` of a bilateral solution to the indices from
`n` on, and the shift on one-sided solutions. A bilateral solution is determined by its terms at
nonnegative indices (`ker_tail`), and every root `r` of the characteristic polynomial gives a
linear form in a basis of bilateral solutions that evaluates to `r ^ n` (`root_linearForm`).
-/

@[expose] public section

namespace MetaMathlibExt.BilateralLinearRecurrence

variable (E : LinearRecurrence ℂ)

/-- The bilateral solutions of a linear recurrence `E` over `ℂ`: the sequences `u : ℤ → ℂ` with
`u (n + E.order) = ∑ i, E.coeffs i * u (n + i)` for every integer `n`. -/
def bilateral : Submodule ℂ (ℤ → ℂ) where
  carrier := {u | ∀ n : ℤ, u (n + E.order) = ∑ i, E.coeffs i * u (n + (i : ℕ))}
  zero_mem' := by simp
  add_mem' {u v} hu hv n := by
    simp [hu n, hv n, mul_add, Finset.sum_add_distrib]
  smul_mem' a u hu n := by
    simp [hu n, Finset.mul_sum, mul_left_comm]

/-- The one-sided solution `t ↦ u (n + t)`, `t : ℕ`, of a bilateral solution `u`, as a linear
map. -/
def tail (n : ℤ) : bilateral E →ₗ[ℂ] E.solSpace where
  toFun u := ⟨fun t ↦ u.val (n + t), fun t ↦ by simpa [add_assoc] using u.prop (n + t)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The shift `u ↦ (t ↦ u (1 + t))` on the one-sided solutions of `E`. -/
def shift : Module.End ℂ E.solSpace where
  toFun u := ⟨fun t ↦ u.val (1 + t), fun t ↦ by simpa [add_assoc] using u.prop (1 + t)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Shifting the tail of `u` from `n` by `k` steps gives its tail from `n + k`. -/
theorem shift_pow_tail (u : bilateral E) (n : ℤ) (k : ℕ) :
    (shift E ^ k) (tail E n u) = tail E (n + k) u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext t
    change u.val (n + k + ↑(1 + t)) = u.val (n + ↑(k + 1) + t)
    exact congrArg u.val (by push_cast; omega)

-- An arbitrarily long past puts each tail in the stable range of the one-sided shift.
-- Consequently a bilateral solution is determined by its nonnegative terms even before
-- we know that the constant coefficient is nonzero.
/-- A bilateral solution is determined by its terms at nonnegative indices: `tail E 0` is
injective. -/
theorem ker_tail : (tail E 0).ker = ⊥ := by
  let := Module.Finite.of_basis E.basis
  let d := Module.finrank ℂ E.solSpace
  apply LinearMap.ker_eq_bot'.2
  intro u hu
  ext n
  by_cases hn : 0 ≤ n
  · simpa [tail, Int.toNat_of_nonneg hn] using congrArg (fun v : E.solSpace ↦ v.val n.toNat) hu
  · let m := (-n).toNat
    have hm : (m : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have hk : tail E (n - d) u ∈ (shift E ^ (d + m)).ker := by
      rw [LinearMap.mem_ker, shift_pow_tail, Nat.cast_add, hm]
      rwa [show n - ↑d + (↑d + -n) = 0 by omega]
    have hz := Module.End.ker_pow_le_ker_pow_finrank (shift E) (d + m) hk
    change (shift E ^ d) (tail E (n - d) u) = 0 at hz
    rw [shift_pow_tail, sub_add_cancel] at hz
    simpa [tail] using congrArg (fun v : E.solSpace ↦ v.val 0) hz

/-- Let `g` be `E.order` linearly independent bilateral solutions of `E`, and let `r` be a root of
the characteristic polynomial. Then some linear form `L` in `E.order` variables satisfies
`L (g 0 n, …, g (E.order - 1) n) = r ^ n` for every integer `n`. -/
theorem root_linearForm (g : Fin E.order → bilateral E)
    (hind : LinearIndependent ℂ g) {r : ℂ} (hr : E.charPoly.IsRoot r) :
    ∃ L : MvPolynomial (Fin E.order) ℂ, L.IsHomogeneous 1 ∧
      ∀ n : ℤ, MvPolynomial.eval (fun j ↦ (g j).val n) L = r ^ n := by
  classical
  let := Module.Finite.of_basis E.basis
  let B := basisOfLinearIndependentOfCardEqFinrank' _ (hind.map' _ (ker_tail E))
    (Module.finrank_eq_card_basis E.basis).symm
  let v : E.solSpace := ⟨fun t ↦ r ^ t, (E.geom_sol_iff_root_charPoly r).2 hr⟩
  let c := B.repr v
  let u : bilateral E := ∑ j, c j • g j
  have hu : tail E 0 u = v := by
    simpa [u, c, B, Function.comp_def] using B.sum_repr v
  have hnat (t : ℕ) : u.val t = r ^ t := by
    simpa [tail, v] using congrArg (fun w : E.solSpace ↦ w.val t) hu
  let u' : bilateral E := ⟨fun n ↦ u.val (1 + n), fun n ↦ by
    simpa [add_assoc] using u.prop (1 + n)⟩
  have hstep : u' = r • u := by
    apply LinearMap.ker_eq_bot.1 (ker_tail E)
    ext t
    change u.val (1 + (0 + (t : ℤ))) = r * u.val (0 + (t : ℤ))
    simpa [pow_succ', hnat, add_comm (1 : ℤ)] using hnat (t + 1)
  have step (n : ℤ) : u.val (n + 1) = u.val n * r := by
    simpa [u', add_comm, mul_comm] using congrArg (fun w : bilateral E ↦ w.val n) hstep
  have hzero : u.val 0 = 1 := by simpa using hnat 0
  have hr₀ : r ≠ 0 := by
    intro hr₀
    simpa [hr₀, hzero] using step (-1)
  have hpow (n : ℤ) : u.val n = r ^ n := by
    induction n using Int.induction_on with
    | zero => simpa using hzero
    | succ n ih => rw [step, ih, zpow_add_one₀ hr₀]
    | pred n ih =>
      apply mul_right_cancel₀ hr₀
      rw [← step, ← zpow_add_one₀ hr₀, sub_add_cancel, ih]
  refine ⟨∑ j, MvPolynomial.C (c j) * MvPolynomial.X j, ?_, fun n ↦ ?_⟩
  · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
      MvPolynomial.isHomogeneous_C_mul_X _ _
  · simpa [u, Submodule.coe_sum, Finset.sum_apply] using hpow n

end MetaMathlibExt.BilateralLinearRecurrence
