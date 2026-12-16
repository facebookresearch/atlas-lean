/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Field.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Adding a hyperbolic plane over a finite field

## References

* Bill Casselman, [*Quadratic forms over finite fields*](https://personal.math.ubc.ca/~cass/siegel/FiniteFields.pdf), §8, Examples 3 and 5, pp. 14–15.
-/

namespace FiniteField

variable {F : Type*} [Field F] [Finite F]

/-- **Adjoining a hyperbolic plane.** If $Q$ is any function on a finite set $V$, adding $xy$
changes its representation count at $c$ from $N(c)$ to $qN(c)+(q-1)|V|$. In particular this
recurrence applies to orthogonal sums of quadratic forms in every characteristic.

Source: B. Casselman, [*Quadratic forms over finite fields*](https://personal.math.ubc.ca/~cass/siegel/FiniteFields.pdf),
§8, Examples 3 and 5, pp. 14–15. The recurrence for an arbitrary function is derived here by
separating $x=0$ from $x\ne0$. -/
public theorem hyperbolic_extension_count {V : Type*} [Finite V] (Q : V → F) (c : F) :
    Nat.card {z : V × F × F // Q z.1 + z.2.1 * z.2.2 = c} =
      Nat.card F * Nat.card {v : V // Q v = c} + (Nat.card F - 1) * Nat.card V := by
  classical
  let e : {z : V × F × F // Q z.1 + z.2.1 * z.2.2 = c} ≃
      (F × {v : V // Q v = c}) ⊕ (Fˣ × V) :=
    { toFun := fun ⟨⟨v, x, y⟩, h⟩ ↦ if hx : x = 0 then
        Sum.inl (y, ⟨v, by simpa [hx] using h⟩) else Sum.inr (Units.mk0 x hx, v)
      invFun := fun z ↦ match z with
        | Sum.inl (y, v) => ⟨(v.1, 0, y), by simp [v.2]⟩
        | Sum.inr (x, v) => ⟨(v, x.val, (c - Q v) / x.val), by field_simp; ring⟩
      left_inv := by
        rintro ⟨⟨v, x, y⟩, h⟩
        by_cases hx : x = 0
        · subst x; simp
        · simp only [dite_eq_right hx]; apply Subtype.ext; simp only [Units.val_mk0, Prod.mk.injEq,
            true_and]; apply (div_eq_iff hx).mpr; linear_combination -h
      right_inv := by rintro (⟨y, v⟩ | ⟨x, v⟩) <;> simp }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_units]

open Finset

private noncomputable abbrev dotCount (n : ℕ) (c : F) : ℤ :=
  Nat.card {v : (Fin n → F) × (Fin n → F) // ∑ i, v.1 i * v.2 i = c}

private lemma dot_step (n : ℕ) (c : F) : dotCount (n + 1) c =
    (Nat.card F : ℤ) * dotCount n c + (Nat.card F - 1 : ℤ) * (Nat.card F : ℤ) ^ (2 * n) := by
  let Q (v : (Fin n → F) × (Fin n → F)) := ∑ i, v.1 i * v.2 i
  let e : ((Fin (n + 1) → F) × (Fin (n + 1) → F)) ≃ ((Fin n → F) × (Fin n → F)) × F × F :=
    { toFun := fun v ↦ ((Fin.tail v.1, Fin.tail v.2), v.1 0, v.2 0)
      invFun := fun z ↦ (Fin.cons z.2.1 z.1.1, Fin.cons z.2.2 z.1.2)
      left_inv := by rintro ⟨x, y⟩; simp
      right_inv := by rintro ⟨⟨x, y⟩, z, t⟩; rfl }
  have he (v) : (∑ i : Fin (n + 1), v.1 i * v.2 i = c) ↔
      Q (e v).1 + (e v).2.1 * (e v).2.2 = c := by
    rw [Fin.sum_univ_succ]; rw [add_comm]; rfl
  change (Nat.card _ : ℤ) = _
  rw [Nat.card_congr (e.subtypeEquiv (q := fun z ↦ Q z.1 + z.2.1 * z.2.2 = c) he),
    hyperbolic_extension_count Q, Nat.card_prod,
    Nat.card_fun, Nat.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ Nat.card F from Nat.card_pos), Nat.cast_one, Nat.cast_mul, Nat.cast_pow]
  dsimp [dotCount, Q]; ring

/-- **Split quadratic representation numbers.** In $2m$ variables ($m>0$), the dot product
form $\sum_i x_i y_i$ has $q^{2m-1}+(q-1)q^{m-1}$ zeros and $q^{2m-1}-q^{m-1}$
representations of each nonzero value, over every finite field.

Source: B. Casselman, [*Quadratic forms over finite fields*](https://personal.math.ubc.ca/~cass/siegel/FiniteFields.pdf),
§8, Example 5, p. 15. -/
public theorem split_quadratic_counts [DecidableEq F] (m : ℕ) (c : F) :
    (Nat.card {v : (Fin (m + 1) → F) × (Fin (m + 1) → F) // ∑ i, v.1 i * v.2 i = c} : ℤ) =
      (Nat.card F : ℤ) ^ (2 * m + 1) +
        (Nat.card F : ℤ) ^ m * (if c = 0 then Nat.card F - 1 else -1 : ℤ) := by
  change dotCount _ _ = _
  induction m with
  | zero =>
    rw [dot_step]; by_cases hc : c = 0
    · subst c; simp [dotCount]
    · simp [dotCount, hc, Ne.symm hc, sub_eq_add_neg]
  | succ m ih =>
    rw [dot_step, ih]; rw [show 2*(m + 1)+1 = (2 * m + 1)+1+1 by omega,
      show 2*(m + 1) = (2*m)+1+1 by omega]; simp only [pow_succ]; ring

end FiniteField
