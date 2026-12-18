/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Index

/-!
# Fibers of the quadratic norm form

## References

* Bill Casselman, [*Quadratic forms over finite fields*](https://personal.math.ubc.ca/~cass/siegel/FiniteFields.pdf), §5, Lemmas 5.1–5.2, p. 10; §8, Example 4, pp. 14–15.
-/

namespace FiniteField

/-- **The anisotropic binary norm form.** For a quadratic extension $L/K$ of finite fields,
the norm-one subgroup of $L^\times$ is cyclic of order $q+1$, where $q=|K|$. The norm has one
preimage over zero and $q+1$ preimages over each nonzero element of $K$.

Source: Bill Casselman, [*Quadratic forms over finite fields*](https://personal.math.ubc.ca/~cass/siegel/FiniteFields.pdf),
§5, Lemmas 5.1–5.2, p. 10, and §8, Example 4, pp. 14–15. Cyclicity of the norm-one group is
derived here from cyclicity of $L^\times$. -/
public theorem quadratic_norm_fibers (K L : Type*) [Field K] [DecidableEq K] [Field L] [Algebra K L]
    [Finite K] [Finite L] (hd : Module.finrank K L = 2) :
    let f := Units.map (Algebra.norm K (S := L))
    IsCyclic f.ker ∧ Nat.card f.ker = Nat.card K + 1 ∧
      ∀ c : K, Nat.card {x : L // Algebra.norm K x = c} =
        if c = 0 then 1 else Nat.card K + 1 := by
  classical
  let f := Units.map (Algebra.norm K (S := L))
  have hf : Function.Surjective f := unitsMap_norm_surjective K L
  have hc := Subgroup.card_ker_mul_card_range f
  rw [MonoidHom.range_eq_top.mpr hf, Subgroup.card_top, Nat.card_units, Nat.card_units,
    Module.natCard_eq_pow_finrank (K := K) (V := L), hd] at hc
  have hq : 1 < Nat.card K := Finite.one_lt_card
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Nat.card K by omega)
  have hker : Nat.card f.ker = Nat.card K + 1 := by
    apply Nat.mul_right_cancel (m := Nat.card K - 1) (by omega)
    rw [hc, hn, show (1 + n) ^ 2 = (1 + n + 1) * n + 1 by ring]; simp
  refine ⟨inferInstance, hker, fun c ↦ ?_⟩
  by_cases hz : c = 0
  · subst c; simp [Algebra.norm_eq_zero_iff]
  rw [ite_eq_right hz, ← hker]
  let u := Units.mk0 c hz
  let e : {x : L // Algebra.norm K x = c} ≃ f ⁻¹' {u} :=
    { toFun := fun x ↦ ⟨Units.mk0 x.1 (fun hx ↦ hz (x.2 ▸ by simp [hx])), Units.ext x.2⟩
      invFun := fun x ↦ ⟨x.1.val, congrArg Units.val (show f x.1 = u from x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (Units.ext rfl) }
  exact Nat.card_congr (e.trans (MonoidHom.fiberEquivKerOfSurjective hf u))

end FiniteField
