/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The integral multiplier of the cyclotomic Stickelberger element -/

namespace MetaMathlibExt
open MonoidAlgebra

/-- **The coefficients of a Stickelberger multiplier count integral quotients.**
For conductor $m>1$, index the cyclotomic group ring by the units modulo $m$. In the
Stickelberger element $\theta$, the coefficient at $a^{-1}$ is $a/m$, using the least positive
representative of $a$. For a positive integer $b$ prime to $m$, the coefficient of
$(b-\sigma_b)\theta$ at $a^{-1}$ is $\lfloor ba/m\rfloor$. Thus all coefficients are integral.

Source: F. Lemmermeyer, [*Reciprocity Laws: From Euler to Eisenstein*, Chapter 11](https://web.archive.org/web/20170922233407id_/http://www.rzuser.uni-heidelberg.de/%7Ehb3/RL11.pdf),
§11.4, p. 373, the coefficient formula immediately before Lemma 11.13. -/
public theorem stickelberger_integral_multiplier_coefficients (m : ℕ) [NeZero m] (_hm : 1 < m)
    (b : ℕ) (_hb : 0 < b) (hc : b.Coprime m) :
    let G := (ZMod m)ˣ
    let θ : MonoidAlgebra ℚ G := ofCoeff (Finsupp.equivFunOnFinite.symm
      (fun g : G ↦ (((g⁻¹ : G) : ZMod m).val : ℚ) / m))
    let η := (single 1 (b : ℚ) - single (ZMod.unitOfCoprime b hc) 1) * θ
    ∀ a : G, η.coeff a⁻¹ = ((⌊(b : ℚ) * (a : ZMod m).val / m⌋ : ℤ) : ℚ) := by
  dsimp only; intro a
  rw [sub_mul, coeff_sub, Finsupp.sub_apply, coeff_single_one_mul, coeff_single_mul_apply]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, inv_inv, mul_inv_rev,
    one_mul, Units.val_mul, ZMod.coe_unitOfCoprime,ZMod.val_mul,ZMod.val_natCast,Nat.mul_mod_mod]
  let n := (a : ZMod m).val
  have H : ((b*n % m : ℕ) : ℚ) + (m : ℚ)*(b*n/m : ℕ) = b*n := by
    exact_mod_cast Nat.mod_add_div (b*n) m
  rw [← Nat.cast_mul, Rat.floor_natCast_div_natCast,← Int.natCast_ediv]
  change (b:ℚ) * (n/m) - ((n*b % m : ℕ) : ℚ)/m = (b*n/m : ℕ)
  rw [Nat.mul_comm n b]; have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp; linarith

end MetaMathlibExt
