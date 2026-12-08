/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.Lefschetz

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.ExteriorPower.Lefschetz

open _root_.ExteriorAlgebra

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type*} [Fintype κ]
  (e : Module.Basis (κ ⊕ κ) R W)

-- `[L, Λ] = k - n` on `⋀ᵏ W`, over any commutative ring, with `n = Fintype.card κ` pairs.
example {k : ℕ} {x : ExteriorAlgebra R W} (hx : x ∈ ⋀[R]^k W) :
    lefschetzOp e (dualLefschetzOp e x) - dualLefschetzOp e (lefschetzOp e x) =
      ((k - Fintype.card κ : ℤ) : R) • x :=
  lefschetzOp_dualLefschetzOp_sub e hx

-- The same for a basis indexed by `Fin n ⊕ Fin n`, with `n` itself.
example {n : ℕ} (e : Module.Basis (Fin n ⊕ Fin n) R W) {k : ℕ} {x : ExteriorAlgebra R W}
    (hx : x ∈ ⋀[R]^k W) :
    lefschetzOp e (dualLefschetzOp e x) - dualLefschetzOp e (lefschetzOp e x) =
      ((k - n : ℤ) : R) • x :=
  lefschetzOp_dualLefschetzOp_sub_fin e hx

-- `Λ ω = n`: apply the relation to `1 ∈ ⋀⁰ W`, where `Λ 1 = 0`.
example : dualLefschetzOp e (fundamentalForm e) = (Fintype.card κ : R) • 1 := by
  have h1 : (1 : ExteriorAlgebra R W) ∈ ⋀[R]^0 W := by
    rw [exteriorPower, pow_zero]
    exact Submodule.one_le.mp le_rfl
  have := lefschetzOp_dualLefschetzOp_sub e h1
  rw [dualLefschetzOp_apply_eq_zero_of_lt_two e (by norm_num) h1, map_zero, zero_sub,
    lefschetzOp_apply] at this
  have hL : lefschetzOp e 1 = fundamentalForm e := by simp [lefschetzOp]
  rw [← lefschetzOp_apply, hL, neg_eq_iff_eq_neg, ← neg_smul] at this
  rw [this]
  push_cast
  simp

-- The degree operator: `∑ⱼ eⱼ ∧ (e*ⱼ ⌋ x) = k • x` on `⋀ᵏ W`.
example {k : ℕ} {x : ExteriorAlgebra R W} (hx : x ∈ ⋀[R]^k W) :
    ∑ j, ι R (e j) * CliffordAlgebra.contractLeft (e.coord j) x = (k : R) • x :=
  sum_ι_mul_contractLeft_coord e hx

-- `L` and `Λ` change degrees by `±2`.
example {k : ℕ} {x : ExteriorAlgebra R W} (hx : x ∈ ⋀[R]^k W) :
    lefschetzOp e x ∈ ⋀[R]^(k + 2) W :=
  lefschetzOp_mem_exteriorPower e hx

example {k : ℕ} {x : ExteriorAlgebra R W} (hx : x ∈ ⋀[R]^(k + 2) W) :
    dualLefschetzOp e x ∈ ⋀[R]^k W :=
  dualLefschetzOp_mem_exteriorPower e hx

-- On `a ∧ b` for one pair, `Λ` gives `1`.
example (a : κ) :
    dualLefschetzOp e (ι R (e (.inl a)) * ι R (e (.inr a))) = 1 := by
  classical
  rw [dualLefschetzOp_apply]
  simp only [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul,
    CliffordAlgebra.contractLeft_ι, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp

end MathlibExtTest.LinearAlgebra.ExteriorPower.Lefschetz
