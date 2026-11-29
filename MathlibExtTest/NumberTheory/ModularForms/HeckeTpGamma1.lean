/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeTpGamma1

open scoped MatrixGroups ModularForm Pointwise

-- `Δ_p` is the double coset `Γ₁(N) (1 0; 0 p) Γ₁(N)` of integral matrices.
example (N p : ℕ) [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) (y : Matrix (Fin 2) (Fin 2) ℤ)
    (hy : y ∈ CongruenceSubgroup.heckeSetGamma1 N p) :
    y ∈ CongruenceSubgroup.intSet (CongruenceSubgroup.Gamma1 N) * {!![1, 0; 0, (p : ℤ)]} *
      CongruenceSubgroup.intSet (CongruenceSubgroup.Gamma1 N) :=
  (CongruenceSubgroup.mem_doubleCoset_diag_Gamma1_iff hp hpN y).2 hy

-- `T_p` on `Γ₁(N)` is the sum over the explicit representatives.
example (N p : ℕ) [NeZero N] (k : ℤ) (hp : p.Prime) (hpN : ¬ p ∣ N) (σ : SL(2, ℤ))
    (hσ : σ ∈ CongruenceSubgroup.Gamma0 N) (hσp : ((σ 1 1 : ℤ) : ZMod N) = p)
    (f : CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) :
    ⇑(CuspForm.heckeT N le_rfl p hp.ne_zero f) =
      ∑ a ∈ CuspForm.heckeCosetRepsGamma1 p σ, ⇑f ∣[k] a :=
  (CuspForm.coe_heckeT_Gamma1_eq_sum hp hpN f).2 σ hσ hσp

#check @CuspForm.coe_heckeT_Gamma1_eq_sum
