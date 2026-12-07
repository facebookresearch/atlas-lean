/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FrickeHecke

open ModularForm CongruenceSubgroup

open scoped ModularForm MatrixGroups

#check @CuspForm.fricke_heckeTLin

-- On `S₂(Γ₀(11))`, the Fricke involution commutes with `T₂`.
example (f : CuspForm (Gamma0 11) 2) :
    CuspForm.fricke 11 2 (CuspForm.heckeTLin 2 Nat.prime_two (by decide) f) =
      CuspForm.heckeTLin 2 Nat.prime_two (by decide) (CuspForm.fricke 11 2 f) :=
  CuspForm.fricke_heckeTLin Nat.prime_two (by decide) f

-- Level one: `W₁` commutes with `T₅`.
example (f : CuspForm (Gamma0 1) 2) :
    CuspForm.fricke 1 2 (CuspForm.heckeTLin 2 Nat.prime_five (by decide) f) =
      CuspForm.heckeTLin 2 Nat.prime_five (by decide) (CuspForm.fricke 1 2 f) :=
  CuspForm.fricke_heckeTLin Nat.prime_five (by decide) f

-- Conjugating `T_p` by the Fricke involution gives `T_p` back, as `W_N` is an involution on
-- `S₂(Γ₀(N))`.
example {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) (f : CuspForm (Gamma0 N) 2) :
    CuspForm.fricke N 2 (CuspForm.heckeTLin 2 hp hpN (CuspForm.fricke N 2 f)) =
      CuspForm.heckeTLin 2 hp hpN f := by
  rw [← CuspForm.fricke_heckeTLin, CuspForm.fricke_fricke_two]

-- The underlying functions: `(T_p f) ∣[2] W_N = T_p (f ∣[2] W_N)` as functions on `ℍ`.
example {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) (f : CuspForm (Gamma0 N) 2) :
    ⇑(CuspForm.heckeTLin 2 hp hpN f) ∣[(2 : ℤ)] frickeGL N =
      heckeT 2 p (⇑f ∣[(2 : ℤ)] frickeGL N) := by
  rw [← CuspForm.coe_fricke, CuspForm.fricke_heckeTLin, CuspForm.coe_heckeTLin_apply,
    CuspForm.coe_fricke]
