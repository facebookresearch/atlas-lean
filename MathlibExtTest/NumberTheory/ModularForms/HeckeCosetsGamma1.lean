/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeCosetsGamma1

open scoped MatrixGroups

-- The representatives `(1 j; 0 p)` lie in `Δ_p`.
example (N p j : ℕ) : !![1, (j : ℤ); 0, (p : ℤ)] ∈ CongruenceSubgroup.heckeSetGamma1 N p := by
  refine CongruenceSubgroup.mem_heckeSetGamma1.2
    ⟨by rw [Matrix.det_fin_two_of]; ring, ?_, ?_, ?_⟩ <;> simp

-- Every element of `Δ_p` lies in the right coset `Γ₁(N) r` of a representative.
example (N p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (σ : SL(2, ℤ))
    (hσ : σ ∈ CongruenceSubgroup.Gamma0 N) (hσp : ((σ 1 1 : ℤ) : ZMod N) = p)
    (β : Matrix (Fin 2) (Fin 2) ℤ) (hβ : β ∈ CongruenceSubgroup.heckeSetGamma1 N p) :
    ∃ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma1 N ∧
      ∃ r ∈ CongruenceSubgroup.heckeRepsGamma1 p σ, β = (γ : Matrix (Fin 2) (Fin 2) ℤ) * r :=
  CongruenceSubgroup.exists_mem_Gamma1_mul_eq hp hpN hσ hσp hβ

#check @CongruenceSubgroup.heckeRepsGamma1_eq_of_mul_eq

-- There are `p + 1` representatives.
example (p : ℕ) (hp : p.Prime) (σ : SL(2, ℤ)) :
    (CongruenceSubgroup.heckeRepsGamma1 p σ).card = p + 1 :=
  CongruenceSubgroup.card_heckeRepsGamma1 hp σ

-- Stein's Lemma 8.6 for `n = p`, as one statement.
#check @CongruenceSubgroup.heckeSetGamma1_eq_iUnion
