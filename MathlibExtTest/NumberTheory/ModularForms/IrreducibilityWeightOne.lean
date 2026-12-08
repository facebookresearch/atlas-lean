/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.IrreducibilityWeightOne

open CongruenceSubgroup ModularFormClass MetaMathlibExt.IrreducibilityWeightOne

-- `|u + v|² = 2 + 2 Re (u / v)` on the unit circle, at `u = v = 1`.
example : ‖(1 : ℂ) + 1‖ ^ 2 = 2 + 2 * ((1 : ℂ) / 1).re :=
  norm_add_sq_of_norm_eq_one (by simp) (by simp)

-- `Rankin511` applied to a nonzero weight-one cusp form with Nebentypus `ε` and Hecke eigenvalues
-- `a p`, `p ∤ N`: the series `∑_{p ∤ N} |a_p|² p^{-s}` converges at `s = 2`, and it is eventually
-- at most `log (1/(s-1)) + C` as `s → 1⁺`.
example (hR : Rankin511) {N : ℕ} [NeZero N] (ε : DirichletCharacter ℂ N)
    (f : ModularForm (Gamma1 N) 1) (hcusp : ∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) (hf0 : f ≠ 0)
    (hfε : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) :
    (Summable fun p : {p : ℕ // p.Prime ∧ ¬p ∣ N} ↦ ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 : ℝ))) ∧
      ∃ C : ℝ, ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Ioi 1),
        ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-x) ≤
          -Real.log (x - 1) + C :=
  ⟨(hR N ε f hcusp hf0 hfε a ha).1 2 one_lt_two, (hR N ε f hcusp hf0 hfε a ha).2⟩
