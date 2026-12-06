/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinWeightTwoBasis

#check @ModularForm.typeSubmodule_eq_bot_of_ne
#check @EisensteinSeries.typeSubmodule_two_eq_sup
#check @EisensteinSeries.linearIndependent_mkQ_eisensteinTwo

open CongruenceSubgroup EisensteinSeries ModularForm

/-! ### Characters of the wrong parity -/

-- An odd character `χ` modulo `N` (`χ (-1) = -1`), weight two: the space is zero.
example (N : ℕ) (χ : DirichletCharacter ℂ N) (hχ : χ (-1) = -1) :
    typeSubmodule N 2 χ = ⊥ :=
  typeSubmodule_eq_bot_of_ne (by rw [hχ]; norm_num)

-- `N = 3`, an odd character `χ` modulo `3`: a form with nebentypus `χ` is zero.
example (χ : DirichletCharacter ℂ 3) (hχ : χ (-1) = -1) (f : ModularForm (Gamma1 3) 2)
    (hf : f ∈ typeSubmodule 3 2 χ) : f = 0 := by
  rwa [typeSubmodule_eq_bot_of_ne (by rw [hχ]; norm_num), Submodule.mem_bot] at hf

-- The trivial character modulo `N` in weight one (`1 (-1) = 1 ≠ (-1) ^ 1`): the space is zero.
example (N : ℕ) : typeSubmodule N 1 (1 : DirichletCharacter ℂ N) = ⊥ :=
  typeSubmodule_eq_bot_of_ne (by rw [MulChar.one_apply isUnit_one.neg]; norm_num)

/-! ### The decomposition -/

-- `N = 1`, `χ = 1`: no triple has `(u, v) ≠ (1, 1)` (as `u, v ∣ 1`) and no `t` has `1 < t ∣ 1`,
-- so every modular form of weight two for `Γ₁(1)` with trivial nebentypus is a cusp form.
example : typeSubmodule 1 2 (1 : DirichletCharacter ℂ 1) ≤ cuspFormSubmodule (Gamma1 1) 2 := by
  have : IsEmpty {T : CharacterTriple 1 (1 : DirichletCharacter ℂ 1) //
      ¬ (T.u = 1 ∧ T.v = 1)} :=
    ⟨fun T ↦ T.2 ⟨Nat.dvd_one.mp T.1.u_dvd, Nat.dvd_one.mp T.1.v_dvd⟩⟩
  have : IsEmpty {t : ℕ // 1 < t ∧ t ∣ 1 ∧ (1 : DirichletCharacter ℂ 1) = 1} :=
    ⟨fun t ↦ absurd (Nat.le_of_dvd one_pos t.2.2.1) (not_le.mpr t.2.1)⟩
  have h := typeSubmodule_two_eq_sup 1 (1 : DirichletCharacter ℂ 1)
  rw [Set.range_eq_empty, Set.range_eq_empty, Submodule.span_empty, sup_bot_eq, sup_bot_eq] at h
  exact h.le.trans inf_le_right

-- `N = 2`, `χ = 1`, `t = 2` (`1 < t`, `t ∣ N`): the trivial form lies in the Eisenstein part of
-- the decomposition of `typeSubmodule 2 2 1`.
example : eisensteinTwoTrivial 2 (dvd_refl 2) ∈ typeSubmodule 2 2 (1 : DirichletCharacter ℂ 2) := by
  rw [typeSubmodule_two_eq_sup]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨2, by norm_num, dvd_refl 2, rfl⟩, rfl⟩)

-- `N = 3`, a character `χ ≠ 1` modulo `3`: the index of the trivial forms is empty, so the
-- decomposition has no trivial part.
example (χ : DirichletCharacter ℂ 3) (hχ : χ ≠ 1) :
    typeSubmodule 3 2 χ = typeSubmodule 3 2 χ ⊓ cuspFormSubmodule (Gamma1 3) 2 ⊔
      Submodule.span ℂ (Set.range fun T : {T : CharacterTriple 3 χ // ¬ (T.u = 1 ∧ T.v = 1)} ↦
        eisensteinTwoCharacter T.1) := by
  have : IsEmpty {t : ℕ // 1 < t ∧ t ∣ 3 ∧ χ = 1} := ⟨fun t ↦ hχ t.2.2.2⟩
  have h := typeSubmodule_two_eq_sup 3 χ
  rwa [Set.range_eq_empty (fun t : {t : ℕ // 1 < t ∧ t ∣ 3 ∧ χ = 1} ↦
    eisensteinTwoTrivial 3 t.2.2.1), Submodule.span_empty, sup_bot_eq] at h

-- `χ = 1`, `t = 1`: the index of the trivial forms excludes `t = 1` (it requires `1 < t`); the
-- form `eisensteinTwoTrivial N (one_dvd N)` has every coefficient of positive index zero
-- (`σ₁(n) - 1 · σ₁(n / 1) = 0`, `n ≥ 1`).
example (N : ℕ) [NeZero N] (t : {t : ℕ // 1 < t ∧ t ∣ N ∧ (1 : DirichletCharacter ℂ N) = 1}) :
    t.1 ≠ 1 :=
  t.2.1.ne'

example (N : ℕ) [NeZero N] {n : ℕ} (hn : n ≠ 0) :
    ModularFormClass.qCoeff (eisensteinTwoTrivial N (one_dvd N)) n = 0 := by
  rw [qCoeff_eisensteinTwoTrivial N (one_dvd N) hn]
  simp

/-! ### Independence modulo cusp forms -/

-- `N = 4`, `χ = 1` (even), `t = 2` (`1 < t`, `t ∣ 4`): the trivial form is not a cusp form.
example : eisensteinTwoTrivial 4 (t := 2) (by norm_num) ∉ cuspFormSubmodule (Gamma1 4) 2 := by
  have h := (linearIndependent_mkQ_eisensteinTwo 4 (χ := (1 : DirichletCharacter ℂ 4))
    (MulChar.one_apply isUnit_one.neg)).ne_zero (Sum.inr ⟨2, by norm_num, by norm_num, rfl⟩)
  simpa [Submodule.Quotient.mk_eq_zero] using h

-- `N = 4`, `χ = 1` (even): the trivial forms (`t = 2` and `t = 4`) are linearly independent
-- modulo cusp forms.
example : LinearIndependent ℂ fun t : {t : ℕ // 1 < t ∧ t ∣ 4 ∧ (1 : DirichletCharacter ℂ 4) = 1} ↦
    (cuspFormSubmodule (Gamma1 4) 2).mkQ (eisensteinTwoTrivial 4 t.2.2.1) :=
  (linearIndependent_mkQ_eisensteinTwo 4 (MulChar.one_apply isUnit_one.neg)).comp Sum.inr
    Sum.inr_injective

-- `N ≥ 1`, `χ` even (`χ (-1) = 1`), a triple `T` with `(u, v) ≠ (1, 1)`: the form
-- `eisensteinTwoCharacter T` is not a cusp form.
example (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ (-1) = 1)
    (T : CharacterTriple N χ) (hT : ¬ (T.u = 1 ∧ T.v = 1)) :
    eisensteinTwoCharacter T ∉ cuspFormSubmodule (Gamma1 N) 2 := by
  have h := (linearIndependent_mkQ_eisensteinTwo N hχ).ne_zero (Sum.inl ⟨T, hT⟩)
  simpa [Submodule.Quotient.mk_eq_zero] using h
