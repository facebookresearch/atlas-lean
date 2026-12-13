/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.InterpolationGeneratorHeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two distinct interpolation nodes

At zero impose $p(0)=0$ and at one impose $p(1)+q(1)=0$. The pairs $(X,-1)$ and
$(0,X-1)$ have complementary heights and generate the solutions. Multiplying the second
one by $X$ still gives an interpolant but destroys generation.
-/

open Polynomial

namespace Polynomial.PairInterpolation.Examples

private abbrev R := ℂ[X]
private abbrev V := R × R
private noncomputable def z : Fin 2 → ℂ := ![0, 1]
private noncomputable def K := solutions z (fun _ ↦ 1) z
private noncomputable def r : V := (X, -1)
private noncomputable def s : V := (0, X - 1)

private lemma nodes : Function.Injective z := by
  intro i j e; fin_cases i <;> fin_cases j <;> simp_all [z]

private lemma mem_iff (v : V) : v ∈ K ↔ v.1.eval 0 = 0 ∧ v.1.eval 1 + v.2.eval 1 = 0 := by
  change (∀ j, 1 * v.1.eval (z j) + z j * v.2.eval (z j) = 0) ↔ _
  constructor
  · intro h; exact ⟨by simpa [z] using h 0, by simpa [z] using h 1⟩
  · intro h j; fin_cases j <;> simp [z, h.1, h.2]

private lemma spanning (v : V) : v ∈ K ↔ ∃ A B : R, v = A • r + B • s := by
  constructor
  · intro hv; obtain ⟨v0, v1⟩ := (mem_iff _).mp hv
    obtain ⟨A, e⟩ := (dvd_iff_isRoot.mpr v0 : X - C 0 ∣ v.1)
    simp only [map_zero, sub_zero] at e
    have root : (v.2 + A).eval 1 = 0 := by simpa [e, add_comm] using v1
    obtain ⟨B, f⟩ := (dvd_iff_isRoot.mpr root : X - C 1 ∣ v.2 + A)
    rw [map_one] at f
    refine ⟨A, B, Prod.ext ?_ ?_⟩
    · simpa [r, s, smul_eq_mul, mul_comm] using e
    · change v.2 = A * -1 + B * (X - 1); rw [mul_neg_one, mul_comm B, ← f]; ring
  · rintro ⟨A, B, rfl⟩; apply K.add_mem
    · exact K.smul_mem A ((mem_iff r).mpr (by simp [r]))
    · exact K.smul_mem B ((mem_iff s).mpr (by simp [s]))

example : height r = 2 ∧ height s = 3 ∧ ∀ v, v ∈ K ↔ ∃ A B : R, v = A • r + B • s := by
  refine ⟨?_, ?_, spanning⟩
  · norm_num [height, r]
  · rw [s, height]
    change max (⊥ + ⊥ : WithBot ℕ) ((X - 1 : R).degree + (X - 1 : R).degree + 1) = _
    rw [show (X - 1 : R).degree = 1 by simpa using (degree_X_sub_C (1 : ℂ))]; norm_num

private lemma lower (v : V) (hv : v ∈ K) (hne : v ≠ 0) : (2 : WithBot ℕ) ≤ height v := by
  by_contra! h
  obtain ⟨hp, hq⟩ := max_lt_iff.mp h
  have small (f : R) (hf : f.degree + f.degree < 2) : f = C (f.coeff 0) := by
    by_cases fz : f = 0
    · simp [fz]
    · rw [degree_eq_natDegree fz] at hf
      have hd : f.natDegree + f.natDegree < 2 := by exact_mod_cast hf
      exact eq_C_of_natDegree_eq_zero (by omega)
  have pe := small v.1 hp
  have qe := small v.2 (lt_of_le_of_lt (show v.2.degree + v.2.degree ≤ _ by
    exact le_add_of_nonneg_right (by norm_num : (0 : WithBot ℕ) ≤ 1)) hq)
  obtain ⟨e, f⟩ := (mem_iff v).mp hv
  rw [pe, eval_C] at e; rw [pe, qe, eval_C, eval_C, e, zero_add] at f
  exact hne (Prod.ext (pe.trans (by rw [e, map_zero]; rfl)) (qe.trans (by rw [f, map_zero]; rfl)))

example : Module.finrank ℂ (V ⧸ K.restrictScalars ℂ) = 2 ∧
    ∃ u v : V, height u = 2 ∧ height v = 3 ∧
      ∀ x, x ∈ K ↔ ∃! c : V, x = c.1 • u + c.2 • v := by
  obtain ⟨dim, ⟨u, v, hu, hv⟩, allPairs⟩ :=
    complementary_generator_heights z (fun _ ↦ 1) z nodes (fun _ ↦ Or.inl one_ne_zero)
  obtain ⟨k, l, order, sum, h, g, coords, _⟩ := allPairs u v hu hv
  have bound := lower u hu.1 hu.2.1; rw [h] at bound
  have lo : 2 ≤ k := by exact_mod_cast bound
  obtain rfl : k = 2 := by omega
  obtain rfl : l = 3 := by omega
  exact ⟨dim, u, v, h, g, coords⟩

private lemma not_spanned : ¬∃ A B : R, s = A • r + B • ((X : R) • s) := by
  rintro ⟨A, B, e⟩
  have p := congrArg Prod.fst e
  have q := congrArg Prod.snd e
  have product : A * X = 0 := by simpa only [s, r, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul, mul_zero, add_zero] using p.symm
  have az := (mul_eq_zero.mp product).resolve_right X_ne_zero
  rw [az] at q
  have atZero := congrArg (Polynomial.eval (0 : ℂ)) q
  norm_num [s, r, smul_eq_mul] at atZero

example : (X : R) • s ∈ K ∧ ¬∃ A B : R, s = A • r + B • ((X : R) • s) :=
  ⟨K.smul_mem _ ((mem_iff s).mpr (by simp [s])), not_spanned⟩

end Polynomial.PairInterpolation.Examples
