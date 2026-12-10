/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleZeta.OkounkovSpan
public import MathlibExt.NumberTheory.MultipleZeta.TBZToSZ
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination


/-!
# The Takeyama–Bradley–Zhao spanning theorem

General numerator polynomials are reduced by division by `X - 1` to powers of
`X`, uniformly in the finite cutoff. This expresses general qMZVs in the span
of admissible Schlesinger–Zudilin values; their public translation then gives
admissible Takeyama–Bradley–Zhao values. Zero weights and zero tail indices are
included, while the first numerator's constant coefficient must vanish.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Proposition 6 (`integers-2024-A6-prop-6`).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

private noncomputable def szCutoffSpan (first : Bool) : Submodule ℚ (ℕ → ℚ⟦X⟧) :=
  Submodule.span ℚ {f | ∃ w : List ℕ,
    (first = true → ∀ a ∈ w.head?, 1 ≤ a) ∧ f = szQMZVPartial w}

private noncomputable def szPrepend (a : ℕ) :
    (ℕ → ℚ⟦X⟧) →ₗ[ℚ] (ℕ → ℚ⟦X⟧) where
  toFun f M := ∑ m ∈ Finset.Ioo 0 M,
    (X ^ m * (1 - X ^ m)⁻¹) ^ a * f m
  map_add' f g := by ext M; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext M; simp [Finset.smul_sum]

private theorem szPrepend_mem (first : Bool) (a : ℕ) (ha : first = true → 1 ≤ a)
    (f : ℕ → ℚ⟦X⟧) (hf : f ∈ szCutoffSpan false) : szPrepend a f ∈ szCutoffSpan first := by
  have h : szCutoffSpan false ≤ (szCutoffSpan first).comap (szPrepend a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, _, rfl⟩
    exact Submodule.subset_span ⟨a :: w, by simpa using ha, rfl⟩
  exact h hf

open Polynomial in
private theorem numerator_division (k : ℕ) (Q : ℚ[X]) (hQ : Q.natDegree ≤ k + 1) :
    ∃ R : ℚ[X], Q = Polynomial.C (Q.eval 1) * Polynomial.X ^ (k + 1) + (Polynomial.X - 1) * R ∧
      R.natDegree ≤ k ∧ (Q.coeff 0 = 0 → R.coeff 0 = 0) := by
  have hd : Polynomial.X - Polynomial.C 1 ∣
      Q - Polynomial.C (Q.eval 1) * Polynomial.X ^ (k + 1) := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot]
  obtain ⟨R, hR⟩ := hd
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [map_one] at hR
    rw [← hR]
    ring
  · by_cases hzero : R = 0
    · simp [hzero]
    have htop : (Polynomial.C (Q.eval 1) * Polynomial.X ^ (k + 1)).natDegree ≤ k + 1 := by
      simpa only [natDegree_X_pow] using
        natDegree_C_mul_le (Q.eval 1) (Polynomial.X ^ (k + 1) : ℚ[X])
    have hb := natDegree_sub_le_of_le hQ htop
    rw [hR, natDegree_mul (X_sub_C_ne_zero _) hzero, natDegree_X_sub_C] at hb
    omega
  · intro h0
    have he := congrArg (Polynomial.eval 0) hR
    have hQ0 : Q.eval 0 = 0 := by simpa only [coeff_zero_eq_eval_zero] using h0
    simpa [hQ0, coeff_zero_eq_eval_zero, eq_comm] using he

private theorem numerator_weight_split (k m : ℕ) (hm : 0 < m) (Q R : Polynomial ℚ)
    (hQ : Q = Polynomial.C (Q.eval 1) * Polynomial.X ^ (k + 1) +
      (Polynomial.X - 1) * R) :
    Polynomial.aeval (X ^ m : ℚ⟦X⟧) Q * ((1 - X ^ m)⁻¹) ^ (k + 1) =
      Q.eval 1 • (X ^ m * (1 - X ^ m)⁻¹) ^ (k + 1) -
        Polynomial.aeval (X ^ m : ℚ⟦X⟧) R * ((1 - X ^ m)⁻¹) ^ k := by
  have hInv := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧) ^ m) (by simp [hm.ne'])
  have hc : (X ^ m - 1 : ℚ⟦X⟧) * (1 - X ^ m)⁻¹ = -1 := by
    rw [← neg_sub, neg_mul, hInv]
  conv_lhs => rw [hQ]
  rw [map_add, map_mul, map_mul, map_sub, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, map_one, add_mul, Algebra.smul_def, mul_pow]
  linear_combination (Polynomial.aeval (X ^ m : ℚ⟦X⟧) R * ((1 - X ^ m)⁻¹) ^ k) * hc

private theorem numerator_mem (first : Bool) (k : ℕ) (Q : Polynomial ℚ)
    (hQ : Q.natDegree ≤ k) (h0 : first = true → Q.coeff 0 = 0)
    (f : ℕ → ℚ⟦X⟧) (hf : f ∈ szCutoffSpan false) :
    (fun M => ∑ m ∈ Finset.Ioo 0 M,
      Polynomial.aeval (X ^ m : ℚ⟦X⟧) Q * ((1 - X ^ m)⁻¹) ^ k * f m) ∈
      szCutoffSpan first := by
  induction k generalizing Q with
  | zero =>
    have he := Polynomial.eq_C_of_natDegree_le_zero hQ
    rw [he]
    cases first with
    | false =>
      have h := (szCutoffSpan false).smul_mem (Q.coeff 0)
        (szPrepend_mem false 0 (by simp) f hf)
      convert h using 1
      ext M
      simp [szPrepend, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
    | true =>
      simp only [h0 rfl, map_zero, zero_mul, Finset.sum_const_zero]
      exact Submodule.zero_mem _
  | succ k ih =>
    obtain ⟨R, he, hR, hR0⟩ := numerator_division k Q hQ
    have hsplit : (fun M => ∑ m ∈ Finset.Ioo 0 M,
        Polynomial.aeval (X ^ m : ℚ⟦X⟧) Q * ((1 - X ^ m)⁻¹) ^ (k + 1) * f m) =
        Q.eval 1 • szPrepend (k + 1) f -
          (fun M => ∑ m ∈ Finset.Ioo 0 M,
            Polynomial.aeval (X ^ m : ℚ⟦X⟧) R * ((1 - X ^ m)⁻¹) ^ k * f m) := by
      funext M
      simp only [Pi.sub_apply, Pi.smul_apply, szPrepend, LinearMap.coe_mk,
        AddHom.coe_mk, Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      rw [numerator_weight_split k m (Finset.mem_Ioo.mp hm).1 Q R he,
        sub_mul, smul_mul_assoc]
    rw [hsplit]
    exact (szCutoffSpan first).sub_mem
      ((szCutoffSpan first).smul_mem _ (szPrepend_mem first (k + 1) (by omega) f hf))
      (ih R hR (fun ht => hR0 (h0 ht)))

private theorem general_cutoff_mem (w : List (ℕ × Polynomial ℚ))
    (hw : ∀ p ∈ w, p.2.natDegree ≤ p.1) (first : Bool)
    (h0 : first = true → ∀ p ∈ w.head?, p.2.coeff 0 = 0) :
    qMZVPartial w ∈ szCutoffSpan first := by
  induction w generalizing first with
  | nil => exact Submodule.subset_span ⟨[], by simp, rfl⟩
  | cons p w ih =>
    obtain ⟨k, Q⟩ := p
    exact numerator_mem first k Q (hw _ (List.mem_cons_self ..))
      (fun ht => h0 ht (k, Q) (by simp)) _
      (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) false (by simp))

private theorem translation_spec (k : List ℕ) (w : List (Option ℕ))
    (hw : szToTBZ k w ≠ 0) :
    (∀ b ∈ w, ∀ j ∈ b, 1 ≤ j) ∧
      ((∀ a ∈ k.head?, 1 ≤ a) → w.head? ≠ some (some 1)) := by
  induction k generalizing w with
  | nil =>
    cases w with
    | nil => simp
    | cons b w => exact (hw (szToTBZ_apply [] (b :: w))).elim
  | cons a k ih =>
    rw [szToTBZ_apply] at hw
    cases w with
    | nil => exact (hw rfl).elim
    | cons b w =>
      have ht : szToTBZ k w ≠ 0 := fun h => hw (by simp [h])
      have hb : ∀ j ∈ b, 1 ≤ j := by
        cases b with
        | none => simp
        | some j =>
          intro l hl
          have hj : l = j := by simpa [eq_comm] using hl
          subst l
          by_contra! hz
          have hj0 : j = 0 := by omega
          subst j
          exact hw (by by_cases ha : a = 0 <;> simp [ha])
      refine ⟨List.forall_mem_cons.mpr ⟨hb, (ih w ht).1⟩, ?_⟩
      intro ha hhead
      have hap : a ≠ 0 := by have := ha a (by simp); omega
      have hb1 : b = some 1 := by simpa using hhead
      subst b
      exact hw (by simp [hap])

private theorem sz_mem_tbz_span (k : List ℕ) (hk : ∀ a ∈ k.head?, 1 ≤ a) :
    szQMZV k ∈ Submodule.span ℚ {f | ∃ w : List (Option ℕ),
      (∀ b ∈ w, ∀ j ∈ b, 1 ≤ j) ∧ w.head? ≠ some (some 1) ∧ f = tbzQMZV w} := by
  rw [szQMZV_eq_sum_tbzQMZV_szToTBZ k hk, Finsupp.sum]
  apply Submodule.sum_mem
  intro w hw
  obtain ⟨hletters, hhead⟩ := translation_spec k w (Finsupp.mem_support_iff.mp hw)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hletters, hhead hk, rfl⟩)

/-- **The Takeyama–Bradley–Zhao model spans $\mathcal{Z}_q$.** Let $\overline{\mathbb{N}}$
consist of the positive integers and one further symbol $\bar 1$. The space
$\mathcal{Z}_q = \mathcal{Z}_{q,0}$ equals the $\mathbb{Q}$-linear span of the TBZ-qMZVs
$\zeta_q^{\mathrm{TBZ}}(k_1, \dots, k_r)$ over all $r \ge 0$ and all
$k_1, \dots, k_r \in \overline{\mathbb{N}}$ with $k_1 \ne 1$ when $r \ge 1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Proposition 6 (`integers-2024-A6-prop-6`). -/
public theorem qMZVSpace_zero_eq_span_tbzQMZV :
    qMZVSpace 0 = Submodule.span ℚ {f | ∃ k : List (Option ℕ),
        (∀ j ∈ k, ∀ kⱼ ∈ j, 1 ≤ kⱼ) ∧ k.head? ≠ some (some 1) ∧ f = tbzQMZV k} := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, h0, rfl⟩
    have hm := general_cutoff_mem w (by simpa using hw) true (fun _ => h0)
    obtain ⟨l, hl⟩ := (Finsupp.mem_span_iff_linearCombination ℚ _ _).mp hm
    have heq : qMZV w = ∑ f ∈ l.support,
        l f • PowerSeries.mk (fun N => coeff N (f.val (N + 1))) := by
      ext N
      rw [coeff_qMZV_eq_coeff_partial w h0 (Nat.lt_succ_self N), ← hl]
      simp [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [heq]
    apply Submodule.sum_mem
    intro f _
    apply Submodule.smul_mem
    obtain ⟨v, hv, hfv⟩ := f.property
    have hd : PowerSeries.mk (fun N => coeff N (f.val (N + 1))) = szQMZV v := by
      ext N
      simp only [coeff_mk, hfv, coeff_szQMZV_eq_coeff_partial]
    rw [hd]
    exact sz_mem_tbz_span v (hv rfl)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, hhead, rfl⟩
    apply Submodule.subset_span
    refine ⟨w.map tbzLetter, ?_, ?_, rfl⟩
    · intro p hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
      cases b with
      | none => simp [tbzLetter]
      | some j => simp [tbzLetter]
    · cases w with
      | nil => simp
      | cons b w =>
        cases b with
        | none => simp [tbzLetter]
        | some j =>
          have hj := hw (some j) (by simp) j (by simp)
          have hne : j ≠ 1 := by simpa using hhead
          have hp : j - 1 ≠ 0 := by omega
          simp [tbzLetter, Polynomial.coeff_X_pow, Ne.symm hp]

end

end MetaMathlibExt
