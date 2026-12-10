/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
public import MathlibExt.NumberTheory.MultipleZeta.OkounkovSpan
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination

/-!
# Ohno–Okuda–Zudilin spanning sets

`MetaMathlibExt.qMZVSpace_eq_span_oozQMZV` identifies the two general qMZV spaces
with their OOZ spans. Polynomial division lowers denominator weights uniformly
in the finite cutoff, preserving the first numerator’s zero constant term.

## Main results

* `MetaMathlibExt.qMZVSpace_eq_span_oozQMZV`.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Proposition 10 (`integers-2024-A6-prop-10`).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

private noncomputable def basicNumerator (first : Bool) : Polynomial ℚ :=
  if first then Polynomial.X else 1

private noncomputable def oozData (first : Bool) : List ℕ → List (ℕ × Polynomial ℚ)
  | [] => []
  | a :: w => (a, basicNumerator first) :: w.map (fun b => (b, 1))

private noncomputable def cutoffSpan (d : ℕ) (first : Bool) :
    Submodule ℚ (ℕ → ℚ⟦X⟧) :=
  Submodule.span ℚ {f | ∃ w : List ℕ,
    (∀ a ∈ w, d ≤ a) ∧ (first = true → ∀ a ∈ w.head?, d + 1 ≤ a) ∧
      f = qMZVPartial (oozData first w)}

private noncomputable def prepend (first : Bool) (k : ℕ) :
    (ℕ → ℚ⟦X⟧) →ₗ[ℚ] (ℕ → ℚ⟦X⟧) where
  toFun f M := ∑ m ∈ Finset.Ioo 0 M,
    Polynomial.aeval (X ^ m : ℚ⟦X⟧) (basicNumerator first) *
      ((1 - X ^ m)⁻¹) ^ k * f m
  map_add' f g := by ext M; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext M; simp [Finset.smul_sum]

private theorem prepend_mem (d k : ℕ) (first : Bool) (hk : d ≤ k)
    (hfirst : first = true → d + 1 ≤ k) (f : ℕ → ℚ⟦X⟧)
    (hf : f ∈ cutoffSpan d false) : prepend first k f ∈ cutoffSpan d first := by
  have h : cutoffSpan d false ≤ (cutoffSpan d first).comap (prepend first k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, _, rfl⟩
    refine Submodule.subset_span ⟨k :: w, ?_, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨hk, hw⟩
    · simpa using hfirst
    · ext M
      cases w <;> simp [prepend, oozData, basicNumerator, qMZVPartial_cons]
  exact h hf

open Polynomial in
private theorem divide_basic (first : Bool) (Q : ℚ[X]) (hdeg : 0 < Q.natDegree)
    (h0 : first = true → Q.coeff 0 = 0) :
    ∃ R : ℚ[X], Q = Polynomial.C (Q.eval 1) * basicNumerator first + (Polynomial.X - 1) * R ∧
      (R = 0 ∨ R.natDegree < Q.natDegree) ∧ (first = true → R.coeff 0 = 0) := by
  have hd : Polynomial.X - Polynomial.C 1 ∣ Q - Polynomial.C (Q.eval 1) * basicNumerator first := by
    apply dvd_iff_isRoot.mpr
    cases first <;> simp [IsRoot, basicNumerator]
  obtain ⟨R, hR⟩ := hd
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [map_one] at hR
    rw [← hR]
    ring
  · by_cases hz : R = 0
    · exact Or.inl hz
    · right
      have hb : (Polynomial.C (Q.eval 1) * basicNumerator first).natDegree ≤ Q.natDegree := by
        apply (natDegree_C_mul_le _ _).trans
        cases first <;> simp [basicNumerator]; omega
      have he := natDegree_sub_le_of_le (le_refl Q.natDegree) hb
      rw [hR, natDegree_mul (X_sub_C_ne_zero _) hz, natDegree_X_sub_C] at he
      omega
  · intro ht
    subst first
    have he := congrArg (Polynomial.eval 0) hR
    simpa [basicNumerator, ← coeff_zero_eq_eval_zero, h0 rfl, eq_comm] using he

private theorem numerator_in_span (d k : ℕ) (first : Bool) (Q : Polynomial ℚ)
    (hdeg : Q.natDegree + d ≤ k) (h0 : first = true → Q.coeff 0 = 0)
    (f : ℕ → ℚ⟦X⟧) (hf : f ∈ cutoffSpan d false) :
    (fun M => ∑ m ∈ Finset.Ioo 0 M,
      Polynomial.aeval (X ^ m : ℚ⟦X⟧) Q * ((1 - X ^ m)⁻¹) ^ k * f m) ∈
        cutoffSpan d first := by
  induction k generalizing Q with
  | zero =>
    have he := Polynomial.eq_C_of_natDegree_le_zero (by omega : Q.natDegree ≤ 0)
    rw [he]
    cases first with
    | false =>
      have h := (cutoffSpan d false).smul_mem (Q.coeff 0)
        (prepend_mem d 0 false (by omega) (by simp) f hf)
      convert h using 1
      funext M
      simp [prepend, basicNumerator, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
    | true =>
      simp only [h0 rfl, map_zero, zero_mul, Finset.sum_const_zero]
      exact Submodule.zero_mem _
  | succ k ih =>
    by_cases hz : Q.natDegree = 0
    · have he := Polynomial.eq_C_of_natDegree_le_zero hz.le
      rw [he]
      cases first with
      | false =>
        have h := (cutoffSpan d false).smul_mem (Q.coeff 0)
          (prepend_mem d (k + 1) false (by omega) (by simp) f hf)
        convert h using 1
        funext M
        simp [prepend, basicNumerator, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum, mul_assoc]
      | true =>
        simp only [h0 rfl, map_zero, zero_mul, Finset.sum_const_zero]
        exact Submodule.zero_mem _
    · obtain ⟨R, he, hR, hR0⟩ := divide_basic first Q (by omega) h0
      have hrdeg : R.natDegree + d ≤ k := by
        rcases hR with rfl | hR
        · simp only [Polynomial.natDegree_zero]; omega
        · omega
      have hsplit : (fun M => ∑ m ∈ Finset.Ioo 0 M,
          Polynomial.aeval (X ^ m : ℚ⟦X⟧) Q * ((1 - X ^ m)⁻¹) ^ (k + 1) * f m) =
          Q.eval 1 • prepend first (k + 1) f -
            (fun M => ∑ m ∈ Finset.Ioo 0 M,
              Polynomial.aeval (X ^ m : ℚ⟦X⟧) R * ((1 - X ^ m)⁻¹) ^ k * f m) := by
        funext M
        simp only [Pi.sub_apply, Pi.smul_apply, prepend, LinearMap.coe_mk,
          AddHom.coe_mk, Finset.smul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m hm
        have hInv := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧) ^ m)
          (by simp [(Finset.mem_Ioo.mp hm).1.ne'])
        have hc : (X ^ m - 1 : ℚ⟦X⟧) * (1 - X ^ m)⁻¹ = -1 := by
          rw [← neg_sub, neg_mul, hInv]
        conv_lhs => rw [he]
        rw [map_add, map_mul, map_mul, map_sub, Polynomial.aeval_C,
          Polynomial.aeval_X, map_one, Algebra.smul_def]
        linear_combination
          (Polynomial.aeval (X ^ m : ℚ⟦X⟧) R * ((1 - X ^ m)⁻¹) ^ k * f m) * hc
      rw [hsplit]
      exact (cutoffSpan d first).sub_mem
        ((cutoffSpan d first).smul_mem _
          (prepend_mem d (k + 1) first (by omega) (by omega) f hf))
        (ih R hrdeg hR0)

private theorem word_in_span (d : ℕ) (w : List (ℕ × Polynomial ℚ))
    (hw : ∀ p ∈ w, p.2.natDegree + d ≤ p.1) (first : Bool)
    (h0 : first = true → ∀ p ∈ w.head?, p.2.coeff 0 = 0) :
    qMZVPartial w ∈ cutoffSpan d first := by
  induction w generalizing first with
  | nil => exact Submodule.subset_span ⟨[], by simp, by simp, rfl⟩
  | cons p w ih =>
    obtain ⟨k, Q⟩ := p
    exact numerator_in_span d k first Q (hw _ (List.mem_cons_self ..))
      (fun ht => h0 ht (k, Q) (by simp)) _
      (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) false (by simp))

private theorem data_value (w : List ℕ) : qMZV (oozData true w) = oozQMZV w := by
  have ht (v : List ℕ) (M : ℕ) :
      qMZVPartial (v.map (fun a => (a, (1 : Polynomial ℚ)))) M = oozQMZVPartial v M := by
    induction v generalizing M with
    | nil => rfl
    | cons a v ih => simp [qMZVPartial, oozQMZVPartial, ih]
  cases w with
  | nil => rfl
  | cons a w =>
    ext N
    simp [oozData, basicNumerator, qMZV, oozQMZV, ht]

private theorem span_equality (d : ℕ) :
    qMZVSpace d = Submodule.span ℚ {f | ∃ w : List ℕ,
      (∀ a ∈ w, d ≤ a) ∧ (∀ a ∈ w.head?, d + 1 ≤ a) ∧ f = oozQMZV w} := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, h0, rfl⟩
    have hm := word_in_span d w hw true (fun _ => h0)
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
    obtain ⟨v, hv, hh, hfv⟩ := f.property
    have hd : PowerSeries.mk (fun N => coeff N (f.val (N + 1))) = oozQMZV v := by
      rw [← data_value v]
      ext N
      rw [coeff_qMZV_eq_coeff_partial (oozData true v) (by
        cases v <;> simp [oozData, basicNumerator]) (Nat.lt_succ_self N)]
      simp only [coeff_mk, hfv]
    rw [hd]
    exact Submodule.subset_span ⟨v, hv, hh rfl, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, hh, rfl⟩
    apply Submodule.subset_span
    refine ⟨oozData true w, ?_, ?_, (data_value w).symm⟩
    · cases w with
      | nil => simp [oozData]
      | cons a w =>
        simp only [oozData, List.forall_mem_cons]
        refine ⟨?_, ?_⟩
        · simp only [basicNumerator, ↓reduceIte, Polynomial.natDegree_X]
          have := hh a (by simp)
          omega
        · intro p hp
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
          simpa using hw b (List.mem_cons_of_mem _ hb)
    · cases w <;> simp [oozData, basicNumerator]

/-- **Spanning sets of Ohno–Okuda–Zudilin qMZVs.** Let $\mathcal{Z}_{q,1}$ and $\mathcal{Z}_q$ be
the spaces $\mathcal{Z}_{q,d}$ of general qMZVs for $d = 1$ and $d = 0$. Then (i)
$\mathcal{Z}_{q,1}$ is the $\mathbb{Q}$-span of the Ohno–Okuda–Zudilin qMZVs
$\zeta_q^{\mathrm{OOZ}}(k_1, \dots, k_r)$ over all indices of natural numbers with $k_i \ge 1$ for
every $i$ and $k_1 \ge 2$ when $r \ge 1$; and (ii) $\mathcal{Z}_q$ is the $\mathbb{Q}$-span of the
$\zeta_q^{\mathrm{OOZ}}(k_1, \dots, k_r)$ over all indices of natural numbers with $k_1 \ge 1$
when $r \ge 1$. Both spanning sets contain the empty index, with
$\zeta_q^{\mathrm{OOZ}}(\varnothing) = 1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Proposition 10 (`integers-2024-A6-prop-10`). -/
public theorem qMZVSpace_eq_span_oozQMZV :
    qMZVSpace 1 = Submodule.span ℚ {f | ∃ k : List ℕ,
        (∀ kᵢ ∈ k, 1 ≤ kᵢ) ∧ (∀ k₁ ∈ k.head?, 2 ≤ k₁) ∧ f = oozQMZV k} ∧
      qMZVSpace 0 = Submodule.span ℚ {f | ∃ k : List ℕ,
        (∀ k₁ ∈ k.head?, 1 ≤ k₁) ∧ f = oozQMZV k}
    := by
  refine ⟨span_equality 1, ?_⟩
  simpa using span_equality 0

end

end MetaMathlibExt
