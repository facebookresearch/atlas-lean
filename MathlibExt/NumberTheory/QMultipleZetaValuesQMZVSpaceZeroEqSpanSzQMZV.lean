/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
public import MathlibExt.NumberTheory.MultipleZeta.OkounkovSpan
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanTbzQMZV


/-!
# The Schlesinger–Zudilin spanning theorem

## Main results

* `MetaMathlibExt.qMZVSpace_zero_eq_span_szQMZV` identifies the space of general
  qMZVs with the span of SZ values with positive first entry, including the
  empty index, and proves closure under the formal Euler derivative.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Proposition 3 (`integers-2024-A6-prop-3`).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

private theorem sz_as_general (w : List ℕ) :
    szQMZV w = qMZV (w.map fun a => (a, Polynomial.X ^ a)) := by
  have hp (M : ℕ) : szQMZVPartial w M =
      qMZVPartial (w.map fun a => (a, Polynomial.X ^ a)) M := by
    induction w generalizing M with
    | nil => rfl
    | cons a w ih =>
      simp only [List.map_cons, szQMZVPartial_cons, qMZVPartial_cons,
        map_pow, Polynomial.aeval_X, mul_pow, ih]
  cases w with
  | nil => simp [szQMZV_nil, qMZV]
  | cons a w =>
    ext N
    simpa only [szQMZV, List.map_cons, qMZV, coeff_mk, qMZVPartial_cons] using
      congrArg (coeff N) (hp (N + 1))

private theorem sz_generator_mem (w : List ℕ) (hw : ∀ a ∈ w.head?, 1 ≤ a) :
    szQMZV w ∈ qMZVSpace 0 := by
  rw [sz_as_general]
  apply Submodule.subset_span
  refine ⟨w.map (fun a => (a, Polynomial.X ^ a)), ?_, ?_, rfl⟩
  · intro p hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    simp
  · cases w with
    | nil => simp
    | cons a w =>
      have ha : a ≠ 0 := by have := hw a (by simp); omega
      simp [Polynomial.coeff_X_pow, Ne.symm ha]

private theorem mapped_head (a : ℕ) (ha : 1 ≤ a) (f : List ℕ →₀ ℚ)
    (v : List ℕ) (hv : v ∈ (f.mapDomain (List.cons a)).support) :
    ∀ b ∈ v.head?, 1 ≤ b := by
  classical
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
  simpa using ha

private theorem tbz_support_head (w : List (Option ℕ))
    (hw : ∀ j ∈ w, ∀ a ∈ j, 1 ≤ a) (hh : w.head? ≠ some (some 1))
    (v : List ℕ) (hv : v ∈ (tbzToSZ w).support) : ∀ a ∈ v.head?, 1 ≤ a := by
  classical
  cases w with
  | nil =>
    have : v = [] := by simpa [tbzToSZ] using hv
    simp [this]
  | cons b w =>
    cases b with
    | none => exact mapped_head 1 (by omega) _ v hv
    | some a =>
      have ha := hw (some a) (by simp) a (by simp)
      have hn : a ≠ 1 := by simpa using hh
      rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv | hv
      · exact mapped_head a ha _ v hv
      · exact mapped_head (a - 1) (by omega) _ v hv

private theorem sz_span_eq :
    qMZVSpace 0 = Submodule.span ℚ {f | ∃ k : List ℕ,
      (∀ a ∈ k.head?, 1 ≤ a) ∧ f = szQMZV k} := by
  classical
  apply le_antisymm
  · rw [qMZVSpace_zero_eq_span_tbzQMZV]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, hh, rfl⟩
    rw [tbzQMZV_eq_sum_szQMZV_tbzToSZ w hw hh, Finsupp.sum]
    apply Submodule.sum_mem
    intro v hv
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨v, tbz_support_head w hw hh v hv, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact sz_generator_mem w hw

private noncomputable def cutoffCombination : List ℕ → (List ℕ →₀ ℚ)
  | [] => Finsupp.single [] 1 + Finsupp.single [0] 1
  | a :: w => Finsupp.single (0 :: a :: w) 1 + Finsupp.single (a :: w) 1 +
      (cutoffCombination w).mapDomain (List.cons a)

private noncomputable def derivativeCombination : List ℕ → (List ℕ →₀ ℚ)
  | [] => 0
  | a :: w => (a : ℚ) • ((cutoffCombination w).mapDomain (List.cons a) +
      (cutoffCombination w).mapDomain (List.cons (a + 1))) +
      (derivativeCombination w).mapDomain (List.cons a)

private noncomputable def euler : ℚ⟦X⟧ →ₗ[ℚ] ℚ⟦X⟧ :=
  (LinearMap.mulLeft ℚ (X : ℚ⟦X⟧)).comp derivative.toLinearMap

private theorem euler_coeff (f : ℚ⟦X⟧) (N : ℕ) :
    coeff N (euler f) = (N : ℚ) * coeff N f := by
  change coeff N (X * derivative f) = _
  cases N with
  | zero => simp
  | succ N => simp [coeff_derivative, mul_comm, Nat.cast_add, Nat.cast_one]

private theorem partial_succ (w : List ℕ) (M : ℕ) (hM : 0 < M) :
    szQMZVPartial w (M + 1) = szQMZVPartial w M +
      match w with
      | [] => 0
      | a :: v => (X ^ M * (1 - X ^ M)⁻¹) ^ a * szQMZVPartial v M := by
  cases w with
  | nil => simp [szQMZVPartial_nil]
  | cons a v =>
    simp only [szQMZVPartial_cons, ← Finset.Ico_add_one_left_eq_Ioo]
    exact Finset.sum_Ico_succ_top hM _

private theorem cutoff_identity (a : ℕ) (w : List ℕ) (M : ℕ) :
    (M : ℚ) • szQMZVPartial (a :: w) M =
      szQMZVPartial (0 :: a :: w) M + szQMZVPartial (a :: w) M +
      ∑ m ∈ Finset.Ioo 0 M,
        (X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹) ^ a * ((m : ℚ) • szQMZVPartial w m) := by
  induction M with
  | zero => simp [szQMZVPartial_cons]
  | succ M ih =>
    by_cases hM : M = 0
    · subst M
      simp [szQMZVPartial_cons, ← Finset.Ico_add_one_left_eq_Ioo]
    have hM : 0 < M := Nat.pos_of_ne_zero hM
    rw [partial_succ _ M hM, partial_succ _ M hM]
    simp only [pow_zero, one_mul]
    rw [← Finset.Ico_add_one_left_eq_Ioo, Finset.sum_Ico_succ_top (a := 0 + 1) (b := M) (by omega)]
    rw [Finset.Ico_add_one_left_eq_Ioo, Nat.cast_add, Nat.cast_one,
      add_smul, smul_add, one_smul, ih, Algebra.smul_def]
    simp only [Algebra.smul_def]
    ring

private theorem combination_prepend (f : List ℕ →₀ ℚ) (a M : ℕ) :
    Finsupp.linearCombination ℚ (fun v => szQMZVPartial v M)
      (f.mapDomain (List.cons a)) = ∑ m ∈ Finset.Ioo 0 M,
        (X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹) ^ a *
          Finsupp.linearCombination ℚ (fun v => szQMZVPartial v m) f := by
  classical
  rw [Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply, Function.comp_apply, szQMZVPartial_cons,
    Finsupp.sum, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem cutoff_evaluation (w : List ℕ) (M : ℕ) (hM : 0 < M) :
    Finsupp.linearCombination ℚ (fun v => szQMZVPartial v M) (cutoffCombination w) =
      (M : ℚ) • szQMZVPartial w M := by
  classical
  induction w generalizing M with
  | nil =>
    simp only [cutoffCombination, map_add, Finsupp.linearCombination_single,
      szQMZVPartial_nil, szQMZVPartial_cons, pow_zero,
      Finset.sum_const, Nat.card_Ioo, Nat.sub_zero, nsmul_eq_mul,
      Algebra.smul_def, PowerSeries.algebraMap_eq, mul_one]
    simp only [map_natCast, Nat.cast_sub hM, Nat.cast_one, map_one]
    ring
  | cons a w ih =>
    simp only [cutoffCombination, map_add, Finsupp.linearCombination_single,
      one_smul, combination_prepend]
    rw [cutoff_identity]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    rw [ih m (Finset.mem_Ioo.mp hm).1]

private theorem euler_mul (f g : ℚ⟦X⟧) :
    euler (f * g) = f * euler g + g * euler f := by
  change (X : ℚ⟦X⟧) * derivative (f * g) = f * (X * derivative g) + g * (X * derivative f)
  rw [derivative.leibniz]
  simp only [smul_eq_mul]
  ring

private theorem euler_geometric (m a : ℕ) (hm : 0 < m) :
    euler ((X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ : ℚ⟦X⟧) ^ a) =
      ((a : ℚ) * m) • ((X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹) ^ a +
        (X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹) ^ (a + 1)) := by
  have hx : (X : ℚ⟦X⟧) * derivative (X ^ m) = (m : ℚ) • X ^ m := by
    rw [derivative_X_pow, Algebra.smul_def]
    have he : m - 1 + 1 = m := by omega
    calc
      _ = C (m : ℚ) * (X * X ^ (m - 1)) := by ring
      _ = _ := by rw [← pow_succ', he, PowerSeries.algebraMap_eq]
  have hg : euler (X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ : ℚ⟦X⟧) =
      (m : ℚ) • (X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ +
        (X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹) ^ 2) := by
    change (X : ℚ⟦X⟧) * derivative (X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹) = _
    rw [derivative.leibniz, derivative_inv', map_sub, derivative_one]
    simp only [smul_eq_mul, zero_sub, mul_neg]
    rw [mul_add]
    calc
      _ = (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ * (X * derivative (X ^ m)) +
          (X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ ^ 2) * (X * derivative (X ^ m)) := by ring
      _ = _ := by rw [hx]; simp only [Algebra.smul_def]; ring
  cases a with
  | zero => simp [euler]
  | succ a =>
    change (X : ℚ⟦X⟧) * derivative ((X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹) ^ (a + 1)) = _
    rw [derivative_pow, Nat.add_sub_cancel]
    change (X : ℚ⟦X⟧) * derivative (X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹) = _ at hg
    simp only [Algebra.smul_def, PowerSeries.algebraMap_eq, map_mul, map_natCast, pow_succ] at hg ⊢
    linear_combination (((a + 1 : ℕ) : ℚ⟦X⟧) *
      (X ^ m * (1 - (X : ℚ⟦X⟧) ^ m)⁻¹) ^ a) * hg

private theorem derivative_evaluation (w : List ℕ) (M : ℕ) :
    Finsupp.linearCombination ℚ (fun v => szQMZVPartial v M) (derivativeCombination w) =
      euler (szQMZVPartial w M) := by
  classical
  induction w generalizing M with
  | nil => simp [derivativeCombination, szQMZVPartial_nil, euler]
  | cons a w ih =>
    simp only [derivativeCombination, map_add, map_smul, combination_prepend,
      szQMZVPartial_cons, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [cutoff_evaluation w m (Finset.mem_Ioo.mp hm).1,
      ih m, euler_mul, euler_geometric m a (Finset.mem_Ioo.mp hm).1]
    simp only [Algebra.smul_def, map_mul]
    ring

private theorem derivative_support_head (a : ℕ) (w : List ℕ) (ha : 1 ≤ a)
    (v : List ℕ) (hv : v ∈ (derivativeCombination (a :: w)).support) :
    ∀ b ∈ v.head?, 1 ≤ b := by
  classical
  rw [derivativeCombination] at hv
  rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv | hv
  · rcases Finset.mem_union.mp (Finsupp.support_add (Finsupp.support_smul hv)) with hv | hv
    · exact mapped_head a ha _ v hv
    · exact mapped_head (a + 1) (by omega) _ v hv
  · exact mapped_head a ha _ v hv

private theorem derivative_full (w : List ℕ) :
    euler (szQMZV w) =
      Finsupp.linearCombination ℚ szQMZV (derivativeCombination w) := by
  ext N
  rw [euler_coeff, coeff_szQMZV_eq_coeff_partial]
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    euler_coeff, coeff_szQMZV_eq_coeff_partial] using
    (congrArg (coeff N) (derivative_evaluation w (N + 1))).symm

/-- **Spanning set of Schlesinger–Zudilin qMZVs.** Let $\mathcal{Z}_q$ be the space
$\mathcal{Z}_{q,d}$ of general qMZVs for $d = 0$. Then $\mathcal{Z}_q$ is the $\mathbb{Q}$-span of
the Schlesinger–Zudilin qMZVs $\zeta_q^{\mathrm{SZ}}(k_1, \dots, k_r)$ over all indices of natural
numbers with $k_1 \ge 1$ when $r \ge 1$ (including the empty index, with
$\zeta_q^{\mathrm{SZ}}(\varnothing) = 1$). Moreover, $\mathcal{Z}_q$ is closed under the operator
$q \frac{d}{dq}$: for every $f \in \mathcal{Z}_q$, the series $q f'$ lies in $\mathcal{Z}_q$, where
$f'$ is the formal derivative of $f$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Proposition 3 (`integers-2024-A6-prop-3`). -/
public theorem qMZVSpace_zero_eq_span_szQMZV :
    qMZVSpace 0 = Submodule.span ℚ {f | ∃ k : List ℕ,
        (∀ k₁ ∈ k.head?, 1 ≤ k₁) ∧ f = szQMZV k} ∧
      ∀ f ∈ qMZVSpace 0, X * derivative f ∈ qMZVSpace 0
    := by
  classical
  refine ⟨sz_span_eq, ?_⟩
  have h : qMZVSpace 0 ≤ (qMZVSpace 0).comap euler := by
    conv_lhs => rw [sz_span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    change euler (szQMZV w) ∈ qMZVSpace 0
    rw [derivative_full, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Submodule.sum_mem
    intro v hv
    apply Submodule.smul_mem
    apply sz_generator_mem
    cases w with
    | nil => simp [derivativeCombination] at hv
    | cons a w => exact derivative_support_head a w (by simpa using hw) v hv
  intro f hf
  exact h hf


end

end MetaMathlibExt
