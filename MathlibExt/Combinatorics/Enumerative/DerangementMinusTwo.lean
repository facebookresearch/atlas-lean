/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import Mathlib.Algebra.Polynomial.Basic
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Derangement excedance sums at cycle weight minus two

Start with the signed sum over all permutations (the one-marked-point specialization).
Use inclusion–exclusion on the fixed points. Relabeling the remaining sites in increasing
order preserves excedances, and each deleted singleton cycle contributes a factor of `-2`.
The resulting binomial transform can be evaluated without dividing by `X - 1`.
-/

namespace MetaMathlibExt.DerangementTransform

open Equiv Finset Polynomial

private abbrev P := ℤ[X]
private noncomputable abbrev wt {n} (σ : Perm (Fin n)) : P :=
  X ^ excedanceCount n σ * (-2) ^ cycleQuotientCount σ
private noncomputable abbrev full (n : ℕ) : P := ∑ σ : Perm (Fin n), wt σ
private def supported {n} (S : Finset (Fin n)) (σ : Perm (Fin n)) := ∀ i ∉ S, σ i = i
private noncomputable abbrev liftOn {n} (S : Finset (Fin n)) (π : Perm (Fin S.card)) :=
  π.extendDomain (S.orderIsoOfFin rfl).toEquiv

private noncomputable def extension {n} (S : Finset (Fin n)) :
    Perm (Fin S.card) ≃ {σ : Perm (Fin n) // supported S σ} :=
  (S.orderIsoOfFin rfl).toEquiv.permCongr.trans (Perm.subtypeEquivSubtypePerm (· ∈ S))

private lemma lifted_weight {n} (S : Finset (Fin n)) (π : Perm (Fin S.card)) :
    wt (liftOn S π) = (-2 : P) ^ Sᶜ.card * wt π := by
  let e := S.orderIsoOfFin rfl
  have hsum (i) : liftOn S π (e i) = (e (π i) : Fin n) := π.extendDomain_apply_image e.toEquiv i
  have hexc : excedanceCount n (liftOn S π) = excedanceCount S.card π := by
    rw [excedanceCount_eq_sum, excedanceCount_eq_sum]
    let f (i : Fin n) := if i < liftOn S π i then 1 else 0
    change ∑ i, f i = _
    rw [← sum_subset (subset_univ S) (fun i _ hi ↦ show f i = 0 by
      have fix : liftOn S π i = i := π.extendDomain_apply_not_subtype e.toEquiv hi
      simp [f, fix]),
      sum_subtype S (fun _ ↦ Iff.rfl) f, ← e.toEquiv.sum_comp]
    apply sum_congr rfl; intro i _
    change (if (e i : Fin n) < liftOn S π (e i) then 1 else 0) = _
    rw [hsum]; simp only [Subtype.coe_lt_coe, OrderIso.lt_iff_lt]
  have hcy : cycleQuotientCount (liftOn S π) = Sᶜ.card + cycleQuotientCount π := by
    rw [cycleQuotientCount_eq, cycleQuotientCount_eq, Perm.card_fixedPoints, Perm.card_fixedPoints]
    simp only [liftOn, Perm.cycleType_extendDomain, Fintype.card_fin]
    have h := π.sum_cycleType_le; simp only [Fintype.card_fin] at h
    have hh := S.card_compl_add_card; rw [Fintype.card_fin] at hh; omega
  simp only [wt, hexc, hcy, pow_add]; ring

private lemma forced (n : ℕ) (T : Finset (Fin n)) :
    (∑ σ : Perm (Fin n), if ∀ i ∈ T, σ i = i then wt σ else 0) =
      (-2 : P) ^ T.card * full Tᶜ.card := by
  classical
  rw [← sum_filter, sum_subtype (p := supported Tᶜ) _ (fun σ ↦ by simp [supported]) wt,
    ← (extension Tᶜ).sum_comp, Finset.mul_sum]
  apply sum_congr rfl; intro π _
  change wt (liftOn Tᶜ π) = _
  simpa only [compl_compl] using lifted_weight Tᶜ π

-- Inclusion–exclusion turns the minus-two cycle weight of the fixed points into plus two.
private lemma restricted (n : ℕ) :
    (∑ σ ∈ univ.filter (fun σ : Perm (Fin n) ↦ ∀ i, σ i ≠ i), wt σ) =
      ∑ T : Finset (Fin n), (2 : P) ^ T.card * full Tᶜ.card := by
  classical
  have indicator (σ : Perm (Fin n)) : (if ∀ i, σ i ≠ i then (1 : P) else 0) =
      ∑ T : Finset (Fin n), if ∀ i ∈ T, σ i = i then (-1 : P) ^ T.card else 0 := by
    have h := Fintype.prod_add (fun i ↦ if σ i = i then (-1 : P) else 0) (fun _ ↦ 1)
    have factor (i : Fin n) : (if σ i = i then (-1 : P) else 0) + 1 =
        if σ i ≠ i then 1 else 0 := by split_ifs <;> simp_all
    simpa only [factor, prod_boole, mem_univ, true_implies, prod_const_one, mul_one,
      prod_ite_zero, prod_const] using h
  rw [sum_filter]
  calc
    _ = ∑ σ : Perm (Fin n), (if ∀ i, σ i ≠ i then 1 else 0) * wt σ := by
      apply sum_congr rfl; intro σ _; split_ifs <;> simp
    _ = ∑ T : Finset (Fin n), (-1 : P) ^ T.card *
        ∑ σ : Perm (Fin n), if ∀ i ∈ T, σ i = i then wt σ else 0 := by
      simp_rw [indicator, sum_mul, mul_sum]; rw [sum_comm]
      apply sum_congr rfl; intro T _; apply sum_congr rfl; intro σ _; split_ifs <;> simp
    _ = _ := by simp_rw [forced, ← mul_assoc, ← mul_pow]; norm_num

-- Writing the unrestricted sum as three exponentials in d keeps the empty permutation:
-- the term X²·0 ^ d contributes at d = 0 and nowhere else.
private lemma unrestricted (d : ℕ) : (X - 1) ^ 2 * full d =
    (2 * (X - 1)) ^ d - 2 * X * (X - 1) ^ d + X ^ 2 * (0 : P) ^ d := by
  classical
  obtain _ | _ | k := d
  · simp [full, wt, cycleQuotientCount_one, excedanceCount]; ring
  · simp [full, wt, cycleQuotientCount_one, excedanceCount]; ring
  · have sep (σ : Perm (Fin (k + 2))) : FirstPointsInDistinctCycles 1 _ σ := by
      intro i j hi hj _; apply Fin.ext; omega
    have h := firstPoints_excedance_cycle_sum_neg_succ (R := P) X (k + 1) 1 (by omega)
    change (∑ σ ∈ univ.filter (FirstPointsInDistinctCycles 1 (k + 2)), _) = _ at h
    simp only [sep, filter_true, Nat.cast_one, pow_one, one_pow, mul_one,
      Nat.add_one_sub_one, show (1 : P) + 1 = 2 by ring] at h
    change full (k + 2) = _ at h
    rw [h, mul_pow]; simp only [pow_succ, mul_zero, add_zero]; ring

private lemma binomial (n : ℕ) (a b : P) :
    (∑ T : Finset (Fin n), a ^ T.card * b ^ Tᶜ.card) = (a + b) ^ n := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    (Fintype.prod_add (fun _ : Fin n ↦ a) (fun _ ↦ b)).symm

private lemma transform (n : ℕ) :
    (X - 1) ^ 2 * (∑ T : Finset (Fin n), (2 : P) ^ T.card * full Tᶜ.card) =
      (2 * X) ^ n - 2 * X * (X + 1) ^ n + X ^ 2 * 2 ^ n := by
  rw [mul_sum]
  calc
    _ = ∑ T : Finset (Fin n), ((2 : P) ^ T.card * (2 * (X - 1)) ^ Tᶜ.card -
        2 * X * (2 ^ T.card * (X - 1) ^ Tᶜ.card) + X ^ 2 * (2 ^ T.card * (0 : P) ^ Tᶜ.card)) := by
      apply sum_congr rfl; intro T _
      rw [mul_left_comm, unrestricted]; ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, binomial, binomial, binomial]
      rw [show (2 : P) + 2 * (X - 1) = 2 * X by ring,
        show (2 : P) + (X - 1) = X + 1 by ring, add_zero]

end MetaMathlibExt.DerangementTransform

namespace MetaMathlibExt

open Equiv Polynomial

open DerangementTransform in
/-- **Derangements weighted by excedances and cycle weight $-2$.** Let $n \ge 1$. For a
permutation $\sigma$ let $e(\sigma)$ be its number of excedances (indices $i$ with
$\sigma(i) > i$) and $c(\sigma)$ its number of cycles. Summing over the derangements $\sigma$ of
$n$ objects (permutations without fixed points), the polynomial
$(x - 1)^2 \sum_{\sigma} x^{e(\sigma)} (-2)^{c(\sigma)}$ equals
$-2x\,\big(-2^{n-1} x - 2^{n-1} x^{n-1} + (x+1)^n\big)$ in $\mathbb{Z}[x]$; that is,
$\sum_{\sigma} x^{e(\sigma)} (-2)^{c(\sigma)} = -2x(-2^{n-1}x - 2^{n-1}x^{n-1} + (x+1)^n)/(x-1)^2$
with the denominator cleared.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 55 (`jis-2025-25.5.7-cor-55`). -/
public theorem derangement_excedance_cycle_sum_neg_two (n : ℕ) (hn : 1 ≤ n) :
    (X - 1) ^ 2 *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i),
          (X ^ excedanceCount n σ * (-2) ^ σ.cycleType.card : ℤ[X]) =
      -2 * X * (-(2 ^ (n - 1)) * X - 2 ^ (n - 1) * X ^ (n - 1) + (X + 1) ^ n) := by
  classical
  have cycles (σ : Perm (Fin n)) (h : ∀ i, σ i ≠ i) : cycleQuotientCount σ = σ.cycleType.card := by
    rw [cycleQuotientCount_eq]
    have : IsEmpty (Function.fixedPoints σ) := ⟨fun x ↦ h x.val x.property⟩
    simp
  have hsum : (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ ∀ i, σ i ≠ i),
      (X ^ excedanceCount n σ * (-2) ^ σ.cycleType.card : ℤ[X])) =
      ∑ T : Finset (Fin n), (2 : ℤ[X]) ^ T.card * full Tᶜ.card := by
    rw [← restricted]
    apply Finset.sum_congr rfl; intro σ hσ
    rw [wt, cycles σ (Finset.mem_filter.mp hσ).2]
  rw [hsum, transform]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.add_one_sub_one, mul_pow, pow_succ]; ring

end MetaMathlibExt
