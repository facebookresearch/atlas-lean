/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.GroupTheory.Perm.Centralizer

/-! # Generating series for permutations with a prescribed cycle length -/

namespace MetaMathlibExt

open PowerSeries

private theorem rCyclePerm_witness {r n : ℕ} (hr : 2 ≤ r) (σ : Equiv.Perm (Fin n)) :
    IsRCyclePerm r n σ ↔ ∃ k : ℕ, n = r * k ∧ σ.cycleType = Multiset.replicate k r := by
  classical
  have hsum : σ.cycleType.sum = σ.support.card := σ.sum_cycleType
  rw [isRCyclePerm_iff]
  constructor
  · rintro ⟨hf, hl⟩
    have full : σ.support = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      apply Equiv.Perm.mem_support.mpr
      intro hi
      have := hf i hi
      omega
    have ht : σ.cycleType = Multiset.replicate σ.cycleType.card r :=
      Multiset.eq_replicate.mpr ⟨rfl, hl⟩
    refine ⟨σ.cycleType.card, ?_, ht⟩
    calc n = σ.support.card := by simp [full]
         _ = σ.cycleType.sum := hsum.symm
         _ = (Multiset.replicate σ.cycleType.card r).sum := congrArg Multiset.sum ht
         _ = r * σ.cycleType.card := by simp [Nat.mul_comm]
  · rintro ⟨k, hn, ht⟩
    have hc : σ.support.card = (Finset.univ : Finset (Fin n)).card := by
      rw [← hsum, ht]
      simpa [nsmul_eq_mul, Nat.mul_comm] using hn.symm
    have full : σ.support = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hc.ge
    constructor
    · intro i hi
      have hm : i ∈ σ.support := by rw [full]; simp
      exact False.elim ((Equiv.Perm.mem_support.mp hm) hi)
    · intro j hj
      rw [ht] at hj
      simp only [Multiset.mem_replicate] at hj
      aesop

private theorem rCyclePerm_card_mul (r k : ℕ) (hr : 2 ≤ r) :
    (Finset.univ.filter (IsRCyclePerm r (r * k))).card * (r ^ k * k.factorial) =
      (r * k).factorial := by
  classical
  let m := Multiset.replicate k r
  have hp : 0 < r := by omega
  have hset : Finset.univ.filter (IsRCyclePerm r (r * k)) =
      (Finset.univ.filter fun g : Equiv.Perm (Fin (r * k)) => g.cycleType = m) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rCyclePerm_witness hr σ]
    constructor
    · rintro ⟨j, hj, ht⟩
      have hkj : k = j := Nat.eq_of_mul_eq_mul_left hp hj
      simpa only [← hkj] using ht
    · intro ht
      exact ⟨k, rfl, ht⟩
  have hsum : m.sum = r * k := by simp [m, Nat.mul_comm]
  have hprod : m.prod = r ^ k := by simp [m]
  have hfac : (∏ j ∈ m.toFinset, (m.count j).factorial) = k.factorial := by
    by_cases hk : k = 0
    · simp [m, hk]
    · have hs : m.toFinset = {r} := by
        ext j
        simp [m, hk, eq_comm]
      rw [hs]
      simp [m]
  have hadm : m.sum ≤ Fintype.card (Fin (r * k)) ∧ ∀ a ∈ m, 2 ≤ a := by
    constructor
    · simp [hsum]
    · intro a ha
      have hx : a = r := by
        simp only [m, Multiset.mem_replicate] at ha
        aesop
      simpa only [hx] using hr
  have H := Equiv.Perm.card_of_cycleType_mul_eq (Fin (r * k)) m
  rw [ite_eq_left hadm] at H
  rw [hset]
  simpa only [Fintype.card_fin, hsum, Nat.sub_self, Nat.factorial_zero, one_mul,
    hprod, hfac] using H

/-- **Exponential generating function for permutations with all cycles of length $r$.** Let
$r \ge 2$ and, for each $n$, let $S_n^r$ be the set of permutations of $\{0, \dots, n-1\}$ all
of whose cycles (fixed points counted as cycles of length one) have length exactly $r$. Then, as
formal power series over $\mathbb{Q}$,
$$\sum_{n \ge 0} |S_n^r| \frac{u^n}{n!} = \exp\left(\frac{u^r}{r}\right).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 26 (`jis-2025-25.5.7-cor-26`). -/
public theorem rCyclePermCountEGF_eq_exp (r : ℕ) (hr : 2 ≤ r) :
    PowerSeries.mk (fun n => ((Finset.univ.filter (IsRCyclePerm r n)).card : ℚ) /
        n.factorial) =
      PowerSeries.subst (PowerSeries.C ((r : ℚ)⁻¹) * PowerSeries.X ^ r) (PowerSeries.exp ℚ) := by
  classical
  have hp : 0 < r := by omega
  have hr0 : r ≠ 0 := hp.ne'
  have hb : PowerSeries.HasSubst
      (PowerSeries.C ((r : ℚ)⁻¹) * (PowerSeries.X : PowerSeries ℚ) ^ r) :=
    .of_constantCoeff_zero' (by simp [hr0])
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_subst' hb]
  have hterm (j : ℕ) :
      PowerSeries.coeff n ((PowerSeries.C ((r : ℚ)⁻¹) *
          (PowerSeries.X : PowerSeries ℚ) ^ r) ^ j) =
        ((r : ℚ)⁻¹) ^ j * (if n = r * j then 1 else 0) := by
    rw [mul_pow, ← map_pow (PowerSeries.C : ℚ →+* PowerSeries ℚ), ← pow_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  simp_rw [hterm]
  by_cases hd : r ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [finsum_eq_single _ k]
    · simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self_apply, smul_eq_mul,
        ↓reduceIte, mul_one, inv_pow]
      have hQ : ((Finset.univ.filter (IsRCyclePerm r (r * k))).card : ℚ) *
          ((r : ℚ) ^ k * (k.factorial : ℚ)) = ((r * k).factorial : ℚ) := by
        exact_mod_cast rCyclePerm_card_mul r k hr
      apply (div_eq_iff (by positivity)).2
      rw [← hQ]
      have hrQ : (r : ℚ) ^ k ≠ 0 := by positivity
      have hkQ : (k.factorial : ℚ) ≠ 0 := by positivity
      field_simp [hrQ, hkQ]
    · intro j hj
      have hn : r * k ≠ r * j := fun he => hj (Nat.eq_of_mul_eq_mul_left hp he).symm
      simp [hn]
  · have he : Finset.univ.filter (IsRCyclePerm r n) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      obtain ⟨k, hk, _⟩ := (rCyclePerm_witness hr σ).mp (Finset.mem_filter.mp hσ).2
      exact hd ⟨k, hk⟩
    have hn (j : ℕ) : n ≠ r * j := fun h => hd ⟨j, h⟩
    simp [he, hn]

end MetaMathlibExt
