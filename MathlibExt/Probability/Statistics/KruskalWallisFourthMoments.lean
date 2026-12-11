/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.KruskalWallisRankSumMoments
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourth moments of centered ranks sampled without replacement

The uniform-injection averaging identity gives finite-population sampling without replacement.
Exchangeability and the identity that a centered population sums to zero then determine all
five fourth-moment equality patterns. The population power sums are calculated by induction.
These are the fourth-moment inputs of the Kruskal–Wallis null variance calculation.

The proof uses the permutation-averaging lemmas from `KruskalWallisRankSumMoments`.
-/

set_option autoImplicit false

namespace MathlibExt.Probability.Statistics.KruskalWallis

variable {N m : ℕ}

/-- **Uniform sampling without replacement.** Applying a uniformly random permutation to an
injection of `m` positions into `N` points gives the uniform law on all such injections. The
number of injections is `N.descFactorial m`; the given injection makes this number positive. -/
public theorem permAverage_embedding (f : Fin m ↪ Fin N) (F : (Fin m ↪ Fin N) → ℝ) :
    permAverage (fun σ => F (f.trans σ.toEmbedding)) =
      (∑ g, F g) / (N.descFactorial m : ℝ) := by
  classical
  have hA (g : Fin m ↪ Fin N) :
      permAverage (fun σ => F (g.trans σ.toEmbedding)) =
        permAverage (fun σ => F (f.trans σ.toEmbedding)) := by
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
    have hfun (σ : Equiv.Perm (Fin N)) :
        f.trans (σ * π).toEmbedding = g.trans σ.toEmbedding := by
      apply Function.Embedding.ext
      intro i
      exact congrArg σ (hπ i)
    have h := permAverage_mul_right (fun σ => F (f.trans σ.toEmbedding)) π
    simpa only [hfun] using h
  have hsum : (∑ g : Fin m ↪ Fin N,
      permAverage (fun σ => F (g.trans σ.toEmbedding))) = ∑ g, F g := by
    rw [← permAverage_sum]
    have hfun : (fun σ : Equiv.Perm (Fin N) => ∑ g : Fin m ↪ Fin N, F (g.trans σ.toEmbedding)) =
        fun _ => ∑ g, F g := by
      funext σ
      exact Equiv.sum_comp ((Equiv.refl (Fin m)).embeddingCongr σ) F
    rw [hfun, permAverage_const]
  have hcard : (N.descFactorial m : ℝ) ≠ 0 := by
    let : Nonempty (Fin m ↪ Fin N) := ⟨f⟩
    have h : Fintype.card (Fin m ↪ Fin N) ≠ 0 := Fintype.card_ne_zero
    simpa using (Nat.cast_ne_zero.mpr h : (Fintype.card (Fin m ↪ Fin N) : ℝ) ≠ 0)
  simp only [hA, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  apply (eq_div_iff hcard).2
  rw [← hsum]
  ring

private theorem permAverage_zeroSum_pair_fourth (φ : Fin N → ℝ) (hφ : ∑ a, φ a = 0)
    (hN : 2 ≤ N) {k l : Fin N} (hkl : k ≠ l) :
    permAverage (fun σ => φ (σ k) ^ 3 * φ (σ l)) =
        -(∑ a, φ a ^ 4) / ((N : ℝ) * (N - 1)) ∧
      permAverage (fun σ => φ (σ k) ^ 2 * φ (σ l) ^ 2) =
        ((∑ a, φ a ^ 2) ^ 2 - ∑ a, φ a ^ 4) / ((N : ℝ) * (N - 1)) := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  constructor
  · set c := permAverage (fun σ => φ (σ k) ^ 3 * φ (σ l)) with hc
    have hsum : (∑ j : Fin N, permAverage (fun σ => φ (σ k) ^ 3 * φ (σ j))) = 0 := by
      rw [← permAverage_sum]
      have hfun : (fun σ : Equiv.Perm (Fin N) => ∑ j, φ (σ k) ^ 3 * φ (σ j)) = fun _ => 0 := by
        funext σ
        rw [← Finset.mul_sum, Equiv.sum_comp σ φ, hφ, mul_zero]
      rw [hfun, permAverage_const]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
    have hdiag : permAverage (fun σ => φ (σ k) ^ 3 * φ (σ k)) = (∑ a, φ a ^ 4) / N := by
      have hfun (σ : Equiv.Perm (Fin N)) : φ (σ k) ^ 3 * φ (σ k) = φ (σ k) ^ 4 := by ring
      simp only [hfun]
      exact permAverage_apply (fun a => φ a ^ 4) k
    have hrest : (∑ j ∈ Finset.univ.erase k,
        permAverage (fun σ => φ (σ k) ^ 3 * φ (σ j))) = ((N : ℝ) - 1) * c := by
      rw [Finset.sum_congr rfl (g := fun _ => c)]
      · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
        simp
      · intro j hj
        exact permAverage_pair hkl (Finset.ne_of_mem_erase hj).symm (fun a b => φ a ^ 3 * φ b)
    rw [hdiag, hrest] at hsum
    field_simp [hN0] at hsum
    apply (eq_div_iff (mul_ne_zero hN0 hN1)).2
    linear_combination hsum
  · set c := permAverage (fun σ => φ (σ k) ^ 2 * φ (σ l) ^ 2) with hc
    have hsum : (∑ j : Fin N, permAverage (fun σ => φ (σ k) ^ 2 * φ (σ j) ^ 2)) =
        (∑ a, φ a ^ 2) ^ 2 / N := by
      rw [← permAverage_sum]
      have hfun : (fun σ : Equiv.Perm (Fin N) => ∑ j, φ (σ k) ^ 2 * φ (σ j) ^ 2) =
          fun σ => (∑ a, φ a ^ 2) * φ (σ k) ^ 2 := by
        funext σ
        rw [← Finset.mul_sum, Equiv.sum_comp σ (fun a => φ a ^ 2)]
        ring
      rw [hfun, permAverage_const_mul, permAverage_apply (fun a => φ a ^ 2) k]
      ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
    have hdiag : permAverage (fun σ => φ (σ k) ^ 2 * φ (σ k) ^ 2) = (∑ a, φ a ^ 4) / N := by
      have hfun (σ : Equiv.Perm (Fin N)) : φ (σ k) ^ 2 * φ (σ k) ^ 2 = φ (σ k) ^ 4 := by ring
      simp only [hfun]
      exact permAverage_apply (fun a => φ a ^ 4) k
    have hrest : (∑ j ∈ Finset.univ.erase k,
        permAverage (fun σ => φ (σ k) ^ 2 * φ (σ j) ^ 2)) = ((N : ℝ) - 1) * c := by
      rw [Finset.sum_congr rfl (g := fun _ => c)]
      · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
        simp
      · intro j hj
        exact permAverage_pair hkl (Finset.ne_of_mem_erase hj).symm (fun a b => φ a ^ 2 * φ b ^ 2)
    rw [hdiag, hrest] at hsum
    field_simp [hN0] at hsum
    apply (eq_div_iff (mul_ne_zero hN0 hN1)).2
    linear_combination hsum

private theorem permAverage_zeroSum_triple_fourth (φ : Fin N → ℝ) (hφ : ∑ a, φ a = 0)
    (hN : 3 ≤ N) {k l m : Fin N} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    permAverage (fun σ => φ (σ k) ^ 2 * φ (σ l) * φ (σ m)) =
      (2 * (∑ a, φ a ^ 4) - (∑ a, φ a ^ 2) ^ 2) /
        ((N : ℝ) * (N - 1) * (N - 2)) := by
  classical
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  obtain ⟨h31, h22⟩ := permAverage_zeroSum_pair_fourth φ hφ (by omega) hkl
  set c := permAverage (fun σ => φ (σ k) ^ 2 * φ (σ l) * φ (σ m)) with hc
  have hsum : (∑ j : Fin N,
      permAverage (fun σ => φ (σ k) ^ 2 * φ (σ l) * φ (σ j))) = 0 := by
    rw [← permAverage_sum]
    have hfun : (fun σ : Equiv.Perm (Fin N) => ∑ j, φ (σ k) ^ 2 * φ (σ l) * φ (σ j)) =
        fun _ => 0 := by
      funext σ
      rw [← Finset.mul_sum, Equiv.sum_comp σ φ, hφ, mul_zero]
    rw [hfun, permAverage_const]
  have hlmem : l ∈ Finset.univ.erase k := by simp [hkl.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ hlmem] at hsum
  have hdiagk : permAverage (fun σ => φ (σ k) ^ 2 * φ (σ l) * φ (σ k)) =
      -(∑ a, φ a ^ 4) / ((N : ℝ) * (N - 1)) := by
    have hfun (σ : Equiv.Perm (Fin N)) :
        φ (σ k) ^ 2 * φ (σ l) * φ (σ k) = φ (σ k) ^ 3 * φ (σ l) := by ring
    simpa only [hfun] using h31
  have hdiagl : permAverage (fun σ => φ (σ k) ^ 2 * φ (σ l) * φ (σ l)) =
      ((∑ a, φ a ^ 2) ^ 2 - ∑ a, φ a ^ 4) / ((N : ℝ) * (N - 1)) := by
    have hfun (σ : Equiv.Perm (Fin N)) :
        φ (σ k) ^ 2 * φ (σ l) * φ (σ l) = φ (σ k) ^ 2 * φ (σ l) ^ 2 := by ring
    simpa only [hfun] using h22
  have hcard : ((((Finset.univ : Finset (Fin N)).erase k).erase l).card : ℝ) = (N : ℝ) - 2 := by
    rw [Finset.card_erase_of_mem hlmem, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
    simp only [Nat.sub_sub, one_add_one_eq_two, Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]
  have hrest : (∑ j ∈ (Finset.univ.erase k).erase l,
      permAverage (fun σ => φ (σ k) ^ 2 * φ (σ l) * φ (σ j))) = ((N : ℝ) - 2) * c := by
    rw [Finset.sum_congr rfl (g := fun _ => c), Finset.sum_const, nsmul_eq_mul, hcard]
    intro j hj
    have hjk : k ≠ j := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm
    have hjl : l ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hswapk : Equiv.swap m j k = k := Equiv.swap_apply_of_ne_of_ne hkm hjk
    have hswapl : Equiv.swap m j l = l := Equiv.swap_apply_of_ne_of_ne hlm hjl
    have h := permAverage_mul_right
      (fun σ => φ (σ k) ^ 2 * φ (σ l) * φ (σ m)) (Equiv.swap m j)
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hswapk, hswapl] using h
  rw [hdiagk, hdiagl, hrest] at hsum
  field_simp [hN0, hN1] at hsum
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero hN0 hN1) hN2)).2
  linear_combination hsum

private theorem permAverage_zeroSum_quad_fourth (φ : Fin N → ℝ) (hφ : ∑ a, φ a = 0)
    (hN : 4 ≤ N) {k l m t : Fin N}
    (hkl : k ≠ l) (hkm : k ≠ m) (hkt : k ≠ t)
    (hlm : l ≠ m) (hlt : l ≠ t) (hmt : m ≠ t) :
    permAverage (fun σ => φ (σ k) * φ (σ l) * φ (σ m) * φ (σ t)) =
      (3 * (∑ a, φ a ^ 2) ^ 2 - 6 * (∑ a, φ a ^ 4)) /
        ((N : ℝ) * (N - 1) * (N - 2) * (N - 3)) := by
  classical
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have hN3 : (N : ℝ) - 3 ≠ 0 := by linarith
  set c := permAverage (fun σ => φ (σ k) * φ (σ l) * φ (σ m) * φ (σ t)) with hc
  have hsum : (∑ j : Fin N,
      permAverage (fun σ => φ (σ k) * φ (σ l) * φ (σ m) * φ (σ j))) = 0 := by
    rw [← permAverage_sum]
    have hfun : (fun σ : Equiv.Perm (Fin N) => ∑ j, φ (σ k) * φ (σ l) * φ (σ m) * φ (σ j)) =
        fun _ => 0 := by
      funext σ
      rw [← Finset.mul_sum, Equiv.sum_comp σ φ, hφ, mul_zero]
    rw [hfun, permAverage_const]
  have hlmem : l ∈ Finset.univ.erase k := by simp [hkl.symm]
  have hmmem : m ∈ (Finset.univ.erase k).erase l := by simp [hkm.symm, hlm.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ hlmem, ← Finset.add_sum_erase _ _ hmmem] at hsum
  have hdiagk : permAverage (fun σ => φ (σ k) * φ (σ l) * φ (σ m) * φ (σ k)) =
      (2 * (∑ a, φ a ^ 4) - (∑ a, φ a ^ 2) ^ 2) /
        ((N : ℝ) * (N - 1) * (N - 2)) := by
    have hfun (σ : Equiv.Perm (Fin N)) :
        φ (σ k) * φ (σ l) * φ (σ m) * φ (σ k) = φ (σ k) ^ 2 * φ (σ l) * φ (σ m) := by ring
    simpa only [hfun] using permAverage_zeroSum_triple_fourth φ hφ (by omega) hkl hkm hlm
  have hdiagl : permAverage (fun σ => φ (σ k) * φ (σ l) * φ (σ m) * φ (σ l)) =
      (2 * (∑ a, φ a ^ 4) - (∑ a, φ a ^ 2) ^ 2) /
        ((N : ℝ) * (N - 1) * (N - 2)) := by
    have hfun (σ : Equiv.Perm (Fin N)) :
        φ (σ k) * φ (σ l) * φ (σ m) * φ (σ l) = φ (σ l) ^ 2 * φ (σ k) * φ (σ m) := by ring
    simpa only [hfun] using permAverage_zeroSum_triple_fourth φ hφ (by omega) hkl.symm hlm hkm
  have hdiagm : permAverage (fun σ => φ (σ k) * φ (σ l) * φ (σ m) * φ (σ m)) =
      (2 * (∑ a, φ a ^ 4) - (∑ a, φ a ^ 2) ^ 2) /
        ((N : ℝ) * (N - 1) * (N - 2)) := by
    have hfun (σ : Equiv.Perm (Fin N)) :
        φ (σ k) * φ (σ l) * φ (σ m) * φ (σ m) = φ (σ m) ^ 2 * φ (σ k) * φ (σ l) := by ring
    simpa only [hfun] using permAverage_zeroSum_triple_fourth φ hφ (by omega) hkm.symm hlm.symm hkl
  have hcard : (((((Finset.univ : Finset (Fin N)).erase k).erase l).erase m).card : ℝ) =
      (N : ℝ) - 3 := by
    rw [Finset.card_erase_of_mem hmmem, Finset.card_erase_of_mem hlmem,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      show N - 1 - 1 - 1 = N - 3 by omega,
      Nat.cast_sub (by omega : 3 ≤ N), Nat.cast_ofNat]
  have hrest : (∑ j ∈ ((Finset.univ.erase k).erase l).erase m,
      permAverage (fun σ => φ (σ k) * φ (σ l) * φ (σ m) * φ (σ j))) = ((N : ℝ) - 3) * c := by
    rw [Finset.sum_congr rfl (g := fun _ => c), Finset.sum_const, nsmul_eq_mul, hcard]
    intro j hj
    have hjm : m ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hjl : l ≠ j := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm
    have hjk : k ≠ j :=
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).symm
    have hswapk : Equiv.swap t j k = k := Equiv.swap_apply_of_ne_of_ne hkt hjk
    have hswapl : Equiv.swap t j l = l := Equiv.swap_apply_of_ne_of_ne hlt hjl
    have hswapm : Equiv.swap t j m = m := Equiv.swap_apply_of_ne_of_ne hmt hjm
    have h := permAverage_mul_right
      (fun σ => φ (σ k) * φ (σ l) * φ (σ m) * φ (σ t)) (Equiv.swap t j)
    simpa [hswapk, hswapl, hswapm] using h
  rw [hdiagk, hdiagl, hdiagm, hrest] at hsum
  field_simp [hN0, hN1, hN2] at hsum
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hN0 hN1) hN2) hN3)).2
  linear_combination hsum

private lemma rank_power_one (n : ℕ) :
    ∑ j : Fin n, (((j : ℕ) : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- The centered ranks sum to zero under every permutation, including the empty population. -/
public theorem sum_centered_rank_zero (σ : Equiv.Perm (Fin N)) :
    (∑ i : Fin N, ((((σ i : Fin N) : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / 2)) = 0 := by
  rw [Equiv.sum_comp σ (fun a : Fin N => ((a : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / 2)]
  simp only [Finset.sum_sub_distrib, rank_power_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma rank_power_two (n : ℕ) :
    ∑ j : Fin n, (((j : ℕ) : ℝ) + 1) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma rank_power_three (n : ℕ) :
    ∑ j : Fin n, (((j : ℕ) : ℝ) + 1) ^ 3 = (n : ℝ) ^ 2 * (n + 1) ^ 2 / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma rank_power_four (n : ℕ) :
    ∑ j : Fin n, (((j : ℕ) : ℝ) + 1) ^ 4 =
      (n : ℝ) * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) / 30 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private theorem sum_centered_rank_fourth (n : ℕ) :
    ∑ j : Fin n, ((((j : ℕ) : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 4 =
      (n : ℝ) * (n ^ 2 - 1) * (3 * n ^ 2 - 7) / 240 := by
  have hexpand (j : Fin n) :
      ((((j : ℕ) : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 4 =
        (((j : ℕ) : ℝ) + 1) ^ 4 -
          (2 * ((n : ℝ) + 1)) * (((j : ℕ) : ℝ) + 1) ^ 3 +
          (3 * ((n : ℝ) + 1) ^ 2 / 2) * (((j : ℕ) : ℝ) + 1) ^ 2 -
          (((n : ℝ) + 1) ^ 3 / 2) * (((j : ℕ) : ℝ) + 1) + ((n : ℝ) + 1) ^ 4 / 16 := by ring
  have hlinear := rank_power_one n
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hlinear
  have hval : (∑ j : Fin n, ((j : ℕ) : ℝ)) = (n : ℝ) * (n - 1) / 2 := by
    linarith
  simp only [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    rank_power_two, rank_power_three, rank_power_four,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hval]
  ring

/-- **The five fourth moments of centered ranks.** Let `N ≥ 4` and let
`Y_i = σ i + 1 - (N + 1)/2` for a uniform permutation `σ` of the `N` positions. Write
`P2 = N * (N^2 - 1) / 12` and `P4 = N * (N^2 - 1) * (3 * N^2 - 7) / 240` for the
population sums of squares and fourth powers. The indices denoted by different letters are
pairwise distinct.

* `E[Y_i^4] = P4 / N`.
* `E[Y_i^3 * Y_j] = -P4 / (N * (N - 1))`.
* `E[Y_i^2 * Y_j^2] = (P2^2 - P4) / (N * (N - 1))`.
* `E[Y_i^2 * Y_j * Y_k] = (2 * P4 - P2^2) / (N * (N - 1) * (N - 2))`.
* `E[Y_i * Y_j * Y_k * Y_l] = (3 * P2^2 - 6 * P4) / (N * (N - 1) * (N - 2) * (N - 3))`. -/
public theorem centered_rank_fourth_moments (hN : 4 ≤ N) :
    let y : Fin N → ℝ := fun a => ((a : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / 2
    let P2 := (N : ℝ) * (N ^ 2 - 1) / 12
    let P4 := (N : ℝ) * (N ^ 2 - 1) * (3 * N ^ 2 - 7) / 240
    (∀ k : Fin N, permAverage (fun σ => y (σ k) ^ 4) = P4 / N) ∧
      (∀ k l : Fin N, k ≠ l → permAverage (fun σ => y (σ k) ^ 3 * y (σ l)) =
        -P4 / ((N : ℝ) * (N - 1))) ∧
      (∀ k l : Fin N, k ≠ l → permAverage (fun σ => y (σ k) ^ 2 * y (σ l) ^ 2) =
        (P2 ^ 2 - P4) / ((N : ℝ) * (N - 1))) ∧
      (∀ k l m : Fin N, k ≠ l → k ≠ m → l ≠ m →
        permAverage (fun σ => y (σ k) ^ 2 * y (σ l) * y (σ m)) =
          (2 * P4 - P2 ^ 2) / ((N : ℝ) * (N - 1) * (N - 2))) ∧
      (∀ k l m t : Fin N, k ≠ l → k ≠ m → k ≠ t → l ≠ m → l ≠ t → m ≠ t →
        permAverage (fun σ => y (σ k) * y (σ l) * y (σ m) * y (σ t)) =
          (3 * P2 ^ 2 - 6 * P4) / ((N : ℝ) * (N - 1) * (N - 2) * (N - 3))) := by
  let y : Fin N → ℝ := fun a => ((a : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / 2
  have hy : ∑ a, y a = 0 := by
    simp only [y, Finset.sum_sub_distrib, rank_power_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hP2 : ∑ a, y a ^ 2 = (N : ℝ) * (N ^ 2 - 1) / 12 := by
    have hexpand (a : Fin N) : y a ^ 2 =
        (((a : ℕ) : ℝ) + 1) ^ 2 - ((N : ℝ) + 1) * (((a : ℕ) : ℝ) + 1) +
          ((N : ℝ) + 1) ^ 2 / 4 := by dsimp [y]; ring
    rw [Finset.sum_congr rfl (fun a _ => hexpand a), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, rank_power_two, rank_power_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hP4 : ∑ a, y a ^ 4 = (N : ℝ) * (N ^ 2 - 1) * (3 * N ^ 2 - 7) / 240 :=
    sum_centered_rank_fourth N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change permAverage (fun σ => y (σ k) ^ 4) = _
    rw [permAverage_apply (fun a => y a ^ 4) k, hP4]
  · intro k l hkl
    change permAverage (fun σ => y (σ k) ^ 3 * y (σ l)) = _
    rw [(permAverage_zeroSum_pair_fourth y hy (by omega) hkl).1, hP4]
  · intro k l hkl
    change permAverage (fun σ => y (σ k) ^ 2 * y (σ l) ^ 2) = _
    rw [(permAverage_zeroSum_pair_fourth y hy (by omega) hkl).2, hP2, hP4]
  · intro k l m hkl hkm hlm
    change permAverage (fun σ => y (σ k) ^ 2 * y (σ l) * y (σ m)) = _
    rw [permAverage_zeroSum_triple_fourth y hy (by omega) hkl hkm hlm, hP2, hP4]
  · intro k l m t hkl hkm hkt hlm hlt hmt
    change permAverage (fun σ => y (σ k) * y (σ l) * y (σ m) * y (σ t)) = _
    rw [permAverage_zeroSum_quad_fourth y hy hN hkl hkm hkt hlm hlt hmt, hP2, hP4]


/-- **Polynomial forms of the fourth moments of centered ranks.** Let `N ≥ 2` and let
`Y_i = σ i + 1 - (N + 1)/2` for a uniform permutation `σ` of the `N` positions.
The indices denoted by different letters are pairwise distinct.

* `E[Y_i^4] = (N^2 - 1) * (3 * N^2 - 7) / 240`.
* `E[Y_i^3 * Y_j] = -(N + 1) * (3 * N^2 - 7) / 240`.
* `E[Y_i^2 * Y_j^2] = (N + 1) * (5 * N^3 - 9 * N^2 - 5 * N + 21) / 720`.
* `E[Y_i^2 * Y_j * Y_k] = -(N + 1) * (N - 3) * (5 * N + 7) / 720`.
* `E[Y_i * Y_j * Y_k * Y_l] = (N + 1) * (5 * N + 7) / 240`.

The clauses with three or four distinct indices apply whenever the population has that many
positions. -/
public theorem centered_rank_fourth_moments_polynomial (hN : 2 ≤ N) :
    let y : Fin N → ℝ := fun a => ((a : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / 2
    (∀ k : Fin N, permAverage (fun σ => y (σ k) ^ 4) =
      ((N : ℝ) ^ 2 - 1) * (3 * N ^ 2 - 7) / 240) ∧
      (∀ k l : Fin N, k ≠ l → permAverage (fun σ => y (σ k) ^ 3 * y (σ l)) =
        -((N : ℝ) + 1) * (3 * N ^ 2 - 7) / 240) ∧
      (∀ k l : Fin N, k ≠ l → permAverage (fun σ => y (σ k) ^ 2 * y (σ l) ^ 2) =
        ((N : ℝ) + 1) * (5 * N ^ 3 - 9 * N ^ 2 - 5 * N + 21) / 720) ∧
      (∀ k l m : Fin N, k ≠ l → k ≠ m → l ≠ m →
        permAverage (fun σ => y (σ k) ^ 2 * y (σ l) * y (σ m)) =
          -((N : ℝ) + 1) * (N - 3) * (5 * N + 7) / 720) ∧
      (∀ k l m t : Fin N, k ≠ l → k ≠ m → k ≠ t → l ≠ m → l ≠ t → m ≠ t →
        permAverage (fun σ => y (σ k) * y (σ l) * y (σ m) * y (σ t)) =
          ((N : ℝ) + 1) * (5 * N + 7) / 240) := by
  classical
  let y : Fin N → ℝ := fun a => ((a : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / 2
  have hy : ∑ a, y a = 0 := by
    simp only [y, Finset.sum_sub_distrib, rank_power_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hP2 : ∑ a, y a ^ 2 = (N : ℝ) * (N ^ 2 - 1) / 12 := by
    have hexpand (a : Fin N) : y a ^ 2 =
        (((a : ℕ) : ℝ) + 1) ^ 2 - ((N : ℝ) + 1) * (((a : ℕ) : ℝ) + 1) +
          ((N : ℝ) + 1) ^ 2 / 4 := by dsimp [y]; ring
    rw [Finset.sum_congr rfl (fun a _ => hexpand a), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, rank_power_two, rank_power_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hP4 : ∑ a, y a ^ 4 = (N : ℝ) * (N ^ 2 - 1) * (3 * N ^ 2 - 7) / 240 :=
    sum_centered_rank_fourth N
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change permAverage (fun σ => y (σ k) ^ 4) = _
    rw [permAverage_apply (fun a => y a ^ 4) k, hP4]
    field_simp
  · intro k l hkl
    change permAverage (fun σ => y (σ k) ^ 3 * y (σ l)) = _
    rw [(permAverage_zeroSum_pair_fourth y hy hN hkl).1, hP4]
    field_simp [hN0, hN1]
    ring
  · intro k l hkl
    change permAverage (fun σ => y (σ k) ^ 2 * y (σ l) ^ 2) = _
    rw [(permAverage_zeroSum_pair_fourth y hy hN hkl).2, hP2, hP4]
    field_simp [hN0, hN1]
    ring
  · intro k l m hkl hkm hlm
    have hN3 : 3 ≤ N := by
      have hcard : ({k, l, m} : Finset (Fin N)).card = 3 := by simp [hkl, hkm, hlm]
      have hle := Finset.card_le_univ ({k, l, m} : Finset (Fin N))
      simpa only [hcard, Fintype.card_fin] using hle
    have hN2 : (N : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      linarith
    change permAverage (fun σ => y (σ k) ^ 2 * y (σ l) * y (σ m)) = _
    rw [permAverage_zeroSum_triple_fourth y hy hN3 hkl hkm hlm, hP2, hP4]
    field_simp [hN0, hN1, hN2]
    ring
  · intro k l m t hkl hkm hkt hlm hlt hmt
    have hN4 : 4 ≤ N := by
      have hcard : ({k, l, m, t} : Finset (Fin N)).card = 4 := by
        simp [hkl, hkm, hkt, hlm, hlt, hmt]
      have hle := Finset.card_le_univ ({k, l, m, t} : Finset (Fin N))
      simpa only [hcard, Fintype.card_fin] using hle
    have hN2 : (N : ℝ) - 2 ≠ 0 := by
      have : (4 : ℝ) ≤ N := by exact_mod_cast hN4
      linarith
    have hN3 : (N : ℝ) - 3 ≠ 0 := by
      have : (4 : ℝ) ≤ N := by exact_mod_cast hN4
      linarith
    change permAverage (fun σ => y (σ k) * y (σ l) * y (σ m) * y (σ t)) = _
    rw [permAverage_zeroSum_quad_fourth y hy hN4 hkl hkm hkt hlm hlt hmt, hP2, hP4]
    field_simp [hN0, hN1, hN2, hN3]
    ring

end MathlibExt.Probability.Statistics.KruskalWallis
