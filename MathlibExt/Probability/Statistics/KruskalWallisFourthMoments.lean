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

The averaging and pair-reindexing arguments follow the private helpers in the repository's
`KruskalWallisRankSumMoments` module. No deferred statement or theorem is used.
-/

set_option autoImplicit false

namespace MathlibExt.Probability.Statistics.KruskalWallis

variable {N m : ℕ}

private lemma avg_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin N) → ℝ) :
    permAverage (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, permAverage (f i) := by
  simp only [permAverage, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma avg_const (a : ℝ) : permAverage (fun _ : Equiv.Perm (Fin N) => a) = a := by
  have h : (N.factorial : ℝ) ≠ 0 := by positivity
  simp only [permAverage, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma avg_mul_right (f : Equiv.Perm (Fin N) → ℝ) (π : Equiv.Perm (Fin N)) :
    permAverage (fun σ => f (σ * π)) = permAverage f := by
  simp only [permAverage]
  rw [Fintype.sum_equiv (Equiv.mulRight π) (fun x => f (x * π)) f (fun x => rfl)]

private noncomputable def actEmbeddings (π : Equiv.Perm (Fin N)) :
    (Fin m ↪ Fin N) ≃ (Fin m ↪ Fin N) where
  toFun f := f.trans π.toEmbedding
  invFun f := f.trans π.symm.toEmbedding
  left_inv f := by
    apply Function.Embedding.ext
    intro i
    exact π.symm_apply_apply (f i)
  right_inv f := by
    apply Function.Embedding.ext
    intro i
    exact π.apply_symm_apply (f i)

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
    have h := avg_mul_right (fun σ => F (f.trans σ.toEmbedding)) π
    simpa only [hfun] using h
  have hsum : (∑ g : Fin m ↪ Fin N,
      permAverage (fun σ => F (g.trans σ.toEmbedding))) = ∑ g, F g := by
    rw [← avg_sum]
    have hfun : (fun σ : Equiv.Perm (Fin N) => ∑ g : Fin m ↪ Fin N, F (g.trans σ.toEmbedding)) =
        fun _ => ∑ g, F g := by
      funext σ
      exact Equiv.sum_comp (actEmbeddings σ) F
    rw [hfun, avg_const]
  have hcard : (N.descFactorial m : ℝ) ≠ 0 := by
    let : Nonempty (Fin m ↪ Fin N) := ⟨f⟩
    have h : Fintype.card (Fin m ↪ Fin N) ≠ 0 := Fintype.card_ne_zero
    simpa using (Nat.cast_ne_zero.mpr h : (Fintype.card (Fin m ↪ Fin N) : ℝ) ≠ 0)
  simp only [hA, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  apply (eq_div_iff hcard).2
  rw [← hsum]
  ring

private lemma avg_apply (φ : Fin N → ℝ) (k : Fin N) :
    permAverage (fun σ => φ (σ k)) = (∑ a, φ a) / N := by
  let f : Fin 1 ↪ Fin N := Equiv.embeddingUnique.symm k
  let F : (Fin 1 ↪ Fin N) → ℝ := fun g => φ (g 0)
  have h := permAverage_embedding f F
  have hsum : (∑ g : Fin 1 ↪ Fin N, F g) = ∑ j, φ j :=
    Equiv.sum_comp Equiv.embeddingUnique φ
  rw [hsum] at h
  change permAverage (fun σ => φ (σ k)) = (∑ j, φ j) / (N.descFactorial 1 : ℝ) at h
  simpa only [Nat.descFactorial_one] using h

private lemma exists_perm_pair {k l k' l' : Fin N} (h : k ≠ l) (h' : k' ≠ l') :
    ∃ π : Equiv.Perm (Fin N), π k = k' ∧ π l = l' := by
  classical
  have hl : Equiv.swap k k' l ≠ k' := by
    intro e
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e
    exact h e.symm
  refine ⟨Equiv.swap (Equiv.swap k k' l) l' * Equiv.swap k k', ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hl.symm h'
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    exact Equiv.swap_apply_left _ _

private lemma avg_pair {k l k' l' : Fin N} (h : k ≠ l) (h' : k' ≠ l')
    (φ ψ : Fin N → ℝ) :
    permAverage (fun σ => φ (σ k') * ψ (σ l')) =
      permAverage (fun σ => φ (σ k) * ψ (σ l)) := by
  obtain ⟨π, hk, hl⟩ := exists_perm_pair h h'
  have := avg_mul_right (fun σ => φ (σ k) * ψ (σ l)) π
  simpa [hk, hl] using this

private lemma avg_const_mul (a : ℝ) (f : Equiv.Perm (Fin N) → ℝ) :
    permAverage (fun σ => a * f σ) = a * permAverage f := by
  simp only [permAverage, ← Finset.mul_sum, mul_div_assoc]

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
      rw [← avg_sum]
      have hfun : (fun σ : Equiv.Perm (Fin N) => ∑ j, φ (σ k) ^ 3 * φ (σ j)) = fun _ => 0 := by
        funext σ
        rw [← Finset.mul_sum, Equiv.sum_comp σ φ, hφ, mul_zero]
      rw [hfun, avg_const]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
    have hdiag : permAverage (fun σ => φ (σ k) ^ 3 * φ (σ k)) = (∑ a, φ a ^ 4) / N := by
      have hfun (σ : Equiv.Perm (Fin N)) : φ (σ k) ^ 3 * φ (σ k) = φ (σ k) ^ 4 := by ring
      simp only [hfun]
      exact avg_apply (fun a => φ a ^ 4) k
    have hrest : (∑ j ∈ Finset.univ.erase k,
        permAverage (fun σ => φ (σ k) ^ 3 * φ (σ j))) = ((N : ℝ) - 1) * c := by
      rw [Finset.sum_congr rfl (g := fun _ => c)]
      · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
        simp
      · intro j hj
        exact avg_pair hkl (Finset.ne_of_mem_erase hj).symm (fun a => φ a ^ 3) φ
    rw [hdiag, hrest] at hsum
    field_simp [hN0] at hsum
    apply (eq_div_iff (mul_ne_zero hN0 hN1)).2
    linear_combination hsum
  · set c := permAverage (fun σ => φ (σ k) ^ 2 * φ (σ l) ^ 2) with hc
    have hsum : (∑ j : Fin N, permAverage (fun σ => φ (σ k) ^ 2 * φ (σ j) ^ 2)) =
        (∑ a, φ a ^ 2) ^ 2 / N := by
      rw [← avg_sum]
      have hfun : (fun σ : Equiv.Perm (Fin N) => ∑ j, φ (σ k) ^ 2 * φ (σ j) ^ 2) =
          fun σ => (∑ a, φ a ^ 2) * φ (σ k) ^ 2 := by
        funext σ
        rw [← Finset.mul_sum, Equiv.sum_comp σ (fun a => φ a ^ 2)]
        ring
      rw [hfun, avg_const_mul, avg_apply (fun a => φ a ^ 2) k]
      ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
    have hdiag : permAverage (fun σ => φ (σ k) ^ 2 * φ (σ k) ^ 2) = (∑ a, φ a ^ 4) / N := by
      have hfun (σ : Equiv.Perm (Fin N)) : φ (σ k) ^ 2 * φ (σ k) ^ 2 = φ (σ k) ^ 4 := by ring
      simp only [hfun]
      exact avg_apply (fun a => φ a ^ 4) k
    have hrest : (∑ j ∈ Finset.univ.erase k,
        permAverage (fun σ => φ (σ k) ^ 2 * φ (σ j) ^ 2)) = ((N : ℝ) - 1) * c := by
      rw [Finset.sum_congr rfl (g := fun _ => c)]
      · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
        simp
      · intro j hj
        exact avg_pair hkl (Finset.ne_of_mem_erase hj).symm (fun a => φ a ^ 2) (fun a => φ a ^ 2)
    rw [hdiag, hrest] at hsum
    field_simp [hN0] at hsum
    apply (eq_div_iff (mul_ne_zero hN0 hN1)).2
    linear_combination hsum

private lemma exists_perm_triple {a b c a' b' c' : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ π : Equiv.Perm (Fin N), π a = a' ∧ π b = b' ∧ π c = c' := by
  classical
  obtain ⟨π, ha, hb⟩ := exists_perm_pair hab hab'
  have hca : π c ≠ a' := by
    intro e
    apply hac
    apply π.injective
    exact ha.trans e.symm
  have hcb : π c ≠ b' := by
    intro e
    apply hbc
    apply π.injective
    exact hb.trans e.symm
  refine ⟨Equiv.swap (π c) c' * π, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, ha]
    exact Equiv.swap_apply_of_ne_of_ne hca.symm hac'
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hb]
    exact Equiv.swap_apply_of_ne_of_ne hcb.symm hbc'
  · simp

private lemma avg_triple {a b c a' b' c' : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c')
    (φ ψ χ : Fin N → ℝ) :
    permAverage (fun σ => φ (σ a') * ψ (σ b') * χ (σ c')) =
      permAverage (fun σ => φ (σ a) * ψ (σ b) * χ (σ c)) := by
  obtain ⟨π, ha, hb, hc⟩ := exists_perm_triple hab hac hbc hab' hac' hbc'
  have := avg_mul_right (fun σ => φ (σ a) * ψ (σ b) * χ (σ c)) π
  simpa [ha, hb, hc] using this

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
    rw [← avg_sum]
    have hfun : (fun σ : Equiv.Perm (Fin N) => ∑ j, φ (σ k) ^ 2 * φ (σ l) * φ (σ j)) =
        fun _ => 0 := by
      funext σ
      rw [← Finset.mul_sum, Equiv.sum_comp σ φ, hφ, mul_zero]
    rw [hfun, avg_const]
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
    exact avg_triple hkl hkm hlm hkl hjk hjl (fun a => φ a ^ 2) φ φ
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
    rw [← avg_sum]
    have hfun : (fun σ : Equiv.Perm (Fin N) => ∑ j, φ (σ k) * φ (σ l) * φ (σ m) * φ (σ j)) =
        fun _ => 0 := by
      funext σ
      rw [← Finset.mul_sum, Equiv.sum_comp σ φ, hφ, mul_zero]
    rw [hfun, avg_const]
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
    have h := avg_mul_right (fun σ => φ (σ k) * φ (σ l) * φ (σ m) * φ (σ t)) (Equiv.swap t j)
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

/-- **The five fourth moments of centered ranks.** For a uniform rank permutation on `N ≥ 4`
positions, the fourth moments depend only on the equality pattern of their indices. The five
cases are one repeated index, multiplicities `3+1`, multiplicities `2+2`, multiplicities `2+1+1`,
and four distinct indices. Here `P2` and `P4` are the population sums of the squared and fourth
powers of the centered ranks, respectively. -/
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
    rw [avg_apply (fun a => y a ^ 4) k, hP4]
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


/-- **Polynomial forms of the fourth moments of centered ranks.** Cancellation gives formulas
without denominators `N-2` or `N-3`. The three- and four-distinct-position clauses are vacuous
when the population is too small, so only `N ≥ 2` is required for the entire bundle. -/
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
    rw [avg_apply (fun a => y a ^ 4) k, hP4]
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
