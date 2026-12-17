/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalEntropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.Hamming
import MathlibExt.InformationTheory.InformationMeasures
import MathlibExt.InformationTheory.HammingBallVolume
import MathlibExt.InformationTheory.LogSum
import Mathlib.Analysis.Convex.Jensen

/-!
# Conditional entropy and mean Hamming distortion

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §6.4, Proposition 6.6, (6.7), pp. 112–113, gives the conditional entropy
bound for a positive block length and the actual mean symbol error rate. This formulation uses
bits and also proves the empty-block case, taking the mean error to be zero.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
-/

public section

namespace InformationTheory

open Finset Real

private theorem mass_sum {α : Type*} [Fintype α] (p : PMF α) : ∑ x, (p x).toReal = 1 := by
  have h := congrArg ENNReal.toReal p.tsum_coe
  rwa [ENNReal.tsum_toReal_eq (fun x ↦ p.apply_ne_top x), tsum_fintype, ENNReal.toReal_one] at h

private theorem entropy_le_distinguished {α : Type*} [Fintype α] (p : PMF α) (a : α)
    (hq : 2 ≤ Fintype.card α) :
    shannonEntropy p ≤ qaryEntropy (Fintype.card α) (1 - (p a).toReal) / log 2 := by
  classical
  let e := 1 - (p a).toReal
  let s := (univ : Finset α).erase a
  have he : ∑ b ∈ s, (p b).toReal = e := by
    have h := add_sum_erase univ (fun b ↦ (p b).toReal) (mem_univ a)
    rw [mass_sum] at h
    dsimp [s, e]; linarith
  have hk : (s.card : ℝ) = Fintype.card α - 1 := by
    simp [s, Nat.cast_sub (by omega : 1 ≤ Fintype.card α)]
  have hs : (s.card : ℝ) ≠ 0 := by
    rw [hk]
    exact sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card α ≠ 1))
  have h := Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div s (fun b ↦ (p b).toReal) (fun _ ↦ 1)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ zero_lt_one)
  simp only [he, sum_const, nsmul_eq_mul, mul_one, div_one] at h
  have hlog : e * log (e / s.card) = e * log e - e * log s.card := by
    by_cases hz : e = 0
    · simp [hz]
    · rw [log_div hz hs, mul_sub]
  rw [hlog, hk] at h
  rw [shannonEntropy, div_le_div_iff_of_pos_right (log_pos one_lt_two),
    ← add_sum_erase univ (fun b ↦ negMulLog (p b).toReal) (mem_univ a)]
  change negMulLog (p a).toReal + (∑ b ∈ s, negMulLog (p b).toReal) ≤ qaryEntropy _ e
  rw [MathlibExt.InformationTheory.HammingBallVolume.qaryEntropy_eq,
    show 1-e = (p a).toReal by dsimp [e]; ring]
  simp only [negMulLog_def, neg_mul, sum_neg_distrib]
  linarith

private theorem entropy_word_le {α : Type*} [Fintype α] {n : ℕ} (p : PMF (Fin n → α)) :
    shannonEntropy p ≤ ∑ i : Fin n, shannonEntropy (p.map (fun x ↦ x i)) := by
  induction n with
  | zero => simpa using shannonEntropy_le_logb_card p
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) ↦ α)).symm
    have h := shannonEntropy_le_add (p.map e)
    rw [shannonEntropy_map_equiv] at h
    have ht := ih (p.map (fun x ↦ Fin.tail x))
    rw [Fin.sum_univ_succ]
    apply h.trans
    simp only [PMF.map_comp] at ht ⊢
    exact add_le_add le_rfl ht

private abbrev Word (n : ℕ) (α : Type*) := Fin n → α

private def errorWord {n : ℕ} {α : Type*} [DecidableEq α] (a : α)
    (z : Word n α × Word n α) : Word n α :=
  fun i ↦ Equiv.swap (z.2 i) a (z.1 i)

private theorem error_eq {n : ℕ} {α : Type*} [DecidableEq α] (a : α) (z : Word n α × Word n α)
    (i : Fin n) : errorWord a z i = a ↔ z.1 i = z.2 i := by
  have h : Equiv.swap (z.2 i) a (z.1 i) = Equiv.swap (z.2 i) a (z.2 i) ↔ z.1 i = z.2 i :=
    (Equiv.swap (z.2 i) a).injective.eq_iff
  rwa [Equiv.swap_apply_left] at h

private theorem conditional_le_error {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (p : PMF (Word n α × Word n α)) (a : α) :
    finiteConditionalEntropy (p.map (Equiv.prodComm _ _)) ≤
      shannonEntropy (p.map (errorWord a)) := by
  let f (z : Word n α × Word n α) := (z.2, errorWord a z)
  have hf : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    obtain ⟨hy,hz⟩ := Prod.mk.inj h
    change y = y' at hy
    subst y'
    congr 1
    funext i
    exact (Equiv.swap (y i) a).injective (congrFun hz i)
  have h₁ := shannonEntropy_eq_add_finiteConditionalEntropy (p.map (Equiv.prodComm _ _))
  have h₂ := shannonEntropy_eq_add_finiteConditionalEntropy (p.map f)
  rw [shannonEntropy_map_equiv, PMF.map_comp] at h₁
  rw [shannonEntropy_map_of_injective p f hf, PMF.map_comp] at h₂
  have h₃ := finiteConditionalEntropy_le (p.map f)
  rw [PMF.map_comp] at h₃
  change shannonEntropy p = shannonEntropy (p.map Prod.snd) + _ at h₁ h₂
  change _ ≤ shannonEntropy (p.map (errorWord a)) at h₃
  linarith

private theorem sum_error {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (p : PMF (Word n α × Word n α)) (a : α) :
    ∑ i : Fin n, (1 - ((p.map fun z ↦ errorWord a z i) a).toReal) =
      ∑ z, (p z).toReal * hammingDist z.1 z.2 := by
  have hi (i : Fin n) : 1 - ((p.map fun z ↦ errorWord a z i) a).toReal =
      ∑ z, (p z).toReal * (if z.1 i ≠ z.2 i then 1 else 0) := by
    have h := sum_toReal_mul_comp p (fun z ↦ errorWord a z i) (fun b ↦ if b = a then (0 : ℝ) else 1)
    have hd (b : α) : (if b = a then (0 : ℝ) else 1) = 1 - (if b = a then 1 else 0) := by
      split <;> norm_num
    conv_rhs at h => simp only [hd, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib,
      mass_sum, sum_ite_eq', mem_univ, ite_true]
    rw [← h]
    apply sum_congr rfl
    intro z _
    by_cases he : z.1 i = z.2 i <;> simp [error_eq, he]
  simp only [hi]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum]
  congr 1
  simp only [hammingDist, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- **Block Hamming conditional-entropy bound.** Let $p$ be the joint law of words $(X,Y)$ on a
finite alphabet of $q\ge2$ letters, with words of length $n$. Write $\delta$ for the expected
fraction of unequal positions (zero when $n=0$) and $h_2$ for binary entropy in bits. Then
$H(X\mid Y)\le n[h_2(\delta)+\delta\log_2(q-1)]$ in bits.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §6.4, Proposition 6.6, (6.7), pp. 112–113, gives the conditional entropy
bound for a positive block length and the actual mean symbol error rate. This formulation uses
bits and also proves the empty-block case, taking the mean error to be zero.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem finiteConditionalEntropy_le_blockHamming {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (p : PMF ((Fin n → α) × (Fin n → α))) (hq : 2 ≤ Fintype.card α) :
    let δ := (∑ z, (p z).toReal * (hammingDist z.1 z.2 : ℝ)) / n
    finiteConditionalEntropy (p.map (Equiv.prodComm _ _)) ≤
      n * (binEntropy δ / log 2 + δ * logb 2 ((Fintype.card α : ℝ) - 1)) := by
  classical
  intro δ
  have hnonempty : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let a := Classical.choice hnonempty
  let v (i : Fin n) := p.map (fun z ↦ errorWord a z i)
  let d (i : Fin n) := 1 - (v i a).toReal
  have hs : ∑ i, d i = ∑ z, (p z).toReal * (hammingDist z.1 z.2 : ℝ) := sum_error p a
  have h₁ := (conditional_le_error p a).trans (entropy_word_le (p.map (errorWord a)))
  simp only [PMF.map_comp] at h₁
  change _ ≤ ∑ i, shannonEntropy (v i) at h₁
  have h₂ := sum_le_sum (s := univ) (fun i _ ↦ entropy_le_distinguished (v i) a hq)
  have h := h₁.trans h₂
  change _ ≤ ∑ i, qaryEntropy (Fintype.card α) (d i) / log 2 at h
  by_cases hn : n = 0
  · subst n
    simpa using h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hmem (i : Fin n) : d i ∈ Set.Icc 0 1 := by
    have hle : (v i a).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((v i).coe_le_one a)
    exact ⟨sub_nonneg.mpr hle, sub_le_self _ ENNReal.toReal_nonneg⟩
  have hJ := (Real.strictConcaveOn_qaryEntropy (q := Fintype.card α)).concaveOn.le_map_centerMass
    (t := (univ : Finset (Fin n))) (w := fun _ ↦ (1 : ℝ)) (p := d)
    (fun _ _ ↦ zero_le_one) (by simpa using hn') (fun i _ ↦ hmem i)
  simp only [centerMass, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul, one_mul, inv_mul_eq_div, hs] at hJ
  change (∑ i, qaryEntropy (Fintype.card α) (d i)) / n ≤ qaryEntropy (Fintype.card α) δ at hJ
  rw [← sum_div] at h
  apply h.trans
  calc (∑ i, qaryEntropy (Fintype.card α) (d i)) / log 2
      ≤ (qaryEntropy (Fintype.card α) δ * n) / log 2 :=
        div_le_div_of_nonneg_right ((div_le_iff₀ hn').mp hJ) (log_pos one_lt_two).le
    _ = _ := by
      rw [MathlibExt.InformationTheory.HammingBallVolume.qaryEntropy_eq,
        binEntropy_eq_negMulLog_add_negMulLog_one_sub, logb]
      simp only [negMulLog_def]; ring

end InformationTheory
