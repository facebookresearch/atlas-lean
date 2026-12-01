/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.KruskalWallis

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp upper bound for the Kruskal–Wallis statistic

For `N ≥ 1` positions assigned to `C` nonempty samples of sizes `n_i`, with distinct ranks
`1, …, N`, the statistic `H` is nonnegative and at most `(N³ - ∑ n_i³) / (N (N + 1))`.
Assigning each sample a consecutive block of ranks attains the upper bound.
The one-position case also satisfies the bound: its only sample has one rank and `H = 0`.

## References

* William H. Kruskal, *A Nonparametric Test for the Several Sample Problem*, The Annals of
  Mathematical Statistics **23** (1952), 525–540, §7, p. 535, equations (7.1)–(7.2),
  and p. 526 for the centered form of `H`. https://www.jstor.org/stable/2236578
-/

namespace MathlibExt.Probability.Statistics.KruskalWallis

open WantedExt.Probability.Statistics.KruskalWallisWanted

variable {C N : ℕ}

-- The unnormalized within-sample sum of squares, expressed in terms of raw moments.
private noncomputable def scatter {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (∑ j, x j ^ 2) - (∑ j, x j) ^ 2 / Fintype.card ι

private theorem scatter_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (x : κ → ℝ) :
    scatter (fun j => x (e j)) = scatter x := by
  simp only [scatter, Equiv.sum_comp e x, Equiv.sum_comp e (fun j => x j ^ 2), Fintype.card_congr e]

-- The pairwise form is invariant under a common shift of all ranks.
private theorem scatter_eq_pairwise {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hn : 0 < Fintype.card ι) :
    scatter x = (∑ j, ∑ k, (x j - x k) ^ 2) / (2 * Fintype.card ι) := by
  have hExpand (j k : ι) : (x j - x k) ^ 2 = x j ^ 2 + x k ^ 2 - (2 * x j) * x k := by
    ring
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [hExpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  unfold scatter
  field_simp
  ring

private theorem sum_sq_consecutive (n : ℕ) :
    (∑ j : Fin n, ((j : ℕ) + 1 : ℝ) ^ 2) = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

private theorem scatter_consecutive {n : ℕ} (hn : 0 < n) (c : ℝ) :
    scatter (fun j : Fin n => (j : ℕ) + c) = ((n : ℝ) ^ 3 - n) / 12 := by
  have hcard : 0 < Fintype.card (Fin n) := by simpa using hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hSum : (∑ j : Fin n, ((j : ℕ) + 1 : ℝ)) = (n : ℝ) * (n + 1) / 2 := by
    have h : (∑ k ∈ Finset.range n, (k : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
      have h := congrArg (fun m : ℕ => (m : ℝ)) (Finset.sum_range_id_mul_two n)
      have hn₁ : 1 ≤ n := hn
      simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub hn₁, Nat.cast_one]
        using h
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ) + 1), Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    linarith
  calc
    _ = scatter (fun j : Fin n => (j : ℕ) + (1 : ℝ)) := by
      rw [scatter_eq_pairwise _ hcard, scatter_eq_pairwise _ hcard]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [scatter, sum_sq_consecutive, hSum, Fintype.card_fin]
      field_simp
      ring

-- In a strictly increasing list of integer ranks, the gaps dominate the gaps of its indices.
private theorem consecutive_sq_le {n : ℕ} {r : Fin n → ℕ} (hr : StrictMono r) (j k : Fin n) :
    ((j : ℕ) - (k : ℕ) : ℝ) ^ 2 ≤ ((r j : ℝ) - r k) ^ 2 := by
  obtain _ | n := n
  · exact j.elim0
  have hd : Monotone (fun l : Fin (n + 1) => (r l : ℤ) - (l.val : ℤ)) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro l
    have h := hr (Fin.castSucc_lt_succ (i := l))
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  have hforward (a b : Fin (n + 1)) (hab : a ≤ b) :
      ((b : ℕ) - (a : ℕ) : ℝ) ^ 2 ≤ ((r b : ℝ) - r a) ^ 2 := by
    have hgap : ((b : ℕ) : ℤ) - (a : ℕ) ≤ (r b : ℤ) - r a := by
      have h := hd hab
      dsimp at h
      omega
    have hab' : ((a : ℕ) : ℝ) ≤ (b : ℕ) := by exact_mod_cast hab
    have hr' : (r a : ℝ) ≤ r b := by exact_mod_cast hr.monotone hab
    exact (sq_le_sq₀ (sub_nonneg.mpr hab') (sub_nonneg.mpr hr')).mpr (by exact_mod_cast hgap)
  obtain h | h := le_total k j
  · exact hforward k j h
  · simpa only [← neg_sub ((j : ℕ) : ℝ) (k : ℕ), ← neg_sub (r j : ℝ) (r k), neg_sq]
      using hforward j k h

private theorem scatter_le_of_embedding {ι : Type*} [Fintype ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (hn : 0 < n) (r : ι ↪ ℕ) :
    ((n : ℝ) ^ 3 - n) / 12 ≤ scatter (fun j => (r j : ℝ)) := by
  let s : Finset ℕ := Finset.univ.map r
  have hs : s.card = n := by simp [s, hcard]
  let e : Fin n ≃ ι := (s.orderIsoOfFin hs).toEquiv.trans <|
    (Finset.equivMap r Finset.univ).symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have he (j : Fin n) : r (e j) = s.orderEmbOfFin hs j := by
    change r (↑((Finset.equivMap r Finset.univ).symm (s.orderIsoOfFin hs j))) = _
    rw [← Finset.equivMap_apply_coe, Equiv.apply_symm_apply, Finset.coe_orderIsoOfFin_apply]
  rw [← scatter_equiv e, ← scatter_consecutive hn 0]
  have hfin : 0 < Fintype.card (Fin n) := by simpa using hn
  rw [scatter_eq_pairwise _ hfin, scatter_eq_pairwise _ hfin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [add_zero, he]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
    consecutive_sq_le (s.orderEmbOfFin hs).strictMono j k

private theorem statistic_add_within (g : Fin N → Fin C) (hN : 0 < N)
    (σ : Equiv.Perm (Fin N)) :
    (N : ℝ) * (N + 1) / 12 * kruskalWallis g σ +
      ∑ i, scatter (fun k : {k // g k = i} => ((σ k : ℕ) + 1 : ℝ)) = ((N : ℝ) ^ 3 - N) / 12 := by
  let r (k : Fin N) : ℝ := (σ k : ℕ) + 1
  have hFiber (i : Fin C) (f : Fin N → ℝ) :
      (∑ k : {k // g k = i}, f k) = ∑ k ∈ Finset.univ.filter (fun k => g k = i), f k :=
    (Finset.sum_subtype _ (by simp) _).symm
  have hRank (i : Fin C) : (∑ k : {k // g k = i}, r k) = rankSum g σ i := by
    rw [hFiber]
    simp only [r, rankSum, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
  have hSq : (∑ i, ∑ k : {k // g k = i}, r k ^ 2) = (N : ℝ) * (N + 1) * (2 * N + 1) / 6 := by
    simp_rw [hFiber _ (fun k => r k ^ 2)]
    rw [Finset.sum_fiberwise]
    exact (Equiv.sum_comp σ (fun k => ((k : ℕ) + 1 : ℝ) ^ 2)).trans (sum_sq_consecutive N)
  change _ + ∑ i, scatter (fun k : {k // g k = i} => r k) = _
  have hCard (i : Fin C) : Fintype.card {k // g k = i} = sampleSize g i :=
    Fintype.card_subtype _
  simp only [scatter, Finset.sum_sub_distrib, hSq, hRank, hCard, kruskalWallis]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN₁ : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **Range of `H`.** For an assignment `g` of `N ≥ 1`
positions to `C` samples of sizes `n_i ≥ 1` and every ranking `σ`,
`0 ≤ H ≤ (N³ - ∑ n_i³) / (N (N + 1))`, and some ranking attains the upper bound.

Sources: W. H. Kruskal, "A nonparametric test for the several sample problem", Ann. Math. Statist.
23 (1952) 525–540, p. 535, equations (7.1)–(7.2); the lower bound is derived. -/
public theorem kruskalWallis_bounds (g : Fin N → Fin C) (hN : 0 < N)
    (hn : ∀ i, 0 < sampleSize g i) :
    (∀ σ, 0 ≤ kruskalWallis g σ ∧
      kruskalWallis g σ ≤ ((N : ℝ) ^ 3 - ∑ i, (sampleSize g i : ℝ) ^ 3) / (N * (N + 1))) ∧
      ∃ σ, kruskalWallis g σ = ((N : ℝ) ^ 3 - ∑ i, (sampleSize g i : ℝ) ^ 3) / (N * (N + 1)) := by
  have hSize : ∑ i, sampleSize g i = N := by
    simpa only [sampleSize, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)).symm
  have hWithin : (∑ i, ((sampleSize g i : ℝ) ^ 3 - sampleSize g i) / 12) =
      ((∑ i, (sampleSize g i : ℝ) ^ 3) - N) / 12 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hSize]
  have hCard (i : Fin C) : Fintype.card {k // g k = i} = sampleSize g i :=
    Fintype.card_subtype _
  have hDenom : (0 : ℝ) < N * (N + 1) := by positivity
  constructor
  · intro σ
    refine ⟨?_, ?_⟩
    · rw [kruskalWallis_eq_sum_sq g hN hn σ]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    · have hWithinLe : (∑ i, ((sampleSize g i : ℝ) ^ 3 - sampleSize g i) / 12) ≤
          ∑ i, scatter (fun k : {k // g k = i} => ((σ k : ℕ) + 1 : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        let r : {k // g k = i} ↪ ℕ :=
          ⟨fun k => (σ k : ℕ) + 1, fun _ _ h =>
            Subtype.ext (σ.injective (Fin.ext (Nat.add_right_cancel h)))⟩
        have h := scatter_le_of_embedding (hCard i) (hn i) r
        change _ ≤ scatter (fun k : {k // g k = i} => (((σ k : ℕ) + 1 : ℕ) : ℝ)) at h
        simpa only [Nat.cast_add, Nat.cast_one] using h
      rw [hWithin] at hWithinLe
      apply (le_div_iff₀ hDenom).2
      linarith only [statistic_add_within g hN σ, hWithinLe]
  · let e (i : Fin C) : {k // g k = i} ≃ Fin (sampleSize g i) := Fintype.equivFinOfCardEq (hCard i)
    let σ : Equiv.Perm (Fin N) :=
      (Equiv.sigmaFiberEquiv g).symm.trans <|
        (Equiv.sigmaCongrRight e).trans <| finSigmaFinEquiv.trans (finCongr hSize)
    have hBlock (i : Fin C) (j : Fin (sampleSize g i)) :
        (σ ((e i).symm j) : ℕ) = (∑ l : Fin i, sampleSize g (Fin.castLE i.isLt.le l)) + j := by
      have hs : (Equiv.sigmaFiberEquiv g).symm ((e i).symm j).val = ⟨i, (e i).symm j⟩ :=
        (Equiv.symm_apply_eq _).2 rfl
      simp only [σ, Equiv.trans_apply, hs, Equiv.sigmaCongrRight_apply, Equiv.apply_symm_apply,
        finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
    have hScatter (i : Fin C) : scatter (fun k : {k // g k = i} => ((σ k : ℕ) + 1 : ℝ)) =
        ((sampleSize g i : ℝ) ^ 3 - sampleSize g i) / 12 := by
      rw [← scatter_equiv (e i).symm]
      simp_rw [hBlock, Nat.cast_add]
      let c : ℝ := ↑(∑ l : Fin i, sampleSize g (Fin.castLE i.isLt.le l)) + 1
      simpa only [c, add_assoc, add_left_comm] using scatter_consecutive (hn i) c
    refine ⟨σ, (eq_div_iff hDenom.ne').2 ?_⟩
    have h := statistic_add_within g hN σ
    simp_rw [hScatter] at h
    rw [hWithin] at h
    linarith only [h]

end MathlibExt.Probability.Statistics.KruskalWallis
