/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# 2-adic multisection of the infinite q-Pochhammer symbol

For complex numbers `a` and `q` with `‖q‖ < 1`, `tprod_qPochhammer_shifted_twoAdic` writes the
infinite q-Pochhammer symbol `(a; q)∞` as the unconditional infinite product over `j ≥ 0` of
the ratios `(a * q ^ (2 ^ j - 1); q ^ 2 ^ (j+1))∞ / (a * q ^ (2 ^ (j+1) - 1); q ^ 2 ^ (j+1))∞`,
each raised to `2 ^ j`. Where all denominators are nonzero this is Vignat and Milgram,
Proposition 20, equation (167). For the statement on the whole open unit disk we set `x / 0 = 0`.

## References

* Christophe Vignat and Michael Milgram, *Curious Multisection Identities by Index Factorization*,
  Journal of Integer Sequences 27 (2024), Article 24.5.5,
  Proposition 20 (`jis-2024-24.5.5-prop-20`).
-/

namespace MetaMathlibExt

open QPochhammer

private theorem exists_hasProd_shiftedEuler_pow (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hbase : ∀ j : ℕ, ‖q ^ 2 ^ j‖ < 1)
    (hE : ∀ j : ℕ, qPochhammerInf (a * q ^ (2 ^ j - 1)) (q ^ 2 ^ j) (hbase j) ≠ 0) :
    ∃ L : ℂ, L ≠ 0 ∧ HasProd (fun j : ℕ =>
      qPochhammerInf (a * q ^ (2 ^ j - 1)) (q ^ 2 ^ j) (hbase j) ^ 2 ^ j) L := by
  let I := Σ j : ℕ, Fin (2 ^ j) × ℕ
  let f : I → ℂ := fun p => -((a * q ^ (2 ^ p.1 - 1)) * (q ^ 2 ^ p.1) ^ p.2.2)
  let g : I → ℝ := fun p => ‖a‖ / ‖q‖ * ‖q‖ ^ (2 ^ p.1) * ‖q‖ ^ p.2.2
  have hq0n : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
  have hC : 0 ≤ ‖a‖ / ‖q‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hg₀ : ∀ p : I, 0 ≤ g p := by
    intro p
    simp only [g]
    exact mul_nonneg (mul_nonneg hC (pow_nonneg (norm_nonneg _) _))
      (pow_nonneg (norm_nonneg _) _)
  have hgeom : Summable fun k : ℕ => ‖q‖ ^ k :=
    summable_geometric_of_lt_one (norm_nonneg _) hq
  have hrow : ∀ j : ℕ, Summable (fun p : Fin (2 ^ j) × ℕ => g ⟨j, p⟩) := by
    intro j
    exact (summable_prod_of_nonneg fun p => hg₀ ⟨j, p⟩).2
      ⟨fun _ => hgeom.mul_left (‖a‖ / ‖q‖ * ‖q‖ ^ (2 ^ j : ℕ)),
        (hasSum_fintype _).summable⟩
  have hweighted : Summable fun j : ℕ => ((2 ^ j : ℕ) : ℝ) * ‖q‖ ^ (2 ^ j) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (show ‖‖q‖‖ < 1 by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hq)
    have hs : Summable (fun n : ℕ => (n : ℝ) * ‖q‖ ^ n) := by
      simpa only [pow_one] using h
    exact hs.comp_injective (Nat.pow_right_injective (a := 2) (by decide))
  have hg : Summable g := by
    refine (summable_sigma_of_nonneg hg₀).2 ⟨hrow, ?_⟩
    refine (hweighted.mul_right (‖a‖ / ‖q‖ * ∑' k : ℕ, ‖q‖ ^ k)).congr fun j => ?_
    rw [(hrow j).tsum_prod]
    simp only [g, tsum_mul_left, tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hle : ∀ p : I, ‖f p‖ ≤ g p := by
    intro p
    have h2j : 1 ≤ 2 ^ p.1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hpow : ‖q‖ ^ (2 ^ p.1 - 1) = ‖q‖ ^ (2 ^ p.1) / ‖q‖ := by
      rw [eq_div_iff hq0n]
      conv_rhs => rw [← Nat.sub_add_cancel h2j]
      rw [pow_succ]
    have hkle : (‖q‖ ^ (2 ^ p.1)) ^ p.2.2 ≤ ‖q‖ ^ p.2.2 := by
      rw [← pow_mul, mul_comm (2 ^ p.1) p.2.2, pow_mul]
      calc (‖q‖ ^ p.2.2) ^ (2 ^ p.1) ≤ (‖q‖ ^ p.2.2) ^ 1 :=
            pow_le_pow_of_le_one (pow_nonneg (norm_nonneg _) _)
              (pow_le_one₀ (norm_nonneg _) hq.le) h2j
        _ = ‖q‖ ^ p.2.2 := pow_one _
    have hdecomp : ‖f p‖ = ‖a‖ * (‖q‖ ^ (2 ^ p.1 - 1) * (‖q‖ ^ (2 ^ p.1)) ^ p.2.2) := by
      simp only [f, norm_neg, norm_mul, norm_pow]
      ring
    have hgdecomp : g p = (‖a‖ / ‖q‖) * (‖q‖ ^ (2 ^ p.1) * ‖q‖ ^ p.2.2) := by
      simp only [g]
      ring
    rw [hdecomp, hgdecomp, hpow]
    have hfactor : ‖a‖ * (‖q‖ ^ (2 ^ p.1) / ‖q‖ * (‖q‖ ^ (2 ^ p.1)) ^ p.2.2)
        = (‖a‖ / ‖q‖) * (‖q‖ ^ (2 ^ p.1) * (‖q‖ ^ (2 ^ p.1)) ^ p.2.2) := by
      field_simp
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (norm_nonneg _) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left hkle (pow_nonneg (norm_nonneg _) _)
  have hf : Summable fun p : I => ‖f p‖ := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  let F : I → ℂ := fun p => 1 + f p
  have hm : Multipliable F := multipliable_one_add_of_summable hf
  let L : ℂ := ∏' p : I, F p
  have hfiber : ∀ j : ℕ, HasProd (fun p : Fin (2 ^ j) × ℕ => F ⟨j, p⟩)
      (qPochhammerInf (a * q ^ (2 ^ j - 1)) (q ^ 2 ^ j) (hbase j) ^ 2 ^ j) := by
    intro j
    have hfj : Summable (fun p : Fin (2 ^ j) × ℕ => ‖f ⟨j, p⟩‖) :=
      ((summable_sigma_of_nonneg fun p : I => norm_nonneg (f p)).mp hf).1 j
    have hj : Multipliable (fun p : Fin (2 ^ j) × ℕ => F ⟨j, p⟩) :=
      multipliable_one_add_of_summable (f := fun p => f ⟨j, p⟩) hfj
    have hinner : ∀ i : Fin (2 ^ j), HasProd (fun k : ℕ => F ⟨j, (i, k)⟩)
        (qPochhammerInf (a * q ^ (2 ^ j - 1)) (q ^ 2 ^ j) (hbase j)) := by
      intro i
      simpa only [F, f, ← sub_eq_add_neg] using
        hasProd_qPochhammerInf (a * q ^ (2 ^ j - 1)) (q ^ 2 ^ j) (hbase j)
    have hval : (∏' p : Fin (2 ^ j) × ℕ, F ⟨j, p⟩) =
        qPochhammerInf (a * q ^ (2 ^ j - 1)) (q ^ 2 ^ j) (hbase j) ^ 2 ^ j := by
      rw [hj.tprod_prod' (fun i => (hinner i).multipliable)]
      simp only [fun i => (hinner i).tprod_eq, tprod_fintype, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    exact hval ▸ hj.hasProd
  have hne : ∀ p : I, 1 + f p ≠ 0 := by
    intro p hz
    have h0 : HasProd (fun t : Fin (2 ^ p.1) × ℕ => F ⟨p.1, t⟩) 0 :=
      hasProd_zero_of_exists_eq_zero ⟨p.2, hz⟩
    have hcontra := (hfiber p.1).unique h0
    have hzero := (pow_eq_zero_iff (by positivity : 2 ^ p.1 ≠ 0)).mp hcontra
    exact hE p.1 hzero
  have hL : L ≠ 0 := tprod_one_add_ne_zero_of_summable (f := f) hne hf
  exact ⟨L, hL, HasProd.sigma (f := F) hm.hasProd hfiber⟩

/-- **$2$-adic multisection of the infinite $q$-Pochhammer symbol.** Write
$(x; y)_\infty = \prod_{k \ge 0} (1 - x y^k)$ for the infinite $q$-Pochhammer symbol, where $x$
and $y$ are complex and $|y| < 1$. For complex numbers $a$ and $q$ with $|q| < 1$,
$\prod_{j \ge 0} \bigl((a q^{2^j - 1}; q^{2^{j+1}})_\infty /
(a q^{2^{j+1} - 1}; q^{2^{j+1}})_\infty\bigr)^{2^j} = (a; q)_\infty$.
Where all denominators are nonzero this is Vignat and Milgram, Proposition 20, equation (167).
For the statement on the whole open unit disk we set $x/0 = 0$.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Proposition 20 (`jis-2024-24.5.5-prop-20`). -/
public theorem tprod_qPochhammer_shifted_twoAdic (a q : ℂ) (hq : ‖q‖ < 1) :
    ∏' j : ℕ, (QPochhammer.qPochhammerInf (a * q ^ (2 ^ j - 1)) (q ^ 2 ^ (j + 1))
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by positivity))
        / QPochhammer.qPochhammerInf (a * q ^ (2 ^ (j + 1) - 1)) (q ^ 2 ^ (j + 1))
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by positivity))) ^ 2 ^ j
      = QPochhammer.qPochhammerInf a q hq := by
  have hbase : ∀ j : ℕ, ‖q ^ 2 ^ j‖ < 1 := fun j => by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by positivity)
  let w : ℕ → ℂ := fun j => q ^ 2 ^ j
  let s : ℕ → ℂ := fun j => a * q ^ (2 ^ j - 1)
  let E : ℕ → ℂ := fun j => qPochhammerInf (s j) (w j) (hbase j)
  let A : ℕ → ℂ := fun j => qPochhammerInf (s j) (w (j + 1)) (hbase (j + 1))
  change (∏' j : ℕ, (A j / E (j + 1)) ^ 2 ^ j) = qPochhammerInf a q hq
  have hsq : ∀ j : ℕ, (w j) ^ 2 = w (j + 1) := by
    intro j
    simp only [w]
    rw [← pow_mul, pow_succ]
  have hss : ∀ j : ℕ, s (j + 1) = (s j) * w j := by
    intro j
    have hp : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h2j : 1 ≤ 2 ^ j := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hexp : 2 ^ (j + 1) - 1 = (2 ^ j - 1) + 2 ^ j := by omega
    simp only [s, w]
    rw [hexp, pow_add]
    ring
  have hsplit : ∀ j : ℕ, E j = A j * E (j + 1) := by
    intro j
    have h := qPochhammerInfRaw_split (s j) (w j) (hbase j) 2
    rw [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, hsq j,
      ← hss j] at h
    exact h
  have hs0 : s 0 = a := by
    have e1 : (2 : ℕ) ^ 0 - 1 = 0 := by decide
    simp only [s]
    rw [e1, pow_zero, mul_one]
  have hw0 : w 0 = q := by
    have e2 : (2 : ℕ) ^ 0 = 1 := pow_zero 2
    simp only [w, e2, pow_one]
  have hE0 : E 0 = qPochhammerInf a q hq := by simp only [E, hs0, hw0]
  by_cases hq0 : q = 0
  · subst hq0
    have hq0prod : ∀ (x : ℂ) (h : ‖(0 : ℂ)‖ < 1), qPochhammerInf x 0 h = 1 - x := by
      intro x h
      simp only [qPochhammerInf, qPochhammerInfRaw]
      have h1 : HasProd (fun n : ℕ => 1 - x * (0 : ℂ) ^ n) (1 - x * (0 : ℂ) ^ 0) :=
        hasProd_single 0 (fun b hb => by simp only [zero_pow hb, mul_zero, sub_zero])
      rw [h1.tprod_eq]
      simp
    have hfactor : ∀ j : ℕ, (A j / E (j + 1)) ^ 2 ^ j = (if j = 0 then 1 - a else 1) := by
      intro j
      have hA0 : ∀ (x : ℂ) (h : ‖(0 : ℂ) ^ 2 ^ (j + 1)‖ < 1),
          qPochhammerInf x ((0 : ℂ) ^ 2 ^ (j + 1)) h = 1 - x := by
        intro x h
        have hm : (2 : ℕ) ^ (j + 1) ≠ 0 := by positivity
        have hz : (0 : ℂ) ^ 2 ^ (j + 1) = 0 := zero_pow hm
        revert h
        rw [hz]
        intro h
        exact hq0prod x h
      simp only [A, E, s, w, hA0]
      by_cases hj : j = 0
      · subst hj
        rw [ite_eq_left rfl]
        have e1 : (2 : ℕ) ^ 0 - 1 = 0 := by decide
        have e3 : (2 : ℕ) ^ (0 + 1) - 1 = 1 := by decide
        rw [e1, e3]
        simp
      · rw [ite_eq_right hj]
        have h2j : (2 : ℕ) ^ j - 1 ≠ 0 := by
          have hle : 2 ≤ 2 ^ j := Nat.le_self_pow hj 2
          omega
        have h2j1 : (2 : ℕ) ^ (j + 1) - 1 ≠ 0 := by
          have hle : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) 2
          omega
        rw [zero_pow h2j, zero_pow h2j1]
        simp
    rw [tprod_congr hfactor]
    have hsingle : (∏' j : ℕ, (if j = 0 then 1 - a else 1)) = 1 - a := by simp
    rw [hsingle]
    exact (hq0prod a _).symm
  · by_cases hE : ∀ j : ℕ, E j ≠ 0
    · obtain ⟨L, hL, hB⟩ := exists_hasProd_shiftedEuler_pow a q hq hq0 hbase hE
      let B : ℕ → ℂ := fun j => E j ^ 2 ^ j
      have hB' : HasProd B L := hB
      have hB₀ : ∀ j : ℕ, B j ≠ 0 := fun j => pow_ne_zero _ (hE j)
      let U : ℕ → ℂˣ := fun j => Units.mk0 (B j) (hB₀ j)
      have hU : Multipliable U := ⟨Units.mk0 L hL,
        (Units.isEmbedding_val₀.isInducing.hasProd_iff (g := Units.coeHom ℂ) U _).mp hB'⟩
      have hshift := (multipliable_nat_add_iff 1).2 hU
      have hquot := hU.hasProd.div hshift.hasProd
      rw [hU.tprod_eq_zero_mul, mul_div_cancel_right] at hquot
      calc (∏' j : ℕ, (A j / E (j + 1)) ^ 2 ^ j) = (↑(U 0) : ℂ) := by
            refine ((hquot.map (Units.coeHom ℂ) Units.continuous_val).congr_fun
              fun j => ?_).tprod_eq
            change (A j / E (j + 1)) ^ 2 ^ j = E j ^ 2 ^ j / E (j + 1) ^ 2 ^ (j + 1)
            have hratio : A j / E (j + 1) = E j / E (j + 1) ^ (2 : ℕ) := by
              rw [hsplit j, pow_two, mul_div_mul_right _ _ (hE (j + 1))]
            rw [hratio, div_pow, ← pow_mul, pow_succ (2 : ℕ) j, Nat.mul_comm 2]
        _ = qPochhammerInf a q hq := by simp [U, B, E, s, w]
    · push Not at hE
      obtain ⟨j₀, hj₀⟩ := hE
      have aux : ∀ m : ℕ, E m = 0 → E 0 = 0 := by
        intro m
        induction m with
        | zero => intro h; exact h
        | succ m ih => intro h; exact ih (by simp [hsplit m, h])
      have hRHS : qPochhammerInf a q hq = 0 := by rw [← hE0]; exact aux j₀ hj₀
      have hfactor : ∃ j : ℕ, (A j / E (j + 1)) ^ 2 ^ j = 0 := by
        by_contra hall
        push Not at hall
        have hne : ∀ j : ℕ, E j ≠ 0 := by
          intro j
          have hfj := hall j
          have hdiv : A j / E (j + 1) ≠ 0 := by
            intro hz
            exact hfj (by rw [hz]; exact zero_pow (by positivity))
          have hA : A j ≠ 0 := by
            intro hz
            exact hdiv (by rw [hz]; exact zero_div _)
          have hEs : E (j + 1) ≠ 0 := by
            intro hz
            exact hdiv (by rw [hz]; exact div_zero _)
          rw [hsplit j]
          exact mul_ne_zero hA hEs
        exact hne j₀ hj₀
      have hLHS : (∏' j : ℕ, (A j / E (j + 1)) ^ 2 ^ j) = 0 :=
        (hasProd_zero_of_exists_eq_zero hfactor).tprod_eq
      rw [hLHS, hRHS]

end MetaMathlibExt
