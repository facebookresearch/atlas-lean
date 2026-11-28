/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LurothDiophantineApproximation

/-!
# The limsup of Lüroth power-approximation intervals

For every nonnegative real exponent $\tau$, the set of Lüroth $q^{-\tau}$-well approximable
numbers is the limsup over convergent triples of the open approximation windows intersected
with their half-open Lüroth cylinders.

## References

* Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric Properties and
  Conjectures*, INTEGERS 26 (2026), Article A45, pp. 1–20, Proposition 5; the proof uses
  the error bound and convergent recognition from Propositions 1 and 4.
* `MathlibExt.NumberTheory.LurothDiophantineApproximation`,
  `MetaMathlibExt.lurothWellApproximableSet_eq_limsup`, for the Lean argument that excludes
  the finite image of an initial segment when converting infinitely many triples to
  frequently many indices.
-/

namespace MetaMathlibExt

open Filter

private theorem powerRadius_eq {q : ℕ} (hq : 0 < q) (τ : ℝ) :
    ((q : ℝ) ^ τ)⁻¹ / q = ((q : ℝ) ^ (1 + τ))⁻¹ := by
  rw [Real.rpow_add (Nat.cast_pos.mpr hq), Real.rpow_one, mul_inv_rev, div_eq_mul_inv]

/-- **Lüroth $q^{-\tau}$-well approximable numbers as a limsup over convergent triples.** Let
$\tau \ge 0$ and let $L(\tau)$ be the set of Lüroth $\psi$-well approximable numbers for
$\psi(q) = q^{-\tau}$. For a triple $t = (c, Q, d)$ in the set $S$ of Lüroth convergent triples, put
$B_t = (c, c + Q^{-(1+\tau)}) \cap (c, c + 1/((d - 1)Q)]$. Then $L(\tau)$ consists of the real
numbers $x$ that lie in $B_t$ for infinitely many $t \in S$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Proposition 5. -/
public theorem lurothWellApproximableSet_rpow_eq_limsup (τ : ℝ) (hτ : 0 ≤ τ) :
    lurothWellApproximableSet (fun q => ((q : ℝ) ^ τ)⁻¹) =
      {x | {t ∈ lurothTripleSet |
        x ∈ Set.Ioo (t.1 : ℝ) (t.1 + ((t.2.1 : ℝ) ^ (1 + τ))⁻¹) ∩
          Set.Ioc (t.1 : ℝ) (t.1 + (((t.2.2 : ℝ) - 1) * t.2.1)⁻¹)}.Infinite} := by
  ext x
  let triple (n : ℕ) : ℚ × ℕ × ℕ :=
    (lurothConvergent (lurothDigitSeq x) n, lurothDenominator (lurothDigitSeq x) n,
      lurothDigitSeq x n)
  let s := {t ∈ lurothTripleSet |
    x ∈ Set.Ioo (t.1 : ℝ) (t.1 + ((t.2.1 : ℝ) ^ (1 + τ))⁻¹) ∩
      Set.Ioc (t.1 : ℝ) (t.1 + (((t.2.2 : ℝ) - 1) * t.2.1)⁻¹)}
  change x ∈ lurothWellApproximableSet _ ↔ s.Infinite
  rw [mem_lurothWellApproximableSet_iff]
  have scale_pos {y : ℝ} (hy : y ∈ Set.Ioc 0 1) (n : ℕ) :
      0 < ((lurothDigitSeq y n : ℝ) - 1) * lurothDenominator (lurothDigitSeq y) n := by
    obtain ⟨hpos, hle⟩ := lurothConvergent_lt_le y hy n
    exact one_div_pos.mp (hpos.trans_le hle)
  have denom_ne_zero {y : ℝ} (hy : y ∈ Set.Ioc 0 1) (n : ℕ) :
      lurothDenominator (lurothDigitSeq y) n ≠ 0 :=
    Nat.cast_ne_zero.mp (right_ne_zero_of_mul (scale_pos hy n).ne')
  constructor
  · rintro ⟨hx, hf⟩ hfin
    have hmono : StrictMono (fun n => (triple n).1) := by
      apply strictMono_nat_of_lt_succ
      intro n
      change lurothConvergent (lurothDigitSeq x) n < lurothConvergent (lurothDigitSeq x) (n + 1)
      rw [lurothConvergent_succ, lt_add_iff_pos_right]
      exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (denom_ne_zero hx _)))
    have hinj : Function.Injective triple := fun _ _ he => hmono.injective (congrArg Prod.fst he)
    obtain ⟨N, hN⟩ := (hfin.preimage hinj.injOn).bddAbove
    obtain ⟨n, hn, herr⟩ := frequently_atTop.mp hf (N + 1)
    obtain ⟨hpos, hle⟩ := lurothConvergent_lt_le x hx n
    rw [abs_of_pos hpos, powerRadius_eq (Nat.pos_of_ne_zero (denom_ne_zero hx n))] at herr
    have hm : triple n ∈ s := ⟨mem_lurothTripleSet_iff.mpr ⟨x, hx, n, rfl⟩,
      ⟨sub_pos.mp hpos, (sub_lt_iff_lt_add').mp herr⟩,
      ⟨sub_pos.mp hpos, (sub_le_iff_le_add').mp (by simpa only [one_div] using hle)⟩⟩
    exact (Nat.not_succ_le_self N) (hn.trans (hN (show n ∈ triple ⁻¹' s from hm)))
  · intro hs
    have recognise (t : ℚ × ℕ × ℕ) (ht : t ∈ s) :
        x ∈ Set.Ioc 0 1 ∧ ∃ n, t = triple n := by
      obtain ⟨y, hy, n, rfl⟩ := mem_lurothTripleSet_iff.mp ht.1
      let q := lurothDenominator (lurothDigitSeq y) n
      have hq : 0 < q := Nat.pos_of_ne_zero (denom_ne_zero hy n)
      have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hrad : ((q : ℝ) ^ (1 + τ))⁻¹ ≤ 1 / (q : ℝ) := by
        rw [← powerRadius_eq hq]
        exact div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ (Real.one_le_rpow hq₁ hτ))
          (Nat.cast_nonneg _)
      have hx : x ∈ Set.Ioc 0 1 := Set.Ioo_subset_Ioc_self
        (Ioo_subset_Ioo_of_mem_lurothTripleSet ht.1
          ⟨ht.2.1.1, ht.2.1.2.trans_le (add_le_add_right hrad _)⟩)
      have hpos := sub_pos.mpr ht.2.2.1
      have hle := (sub_le_iff_le_add').mpr ht.2.2.2
      rw [← one_div] at hle
      have ha := scale_pos hy n
      obtain ⟨hc, hden, hd⟩ :=
        exists_lurothConvergent_eq_of_mem_lurothTripleSet.triple_eq_of_scaled_remainder hx hy n
          ⟨mul_pos ha hpos, by simpa only [mul_comm] using (le_div_iff₀ ha).mp hle⟩
      exact ⟨hx, n, by simp only [triple, hc, hden, hd]⟩
    obtain ⟨t, ht⟩ := hs.nonempty
    have hx := (recognise t ht).1
    refine ⟨hx, frequently_atTop.mpr fun N => ?_⟩
    obtain ⟨u, hu, hu'⟩ := hs.exists_notMem_finite ((Set.finite_Iio N).image triple)
    obtain ⟨_, n, rfl⟩ := recognise u hu
    refine ⟨n, le_of_not_gt (fun hn => hu' ⟨n, hn, rfl⟩), ?_⟩
    rw [abs_of_pos (sub_pos.mpr hu.2.1.1), powerRadius_eq (Nat.pos_of_ne_zero (denom_ne_zero hx n))]
    exact (sub_lt_iff_lt_add').mpr hu.2.1.2

end MetaMathlibExt
