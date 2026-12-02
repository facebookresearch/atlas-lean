/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import MathlibExt.Analysis.Series.ThreeAdicParametricMultisection

/-!
# Parametric ternary dissection of the Euler product

Apply the additive ternary multisection to the real logarithms of the Euler factors, then
exponentiate. Even for a negative parameter the logarithms can be grouped absolutely:
`|p|^j` grows at most polynomially in `3^j`, whereas `q^(3^j)` decays geometrically in `3^j`.

* Christophe Vignat and Michael Milgram, *Curious Multisection Identities by Index Factorization*,
  Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 19, equation (151).
-/

namespace MetaMathlibExt

private theorem summable_ternary_weight {q : ℝ} (hq : 0 < q) (hq' : q < 1) (p : ℝ) :
    Summable fun j : ℕ => |p| ^ j * q ^ (3 ^ j : ℕ) := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt |p| (by norm_num : (1 : ℝ) < 3)
  have h := summable_pow_mul_geometric_of_norm_lt_one d (by simpa [Real.norm_eq_abs, abs_of_pos hq]
    using hq' : ‖q‖ < 1)
  refine (h.comp_injective (Nat.pow_right_injective (by decide : 2 ≤ 3))).of_nonneg_of_le
    (fun j => by positivity) fun j => ?_
  dsimp only [Function.comp_apply]
  push_cast
  rw [← pow_mul, Nat.mul_comm j d, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg p) hd.le j) (pow_nonneg hq.le _)

private noncomputable abbrev residueLog (q : ℝ) (r j k : ℕ) : ℝ :=
  Real.log (1 - q ^ ((3 * k + r) * 3 ^ j))

-- The same product majorant bounds all three progressions in the two independent indices.
private theorem summable_residueLog {q : ℝ} (hq : 0 < q) (hq' : q < 1) (p : ℝ) {r : ℕ}
    (hr : 0 < r) : Summable fun x : ℕ × ℕ => p ^ x.1 * residueLog q r x.1 x.2 := by
  have h := (summable_ternary_weight hq hq' p).mul_of_nonneg
    (summable_geometric_of_lt_one hq.le hq') (fun _ => by positivity) (fun _ => by positivity)
  refine (h.mul_right (1 - q)⁻¹).of_norm_bounded ?_
  rintro ⟨j, k⟩
  let n := (3 * k + r) * 3 ^ j
  have ht : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by decide)
  have hn : 3 ^ j + k ≤ n := by dsimp [n]; nlinarith [Nat.mul_le_mul hr ht]
  have hqpow : q ^ n ≤ q := by
    simpa only [pow_one] using pow_le_pow_of_le_one hq.le hq'.le (show 1 ≤ n by omega)
  have hx : 0 < 1 - q ^ n := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  change ‖p ^ j * Real.log (1 - q ^ n)‖ ≤ _
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (Real.log_nonpos hx.le (sub_le_self _ (pow_nonneg hq.le _)))]
  calc
    _ ≤ |p| ^ j * (q ^ n / (1 - q ^ n)) := by
      gcongr
      rw [le_div_iff₀ hx]
      field_simp [hx.ne'] at hlog
      linarith
    _ ≤ |p| ^ j * (q ^ (3 ^ j + k) / (1 - q)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div₀ (pow_nonneg hq.le _) (pow_le_pow_of_le_one hq.le hq'.le hn)
        (sub_pos.mpr hq') (sub_le_sub_left hqpow 1)
    _ = _ := by simp only [pow_add, div_eq_mul_inv]; ring

private noncomputable abbrev weightedResidue (q p : ℝ) (r : ℕ) (x : ℕ × ℕ) : ℝ :=
  p ^ x.1 * residueLog q r x.1 x.2

private noncomputable abbrev logBlock (q p : ℝ) (x : ℕ × ℕ) : ℝ :=
  weightedResidue q p 2 x + weightedResidue q p 1 x - weightedResidue q p 3 x * (p - 1)

-- The existing additive identity is complex-valued; its restriction to real logarithms
-- preserves the unconditional sums (including the sums in each fixed level).
private theorem hasSum_logBlock {q : ℝ} (hq : 0 < q) (hq' : q < 1) (p : ℝ) :
    HasSum (fun j : ℕ => ∑' k : ℕ, logBlock q p (j, k))
      (∑' m : ℕ, Real.log (1 - q ^ (m + 1))) := by
  have hs (r : ℕ) (hr : 0 < r) : Summable (weightedResidue q p r) :=
    summable_residueLog hq hq' p hr
  have h := ((hs 2 (by decide)).add (hs 1 (by decide))).sub ((hs 3 (by decide)).mul_right (p - 1))
  have hcast (r : ℕ) (hr : 0 < r) := Complex.summable_ofReal.mpr (hs r hr)
  have hc := tsum_threeAdic_parametric_multisection (p : ℂ) (fun n => (Real.log (1 - q ^ n) : ℂ))
    (by simpa only [weightedResidue, residueLog, Complex.ofReal_mul, Complex.ofReal_pow]
        using hcast 2 (by decide))
    (by simpa only [weightedResidue, residueLog, Complex.ofReal_mul, Complex.ofReal_pow]
        using hcast 1 (by decide))
    (by simpa only [weightedResidue, residueLog, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_sub, Complex.ofReal_one, mul_right_comm]
        using Complex.summable_ofReal.mpr ((hs 3 (by decide)).mul_right (p - 1)))
  have he : (∑' x, logBlock q p x) = ∑' m : ℕ, Real.log (1 - q ^ (m + 1)) := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_tsum, Complex.ofReal_tsum]
    simpa only [logBlock, weightedResidue, residueLog, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, mul_add, mul_right_comm] using hc
  have H : Summable (logBlock q p) := h
  exact (he ▸ H.hasSum).prod_fiberwise (fun j => (H.prod_factor j).hasSum)

private theorem exp_residueLog {q : ℝ} (hq : 0 < q) (hq' : q < 1) {r : ℕ} (hr : 0 < r)
    (j : ℕ) : Real.exp (∑' k, residueLog q r j k) =
      ∏' k : ℕ, (1 - q ^ (r * 3 ^ j) * (q ^ 3 ^ (j + 1)) ^ k) := by
  have hs := (summable_residueLog hq hq' 1 hr).prod_factor j
  calc
    _ = ∏' k : ℕ, (1 - q ^ ((3 * k + r) * 3 ^ j)) :=
      Real.rexp_tsum_eq_tprod (fun k => sub_pos.mpr (pow_lt_one₀ hq.le hq' (by positivity)))
        (by simpa only [one_pow, one_mul] using hs)
    _ = _ := by
      refine tprod_congr fun k => ?_
      rw [← pow_mul, ← pow_add, pow_succ (3 : ℕ)]; ring_nf

private theorem exp_logBlock {q : ℝ} (hq : 0 < q) (hq' : q < 1) (p : ℝ) (j : ℕ) :
    Real.exp (∑' k : ℕ, logBlock q p (j, k)) =
      ((∏' k : ℕ, (1 - q ^ 3 ^ j * (q ^ 3 ^ (j + 1)) ^ k))
        * (∏' k : ℕ, (1 - q ^ (2 * 3 ^ j) * (q ^ 3 ^ (j + 1)) ^ k))
        / (∏' k : ℕ, (1 - q ^ 3 ^ (j + 1) * (q ^ 3 ^ (j + 1)) ^ k)) ^ (p - 1)) ^ (p ^ j) := by
  have hs (r : ℕ) (hr : 0 < r) : Summable fun k => weightedResidue q p r (j, k) :=
    (summable_residueLog hq hq' p hr).prod_factor j
  simp only [logBlock, ((hs 2 (by decide)).add (hs 1 (by decide))).tsum_sub
    ((hs 3 (by decide)).mul_right (p - 1)), (hs 2 (by decide)).tsum_add (hs 1 (by decide)),
    tsum_mul_right, weightedResidue, tsum_mul_left]
  rw [show p ^ j * (∑' k, residueLog q 2 j k) + p ^ j * (∑' k, residueLog q 1 j k) -
      p ^ j * (∑' k, residueLog q 3 j k) * (p - 1) =
      ((∑' k, residueLog q 1 j k) + (∑' k, residueLog q 2 j k) -
        (∑' k, residueLog q 3 j k) * (p - 1)) * p ^ j by ring]
  rw [Real.exp_mul, Real.exp_sub, Real.exp_add, Real.exp_mul,
    exp_residueLog hq hq' (by decide : 0 < 1), exp_residueLog hq hq' (by decide : 0 < 2),
    exp_residueLog hq hq' (by decide : 0 < 3), one_mul, ← pow_succ' (3 : ℕ)]

/-- **Parametric $3$-adic dissection of the Euler function.** For real numbers $x$ and $y$ with
$0 < y < 1$ write $(x; y)_\infty = \prod_{k \ge 0} (1 - x y^k)$. For all real numbers $q$ and $p$
with $0 < q < 1$,
$\prod_{j \ge 0} \bigl((q^{3^j}; q^{3^{j+1}})_\infty\, (q^{2 \cdot 3^j}; q^{3^{j+1}})_\infty /
(q^{3^{j+1}}; q^{3^{j+1}})_\infty^{\,p - 1}\bigr)^{p^j} = (q; q)_\infty$.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Proposition 19, third display, real case (`jis-2024-24.5.5-prop-19`). -/
public theorem tprod_qPochhammer_threeAdic_parametric (q p : ℝ) (hq₀ : 0 < q)
    (hq₁ : q < 1) :
    ∏' j : ℕ, ((∏' k : ℕ, (1 - q ^ 3 ^ j * (q ^ 3 ^ (j + 1)) ^ k))
        * (∏' k : ℕ, (1 - q ^ (2 * 3 ^ j) * (q ^ 3 ^ (j + 1)) ^ k))
        / (∏' k : ℕ, (1 - q ^ 3 ^ (j + 1) * (q ^ 3 ^ (j + 1)) ^ k)) ^ (p - 1)) ^ (p ^ j)
      = ∏' k : ℕ, (1 - q * q ^ k) := by
  rw [tprod_congr fun j => (exp_logBlock hq₀ hq₁ p j).symm]
  refine (hasSum_logBlock hq₀ hq₁ p).rexp.tprod_eq.trans ?_
  simp only [pow_succ' q]
  apply Real.rexp_tsum_eq_tprod
  · intro k
    rw [← pow_succ']
    exact sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero k))
  · simpa only [neg_mul, sub_eq_add_neg] using Real.summable_log_one_add_of_summable
      ((summable_geometric_of_lt_one hq₀.le hq₁).mul_left (-q))

end MetaMathlibExt
