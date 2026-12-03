/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Regrouping a series along the multiples of a base

The maximal power of the base dividing a positive integer determines its exponent.
Dividing the remaining factor by the base determines the block and its nonzero residue.

For a natural base $B \ge 2$, two complex weight functions, and complex coefficients, the
weighted identity assumes summability of both weighted families: nonmultiples indexed by
exponent, block and residue, and multiples indexed by exponent and block. At an index of
exponent $v$, the nonmultiples contribute the first weight at $v$ once, and the multiples
contribute the second weight at each $0 \le j < v$.

The parametric identity takes the weights to be $q^j$ and $-q^j(q-1)$ for a complex parameter $q$,
with the same summability requirements. Finite geometric cancellation leaves a coefficient of
one at every positive index, even at $q = 1$.

## References

* Christophe Vignat and Michael Milgram, *Curious Multisection Identities by Index Factorization*,
  Journal of Integer Sequences 27 (2024), Article 24.5.5, pp. 1–37. Proposition 7, equations (44)
  and (46), gives the two parametric and multiples-regrouping identities in product form.
  Proposition 8, equation (53), gives the weighted identity in sum form and proves it by counting
  occurrences at each divisibility exponent.
* The proof of the weighted identity adapts the regrouping from the original proof of
  `tsum_baseAdic_parametric_multisection` in `MathlibExt.Analysis.Series.BaseAdicMultiples`.
* The multiple-index equivalence generalizes `evenEquiv` in
  `MathlibExt.Analysis.Series.TwoAdicDoubleMultisection`, which uses the same finite fibers in
  `tsum_twoAdic_parametric_multisection`.
-/

namespace MetaMathlibExt
namespace tsum_baseAdic_multiples_regroup

variable {B : ℕ}

/-- The factor in the block above `B * n` with residue `B - (i + 1)`. -/
private def cofactor (n : ℕ) (i : Fin (B - 1)) : ℕ := B * n + (B - (i + 1))

private theorem cofactor_pos (n : ℕ) (i : Fin (B - 1)) : 0 < cofactor n i := by
  have hi := i.isLt
  unfold cofactor
  omega

private theorem cofactor_mod (n : ℕ) (i : Fin (B - 1)) :
    cofactor n i % B = B - (i + 1) := by
  have hi := i.isLt
  simp [cofactor, Nat.mod_eq_of_lt (show B - (i + 1) < B by omega)]

private theorem cofactor_div (n : ℕ) (i : Fin (B - 1)) :
    cofactor n i / B = n := by
  have hi := i.isLt
  simp [cofactor, Nat.mul_add_div (show 0 < B by omega),
    Nat.div_eq_of_lt (show B - (i + 1) < B by omega)]

/-- Enumerate positive integers (shifted down by one) by exponent, block, and residue. -/
private def indexEquiv (hB : 2 ≤ B) : ((ℕ × ℕ) × Fin (B - 1)) ≃ ℕ where
  toFun x := B ^ x.1.1 * cofactor x.1.2 x.2 - 1
  invFun m :=
    let t := (m + 1).divMaxPow B
    have ht : t % B ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp
      (Nat.not_dvd_divMaxPow hB (Nat.succ_ne_zero m))
    ((padicValNat B (m + 1), t / B), ⟨B - 1 - t % B, by omega⟩)
  left_inv := by
    rintro ⟨⟨j, n⟩, i⟩
    have hi := i.isLt
    have hnd : ¬B ∣ cofactor n i := by
      rw [Nat.dvd_iff_mod_eq_zero, cofactor_mod]
      omega
    have hpos : 0 < B ^ j * cofactor n i :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (cofactor_pos n i)
    have hparts := Nat.maxPowDvdDiv_of_pow_mul_eq hpos.ne' rfl hnd
    dsimp only
    simp only [Nat.sub_add_cancel hpos, padicValNat, Nat.divMaxPow, hparts,
      cofactor_mod, cofactor_div, Prod.mk.injEq, true_and]
    apply Fin.ext
    dsimp
    omega
  right_inv := by
    intro m
    let t := (m + 1).divMaxPow B
    have hlt : t % B < B := Nat.mod_lt _ (by omega)
    have hne : t % B ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp
      (Nat.not_dvd_divMaxPow hB (Nat.succ_ne_zero m))
    have hr : B - (B - 1 - t % B + 1) = t % B := by omega
    change B ^ padicValNat B (m + 1) * (B * (t / B) + (B - (B - 1 - t % B + 1))) - 1 = m
    rw [hr, Nat.div_add_mod, Nat.padicValNat_def, Nat.pow_multiplicity_mul_divMaxPow,
      Nat.add_sub_cancel]

private theorem indexEquiv_index (hB : 2 ≤ B) (x : (ℕ × ℕ) × Fin (B - 1)) :
    indexEquiv hB x + 1 = (B * (x.1.2 + 1) - (x.2 + 1)) * B ^ x.1.1 := by
  obtain ⟨⟨j, n⟩, i⟩ := x
  have hi := i.isLt
  have hpos := Nat.mul_pos (Nat.pow_pos (n := j) (show 0 < B by omega)) (cofactor_pos n i)
  change B ^ j * cofactor n i - 1 + 1 = (B * (n + 1) - (i + 1)) * B ^ j
  rw [Nat.sub_add_cancel hpos, Nat.mul_succ, Nat.add_sub_assoc (by omega)]
  unfold cofactor
  ac_rfl

private theorem indexEquiv_summand (hB : 2 ≤ B) (x : (ℕ × ℕ) × Fin (B - 1)) :
    B * (indexEquiv hB x + 1) = (B * (x.1.2 + 1) - (x.2 + 1)) * B ^ (x.1.1 + 1) := by
  rw [indexEquiv_index hB, pow_succ]
  ac_rfl

/-- For `2 ≤ B`, the index `m + 1` occurs among the multiples of `B ^ (j + 1)` exactly when
`j < padicValNat B (m + 1)`. The second coordinate labels these occurrences. -/
private def multipleIndexEquiv (hB : 2 ≤ B) : ℕ × ℕ ≃ Σ m : ℕ, Fin (padicValNat B (m + 1)) where
  toFun x :=
    let s := B ^ (x.1 + 1) * (x.2 + 1)
    have hs : 0 < s := by dsimp [s]; positivity
    ⟨s - 1, ⟨x.1, by
      rw [Nat.sub_add_cancel hs, Nat.padicValNat_def, ← Nat.add_one_le_iff,
        ← Nat.pow_dvd_iff_le_multiplicity (by omega) hs.ne']
      exact dvd_mul_right _ _⟩⟩
  invFun p := (p.2, (p.1 + 1) / B ^ ((p.2 : ℕ) + 1) - 1)
  left_inv := by
    rintro ⟨j, n⟩
    dsimp only
    rw [Nat.sub_add_cancel (by positivity : 0 < B ^ (j + 1) * (n + 1)),
      Nat.mul_div_cancel_left _ (by positivity), Nat.add_sub_cancel]
  right_inv := by
    rintro ⟨m, i⟩
    have hdvd : B ^ ((i : ℕ) + 1) ∣ m + 1 := by
      rw [Nat.pow_dvd_iff_le_multiplicity (by omega) (Nat.succ_ne_zero m), ← Nat.padicValNat_def]
      exact i.isLt
    have hpos : 0 < (m + 1) / B ^ ((i : ℕ) + 1) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (by positivity)
    have hm : B ^ ((i : ℕ) + 1) * ((m + 1) / B ^ ((i : ℕ) + 1) - 1 + 1) - 1 = m := by
      rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel' hdvd, Nat.add_sub_cancel]
    exact Sigma.ext hm
      ((Fin.heq_ext_iff (congrArg (fun n => padicValNat B (n + 1)) hm)).2 rfl)

private theorem multipleIndexEquiv_index (hB : 2 ≤ B) (x : ℕ × ℕ) :
    (multipleIndexEquiv hB x).1 + 1 = B * (x.2 + 1) * B ^ x.1 := by
  change B ^ (x.1 + 1) * (x.2 + 1) - 1 + 1 = _
  rw [Nat.sub_add_cancel (show 0 < B ^ (x.1 + 1) * (x.2 + 1) by positivity), pow_succ]
  ac_rfl

end tsum_baseAdic_multiples_regroup

open tsum_baseAdic_multiples_regroup

/-- **Regrouping the multiples of B by their B-adic factorization.** Let $B \ge 2$ be a natural
number and let $(c_m)_{m \ge 1}$ be a sequence of complex numbers such that the family
$(c_{Bm})_{m \ge 1}$ is summable. Then
$$\sum_{j \ge 1,\, n \ge 1} \sum_{k=1}^{B-1} c_{(Bn-k) B^j} = \sum_{m \ge 1} c_{Bm},$$
where the outer sum on the left is an unconditional sum over the pairs $(j, n)$.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Proposition 7, deduced identity in sum form (`jis-2024-24.5.5-prop-7`). -/
public theorem tsum_baseAdic_multiples_regroup (B : ℕ) (hB : 2 ≤ B) (c : ℕ → ℂ)
    (hc : Summable fun m : ℕ => c (B * (m + 1))) :
    ∑' x : ℕ × ℕ, ∑ i : Fin (B - 1), c ((B * (x.2 + 1) - (i + 1)) * B ^ (x.1 + 1))
      = ∑' m : ℕ, c (B * (m + 1)) := by
  have h := (indexEquiv hB).hasSum_iff.mpr hc.hasSum
  simp only [Function.comp_def, indexEquiv_summand] at h
  exact (h.prod_fiberwise fun _ => hasSum_fintype _).tsum_eq

/-- **Weighted base-B multisection of a series.** Let $B \ge 2$ be a natural number, let
$\varphi, \chi : \mathbb{N} \to \mathbb{C}$ be weights and let $(c_m)_{m \ge 1}$ be a sequence
of complex numbers, and for $m \ge 1$ let $\nu_B(m)$ be the largest $k$ with $B^k \mid m$.
Suppose that the family $\varphi(j) c_{(Bn-k) B^j}$ indexed by the triples $(j, n, k)$ with
$j \ge 0$, $n \ge 1$ and $1 \le k \le B - 1$ is summable, and that the family
$\chi(j) c_{Bn \cdot B^j}$ indexed by the pairs $(j, n)$ with $j \ge 0$ and $n \ge 1$ is
summable. Then
$$\sum_{j \ge 0,\, n \ge 1} \Bigl( \sum_{k=1}^{B-1} \varphi(j) c_{(Bn-k) B^j} +
\chi(j) c_{Bn \cdot B^j} \Bigr) = \sum_{m \ge 1} \Bigl( \varphi(\nu_B(m)) +
\sum_{k < \nu_B(m)} \chi(k) \Bigr) c_m.$$

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Proposition 8, base-`b` sum form (`jis-2024-24.5.5-prop-8`). -/
public theorem tsum_baseAdic_weighted_multisection (B : ℕ) (hB : 2 ≤ B)
    (φ χ c : ℕ → ℂ)
    (hlow : Summable fun x : ℕ × ℕ × Fin (B - 1) =>
      φ x.1 * c ((B * (x.2.1 + 1) - (x.2.2 + 1)) * B ^ x.1))
    (htop : Summable fun x : ℕ × ℕ => χ x.1 * c (B * (x.2 + 1) * B ^ x.1)) :
    ∑' x : ℕ × ℕ, (∑ i : Fin (B - 1), φ x.1 * c ((B * (x.2 + 1) - (i + 1)) * B ^ x.1)
        + χ x.1 * c (B * (x.2 + 1) * B ^ x.1))
      = ∑' m : ℕ, (φ (padicValNat B (m + 1))
          + ∑ k ∈ Finset.range (padicValNat B (m + 1)), χ k) * c (m + 1) := by
  let f (x : (ℕ × ℕ) × Fin (B - 1)) :=
    φ x.1.1 * c ((B * (x.1.2 + 1) - (x.2 + 1)) * B ^ x.1.1)
  have hf : Summable f := ((Equiv.prodAssoc ℕ ℕ (Fin (B - 1))).hasSum_iff.mpr hlow.hasSum).summable
  have hrows : HasSum (fun x : ℕ × ℕ =>
      ∑ i : Fin (B - 1), φ x.1 * c ((B * (x.2 + 1) - (i + 1)) * B ^ x.1)) (∑' x, f x) :=
    hf.hasSum.prod_fiberwise fun _ => hasSum_fintype _
  -- Each positive index occurs once in the nonzero residue classes.
  have hlowGrouped : HasSum (fun m : ℕ => φ (padicValNat B (m + 1)) * c (m + 1))
      (∑' x, f x) := by
    refine ((indexEquiv hB).symm.hasSum_iff.mpr hf.hasSum).congr_fun fun m => ?_
    change _ = f ((indexEquiv hB).symm m)
    dsimp only [f]
    rw [← indexEquiv_index hB, Equiv.apply_symm_apply]
    rfl
  -- In the multiples, the fiber over each index consists of the exponents below its valuation.
  have htopGrouped : HasSum (fun m : ℕ =>
      (∑ j : Fin (padicValNat B (m + 1)), χ j) * c (m + 1))
      (∑' x : ℕ × ℕ, χ x.1 * c (B * (x.2 + 1) * B ^ x.1)) := by
    refine (((multipleIndexEquiv hB).symm.hasSum_iff.mpr htop.hasSum).sigma
      fun _ => hasSum_fintype _).congr_fun fun m => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Function.comp_apply]
    rw [← multipleIndexEquiv_index hB, Equiv.apply_symm_apply]
    rfl
  refine (hrows.add htop.hasSum).tsum_eq.trans ?_
  refine ((hlowGrouped.add htopGrouped).congr_fun fun m => ?_).tsum_eq.symm
  rw [Fin.sum_univ_eq_sum_range, add_mul]

/-- **Parametric base-B multisection of a series.** Let $B \ge 2$ be a natural number, let $q$
be a complex number and let $(c_m)_{m \ge 1}$ be a sequence of complex numbers. Suppose that the
family $q^j c_{(Bn-k) B^j}$ indexed by the triples $(j, n, k)$ with $j \ge 0$, $n \ge 1$ and
$1 \le k \le B - 1$ is summable, and that the family $q^j (q - 1) c_{Bn \cdot B^j}$ indexed by
the pairs $(j, n)$ with $j \ge 0$ and $n \ge 1$ is summable. Then
$$\sum_{j \ge 0,\, n \ge 1} \Bigl( q^j \sum_{k=1}^{B-1} c_{(Bn-k) B^j} -
q^j (q - 1) c_{Bn \cdot B^j} \Bigr) = \sum_{m \ge 1} c_m.$$

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Proposition 7, first display in sum form (`jis-2024-24.5.5-prop-7`). -/
public theorem tsum_baseAdic_parametric_multisection (B : ℕ) (hB : 2 ≤ B) (q : ℂ)
    (c : ℕ → ℂ)
    (hlow : Summable fun x : ℕ × ℕ × Fin (B - 1) =>
      q ^ x.1 * c ((B * (x.2.1 + 1) - (x.2.2 + 1)) * B ^ x.1))
    (htop : Summable fun x : ℕ × ℕ => q ^ x.1 * (q - 1) * c (B * (x.2 + 1) * B ^ x.1)) :
    ∑' x : ℕ × ℕ, (q ^ x.1 * ∑ i : Fin (B - 1), c ((B * (x.2 + 1) - (i + 1)) * B ^ x.1)
        - q ^ x.1 * (q - 1) * c (B * (x.2 + 1) * B ^ x.1))
      = ∑' m : ℕ, c (m + 1) := by
  calc
    _ = ∑' m : ℕ, (q ^ padicValNat B (m + 1) -
        ∑ k ∈ Finset.range (padicValNat B (m + 1)), q ^ k * (q - 1)) * c (m + 1) := by
      simpa only [Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg] using
        tsum_baseAdic_weighted_multisection B hB (fun j => q ^ j) (fun j => -(q ^ j * (q - 1)))
          c hlow (by simpa only [neg_mul] using htop.neg)
    _ = _ := by
      congr 1
      funext m
      rw [← Finset.sum_mul, geom_sum_mul, sub_sub_cancel, one_mul]

end MetaMathlibExt
