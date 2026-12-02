/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import MathlibExt.NumberTheory.GeneralizedTau
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Partition formulas for the generalized tau function

For a positive natural number $k$ and a natural number $n$, both $\tau_k(n+1)$ and
$\tau_{-k}(n+1)$ are sums over partitions of $n$, with one binomial weight per distinct part.
For the positive exponent, any part with multiplicity greater than $k$ makes the weight vanish.
For the negative exponent, the reciprocal Euler factors give the unrestricted weights.
The empty partition contributes $1$ to both sums when $n=0$. Modulo $2$, for $k\ge 1$,
only the partitions in which every occupied part has an odd binomial weight contribute to
$\tau_k(n+1)$, and each contributes $1$.

## References

* S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
  Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
  Article A39, pp. 1–30, Theorem 1(a,b) (pp. 6–7, equations (5)–(6)) and
  Theorem 2 (p. 7, equation (7)).
  https://math.colgate.edu/~integers/y39/y39.pdf
* Leonhard Euler, *Evolutio producti infiniti $(1-x)(1-x^2)(1-x^3)$ etc. in seriem simplicem*,
  Acta Academiae Scientiarum Imperialis Petropolitanae, vol. 1780, part I (1783), pp. 47–55;
  the pentagonal number theorem used in equation (1) of A39.
-/

namespace MetaMathlibExt

open PowerSeries
open scoped PowerSeries.WithPiTopology

private theorem eulerFactor_pos (k i : ℕ) :
    (1 - X ^ (i + 1) : ℤ⟦X⟧) ^ k =
      1 + ∑' j : ℕ, ((-1 : ℤ) ^ (j + 1) * (k.choose (j + 1) : ℤ)) • X ^ ((i + 1) * (j + 1)) := by
  rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_range_succ',
    tsum_eq_sum (s := Finset.range k)]
  · simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← neg_one_mul, mul_pow, ← pow_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, mul_right_comm]
  · intro j hj
    have hkj : k < j + 1 := by simpa [Finset.mem_range, Nat.lt_succ_iff, not_lt] using hj
    simp [Nat.choose_eq_zero_of_lt hkj]

private theorem eulerFactor_neg (k i : ℕ) (hk : 0 < k) :
    (1 + ∑' j : ℕ, (((j + 1 + k - 1).choose (k - 1) : ℕ) : ℤ) • X ^ ((i + 1) * (j + 1))) *
      (1 - X ^ (i + 1) : ℤ⟦X⟧) ^ k = 1 := by
  let w (j : ℕ) : ℤ := ((j + k - 1).choose (k - 1) : ℤ)
  have hw : w 0 = 1 := by simp [w]
  have hsub : HasSubst ((X : ℤ⟦X⟧) ^ (i + 1)) := HasSubst.X_pow (Nat.succ_ne_zero i)
  have hs := hasSum_of_monomials_self (mk w)
  have hsplit := (summable_subst hs.summable hsub).sum_add_tsum_nat_add 1
  have he : expand (i + 1) (Nat.succ_ne_zero i) (mk w) =
      1 + ∑' j : ℕ, w (j + 1) • X ^ ((i + 1) * (j + 1)) := by
    rw [expand_apply, ← hs.tsum_eq, subst_tsum hs.summable hsub, ← hsplit, Finset.sum_range_one]
    have hC (a : ℤ) : (C a : ℤ⟦X⟧) = (a : ℤ⟦X⟧) := map_intCast C a
    simp only [← expand_apply (i + 1) (Nat.succ_ne_zero i), coeff_mk, expand_monomial]
    simp only [monomial_eq_C_mul_X_pow, mul_zero, hw, pow_zero, hC, Int.cast_one, mul_one,
      zsmul_eq_mul]
  have hinv : (mk w) * (1 - X : ℤ⟦X⟧) ^ k = 1 := by
    have h := (invOneSubPow ℤ k).val_inv
    rw [invOneSubPow_inv_eq_one_sub_pow,
      invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hk] at h
    simpa only [w, Nat.add_sub_assoc (Nat.one_le_iff_ne_zero.mpr hk.ne'), add_comm (k - 1)] using h
  have h := congrArg (expand (i + 1) (Nat.succ_ne_zero i)) hinv
  simpa only [map_mul, map_pow, map_sub, map_one, expand_X, he, w] using h

/-- **Partition formulas for the generalized tau function.** Let $k \ge 1$ and $n \ge 0$ be natural
numbers. For a partition $\lambda$ of $n$ and a part $a$ of $\lambda$, write $f_a$ for the number
of times $a$ occurs in $\lambda$. Then
$$\tau_k(n + 1) = \sum_{\lambda} \prod_{a} (-1)^{f_a} \binom{k}{f_a},$$
where $\lambda$ runs over the partitions of $n$ with $f_a \le k$ for every part $a$ and the
product runs over the distinct parts $a$ of $\lambda$, and
$$\tau_{-k}(n + 1) = \sum_{\lambda} \prod_{a} \binom{f_a + k - 1}{k - 1},$$
where $\lambda$ runs over all partitions of $n$ and the product again runs over the distinct parts
$a$ of $\lambda$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Theorem 1 (`integers-2024-A39-thm-1`). -/
public theorem generalizedTau_succ_eq_partition_sum (k : ℕ) (hk : 0 < k) (n : ℕ) :
    (generalizedTau k (n + 1) =
        ∑ p ∈ Finset.univ.filter
            (fun p : Nat.Partition n => ∀ a ∈ p.parts, p.parts.count a ≤ k),
          ∏ a ∈ p.parts.toFinset,
            (-1 : ℤ) ^ p.parts.count a * (k.choose (p.parts.count a) : ℤ)) ∧
      (generalizedTau (-(k : ℤ)) (n + 1) =
        ∑ p : Nat.Partition n,
          ∏ a ∈ p.parts.toFinset, ((p.parts.count a + k - 1).choose (k - 1) : ℤ)) := by
  let posWeight (_ c : ℕ) : ℤ := (-1 : ℤ) ^ c * (k.choose c : ℤ)
  let negWeight (_ c : ℕ) : ℤ := ((c + k - 1).choose (k - 1) : ℤ)
  have hprod := (WithPiTopology.hasProd_one_sub_X_pow ℤ).pow k
  constructor
  · have hgen := (Nat.Partition.hasProd_genFun posWeight).congr_fun (fun i ↦ eulerFactor_pos k i)
    rw [generalizedTau_natCast, coeff_succ_X_mul, hprod.unique hgen, Nat.Partition.coeff_genFun]
    simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, posWeight]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p _ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hp
    obtain ⟨a, ha, hka⟩ := hp
    exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr ha)
      (by simp [Nat.choose_eq_zero_of_lt hka])
  · have hgen := (Nat.Partition.hasProd_genFun negWeight).mul hprod
    have hinv : Nat.Partition.genFun negWeight * pentagonalSeries ℤ ^ k = 1 :=
      (hgen.congr_fun (fun i ↦ (eulerFactor_neg k i hk).symm)).unique hasProd_one
    have hu := (isUnit_pentagonalSeries_int.pow k).mul_left_inj.mp
      (hinv.trans (generalizedTau_neg_natCast_mul_pentagonalSeries_pow k).symm)
    have hcoeff := congrArg (coeff n) hu.symm
    simpa only [coeff_mk, Nat.Partition.coeff_genFun, Finsupp.prod, Multiset.toFinsupp_support,
      Multiset.toFinsupp_apply, negWeight] using hcoeff

/-- **Parity of the generalized tau function via part frequencies.** Let $k \ge 1$ and $n \ge 0$ be
natural numbers, and let $A$ be the set of integers $a$ with $1 \le a \le k$ and $\binom{k}{a}$
odd. Then $\tau_k(n + 1)$ is congruent modulo $2$ to the number of partitions of $n$ in which the
number of times each part occurs lies in $A$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Theorem 2 (`integers-2024-A39-thm-2`). -/
public theorem generalizedTau_succ_modEq_card_frequency_two (k : ℕ) (hk : 0 < k) (n : ℕ) :
    generalizedTau k (n + 1) ≡
      ((Finset.univ.filter fun p : Nat.Partition n =>
        ∀ i ∈ p.parts,
          p.parts.count i ∈ (Finset.Icc 1 k).filter (fun a => Odd (k.choose a))).card : ℤ)
      [ZMOD 2] := by
  classical
  let allowed := (Finset.Icc 1 k).filter fun a => Odd (k.choose a)
  let good (p : Nat.Partition n) := ∀ a ∈ p.parts, p.parts.count a ∈ allowed
  let bounded (p : Nat.Partition n) := ∀ a ∈ p.parts, p.parts.count a ≤ k
  have hallowed (p : Nat.Partition n) {a : ℕ} (ha : a ∈ p.parts) :
      p.parts.count a ∈ allowed ↔ Odd (k.choose (p.parts.count a)) := by
    simp only [allowed, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨And.right, fun h => ⟨⟨Multiset.count_pos.mpr ha, ?_⟩, h⟩⟩
    by_contra! hlt
    simp only [Nat.choose_eq_zero_of_lt hlt, Nat.not_odd_zero] at h
  -- In characteristic two each partition weight is the indicator of admissibility.
  have hweight (p : Nat.Partition n) :
      (∏ a ∈ p.parts.toFinset, (k.choose (p.parts.count a) : ZMod 2)) =
        if good p then 1 else 0 := by
    by_cases hp : good p
    · rw [ite_eq_left hp]
      refine Finset.prod_eq_one fun a ha => ZMod.natCast_eq_one_iff_odd.mpr ?_
      have hamem := Multiset.mem_toFinset.mp ha
      exact (hallowed p hamem).mp (hp a hamem)
    · rw [ite_eq_right hp]
      obtain ⟨a, ha⟩ := not_forall.mp hp
      obtain ⟨hamem, hbad⟩ := not_forall.mp ha
      refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hamem) ?_
      have hnot := mt (hallowed p hamem).mpr hbad
      simpa only [← ZMod.natCast_ne_zero_iff_odd, not_not] using hnot
  have hf : (Finset.univ.filter bounded).filter good = Finset.univ.filter good := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun hp => ⟨fun a ha =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (hp a ha)).1).2, hp⟩⟩
  have hneg : (-1 : ZMod 2) = 1 := by decide
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  rw [(generalizedTau_succ_eq_partition_sum k hk n).1]
  simp only [Int.cast_sum, Int.cast_prod, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, hneg, one_pow, one_mul, hweight]
  rw [← Finset.sum_filter]
  change (∑ _ ∈ (Finset.univ.filter bounded).filter good, (1 : ZMod 2)) =
    ((Finset.univ.filter good).card : ZMod 2)
  rw [hf]
  simp

end MetaMathlibExt
