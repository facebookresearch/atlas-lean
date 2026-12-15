/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMexSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import Mathlib.Data.ZMod.Basic
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import all MathlibExt.Combinatorics.Enumerative.ColoredPartitionsJensen.Count

/-!
# Minimal excludants of overpartitions

The sum of the least missing non-overlined parts of the overpartitions of a positive integer
equals the number of its partitions into distinct parts in three colors, and it is odd exactly at
triangular numbers.

For the first statement, the sum is the coefficient of the overpartition series times Gauss's
triangular series `ψ(q) = ∑ q^{k(k+1)/2}`. Gauss's identity `ψ(q) f(q) = f(q²)²`, with
`f(q) = ∏ (1 - q^m)`, is transferred to integer power series from its form on the unit disk, and
the product is the cube of the distinct-part series `∏ (1 + q^m)`.

For positive `r`, the generating function of the sums of least `r`-gaps is the overpartition series
times `ψ(q^r)`. The overpartition series converges on the unit disk, since each count is at most
the corresponding coefficient of the square of the partition series. Evaluating the identity
`p̄(q) f(q)² = f(q²)` of integer power series there, together with Gauss's identity at `q^r`, gives
the product form.

The eta-quotient congruence uses the shifted series at `q^24`. A factor congruent to `1`
modulo `2^k` changes this series into the quotient, with the same integer coefficient residues.

## References

* [V. M. R. Aricheta and J. A. L. Donato, *A Minimal Excludant over Overpartitions*
  (§4.2, Proposition 16, pp. 13–14)][aricheta2024overpartitions].
-/

namespace MetaMathlibExt

@[expose] public section

/--
**Three-colored distinct-part partitions.** For a natural number $n$, $D_3(n)$ is the number of
triples $(A, B, C)$ of subsets of $\{1, \dots, n\}$ such that the sum of the elements of $A$, the
sum of the elements of $B$ and the sum of the elements of $C$ add up to $n$. Here $A$, $B$, $C$
are the parts of the three colors of a partition of $n$ whose parts of each color are distinct.

A size may occur in several colors but at most once in each, as in the product
$\prod_{m \ge 1} (1 + q^m)^3$.

Source: Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over Overpartitions*,
Journal of Integer Sequences 27 (2024), Article 24.7.1, Definition of `D_3(n)`.
-/
public def D3 (n : ℕ) : ℕ :=
  ((((Finset.Icc 1 n).powerset.product (Finset.Icc 1 n).powerset).product
    (Finset.Icc 1 n).powerset).filter fun p =>
      p.1.1.sum id + p.1.2.sum id + p.2.sum id = n).card

/--
**Three-colored distinct-part partitions of $0$.** The number $D_3(0)$ of partitions of $0$ into
parts of three colors, with the parts of each color distinct, equals $1$: the empty partition is
the only one.

Source: Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over Overpartitions*,
Journal of Integer Sequences 27 (2024), Article 24.7.1, Definition of `D_3(n)`.
-/
public theorem D3_zero : D3 0 = 1 := by
  decide

/--
**Three-colored distinct-part partitions of $1$.** The number $D_3(1)$ of partitions of $1$ into
parts of three colors, with the parts of each color distinct, equals $3$: the single part $1$
takes one of the three colors.

Source: Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over Overpartitions*,
Journal of Integer Sequences 27 (2024), Article 24.7.1, Definition of `D_3(n)`.
-/
public theorem D3_one : D3 1 = 3 := by
  decide

/--
**Three-colored distinct-part partitions of $2$.** The number $D_3(2)$ of partitions of $2$ into
parts of three colors, with the parts of each color distinct, equals $6$: the single part $2$ in
one of three colors, or two parts $1$ in two different colors.

Source: Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over Overpartitions*,
Journal of Integer Sequences 27 (2024), Article 24.7.1, Definition of `D_3(n)`.
-/
public theorem D3_two : D3 2 = 6 := by
  decide

/-- The number of overpartitions of `n` is the sum, over the partitions `p` of `n`, of
`2 ^ k`, where `k` is the number of distinct part sizes of `p`. -/
private theorem overpartitionCount_eq_sum (n : ℕ) :
    overpartitionCount n = ∑ p : Nat.Partition n, 2 ^ p.parts.toFinset.card := by
  unfold overpartitionCount Nat.Overpartition.instFintype
  rw [Fintype.ofEquiv_card, Fintype.card_sigma]
  simp

namespace sigmaMexOverpartition_parity

open Finset

private theorem count_even {n : ℕ} (hn : 0 < n) : overpartitionCount n ≡ 0 [MOD 2] := by
  rw [overpartitionCount_eq_sum]
  apply Nat.ModEq.sum_zero
  intro p _
  apply Nat.modEq_zero_iff_dvd.mpr
  apply dvd_pow_self
  intro h
  have hempty : p.parts = 0 := by simpa using card_eq_zero.mp h
  have := p.parts_sum
  simp [hempty] at this
  omega

end sigmaMexOverpartition_parity

namespace sigmaMexOverpartition_eq_D3

private def tri (k : ℕ) : ℕ := k * (k + 1) / 2

private theorem tri_strictMono : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h : tri (k + 1) = tri k + (k + 1) := by
    simpa [tri, Nat.mul_comm] using Nat.triangle_succ (k + 1)
  omega

end sigmaMexOverpartition_eq_D3

open sigmaMexOverpartition_parity sigmaMexOverpartition_eq_D3 Finset in
/--
**Parity of the overpartition mex sum.** For an overpartition $\pi$, let
$\overline{\mathrm{mex}}(\pi)$ be the least positive integer that does not occur among the
non-overlined parts of $\pi$, and let $\sigma\overline{\mathrm{mex}}(n)$ be the sum of
$\overline{\mathrm{mex}}(\pi)$ over all overpartitions $\pi$ of $n$. For every positive integer
$n$, $\sigma\overline{\mathrm{mex}}(n)$ is odd if $n = j(j+1)/2$ is a triangular number for some
natural number $j$, and even otherwise.

Source: Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over Overpartitions*,
Journal of Integer Sequences 27 (2024), Article 24.7.1, Theorem 4.
-/
public theorem sigmaMexOverpartition_parity (n : ℕ) (hn : 0 < n) :
    ((∃ j : ℕ, n = (j * (j + 1) / 2)) →
      Nat.ModEq 2 (sigmaMexOverpartition 1 n) 1) ∧
    ((¬∃ j : ℕ, n = (j * (j + 1) / 2)) →
      Nat.ModEq 2 (sigmaMexOverpartition 1 n) 0) := by
  have shifted_count_parity (m : ℕ) :
      (if m ≤ n then overpartitionCount (n - m) else 0) ≡ (if n = m then 1 else 0) [MOD 2] := by
    split_ifs with h heq heq
    · rw [heq, Nat.sub_self, overpartitionCount_zero]
    · exact count_even (by omega)
    · omega
    · rfl
  have hsum : sigmaMexOverpartition 1 n ≡
      ∑ k ∈ range (n + 1), (if n = tri k then 1 else 0) [MOD 2] := by
    rw [← sigmaMexOverpartition_eq_sum_shifted_count n 1 le_rfl, sum_filter]
    simp only [one_mul]
    exact Nat.ModEq.sum fun k _ => shifted_count_parity (tri k)
  constructor
  · rintro ⟨j | j, hj⟩
    · have : n = 0 := hj.trans (by decide)
      omega
    · have hmem : j + 1 ∈ range (n + 1) := mem_range.mpr
        (Nat.lt_succ_of_le (hj ▸ tri_strictMono.id_le (j + 1)))
      have heq (k : ℕ) : n = tri k ↔ j + 1 = k := by
        rw [hj, ← tri, tri_strictMono.injective.eq_iff]
      simpa only [heq, sum_ite_eq, hmem, ite_true] using hsum
  · intro h
    have hne (k : ℕ) : n ≠ tri k := fun hk => h ⟨k, hk⟩
    simpa only [ite_eq_right (hne _), sum_const_zero] using hsum

namespace sigmaMexOverpartition_eq_D3

open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

/-! ### Gauss's triangular series -/

private theorem le_tri (k : ℕ) : k ≤ tri k := tri_strictMono.id_le k

/-- The series `ψ = ∑_{k ≥ 0} X^{k(k+1)/2}` of the triangular numbers. -/
private noncomputable def triSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => Set.indicator (Set.range tri) 1 n

private theorem coeff_triSeries_tri (k : ℕ) : coeff (tri k) triSeries = 1 := by
  simp [triSeries]

private theorem coeff_triSeries_of_notMem {n : ℕ} (h : n ∉ Set.range tri) :
    coeff n triSeries = 0 := by
  simp [triSeries, Set.indicator_of_notMem h]

private theorem summable_pow_of_le {q : ℂ} (hq : ‖q‖ < 1) (g : ℕ → ℕ) (hg : ∀ j, j ≤ g j) :
    Summable fun j => q ^ g j := by
  refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded fun j => ?_
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (hg j)

-- The summand of `f(q³, q)` at `n` is `q^(2n² + n)`, a triangular power of `q`.
private theorem tri_exponent (n : ℤ) (m : ℕ) (h : 4 * n * n + 2 * n = (m : ℤ) * (m + 1)) :
    3 * (n * (n + 1) / 2).toNat + (n * (n - 1) / 2).toNat = tri m := by
  have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self n)
  have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self n)
  have h3 : 2 * tri m = m * (m + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
  have hn1 : 0 ≤ n * (n + 1) := by
    rcases le_or_gt 0 n with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  have hn2 : 0 ≤ n * (n - 1) := by
    rcases le_or_gt n 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  apply Nat.eq_of_mul_eq_mul_left two_pos
  have h3' : ((2 * tri m : ℕ) : ℤ) = (m : ℤ) * (m + 1) := by exact_mod_cast h3
  zify
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hn1 (by norm_num)),
    Int.toNat_of_nonneg (Int.ediv_nonneg hn2 (by norm_num))]
  push_cast at h3'
  linear_combination 3 * h1 + h2 + h - h3'

private theorem term_nat (q : ℂ) (j : ℕ) :
    ramanujanThetaTerm (q ^ 3) q j = q ^ tri (2 * j) := by
  rw [ramanujanThetaTerm, ← pow_mul, ← pow_add]
  congr 1
  apply tri_exponent
  push_cast
  ring

private theorem term_neg (q : ℂ) (j : ℕ) :
    ramanujanThetaTerm (q ^ 3) q (-((j : ℤ) + 1)) = q ^ tri (2 * j + 1) := by
  rw [ramanujanThetaTerm, ← pow_mul, ← pow_add]
  congr 1
  apply tri_exponent
  push_cast
  ring

-- Even triangular indices come from `n ≥ 0`, odd ones from `n < 0`.
private theorem hasSum_tri {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k => q ^ tri k) (ramanujanThetaRaw (q ^ 3) q) := by
  have he := (summable_pow_of_le hq (fun j => tri (2 * j))
    fun j => (Nat.le_mul_of_pos_left j two_pos).trans (le_tri _)).hasSum
  have ho := (summable_pow_of_le hq (fun j => tri (2 * j + 1))
    fun j => (by omega : j ≤ 2 * j + 1).trans (le_tri _)).hasSum
  have hz := HasSum.of_nat_of_neg_add_one (f := ramanujanThetaTerm (q ^ 3) q)
    (he.congr_fun fun j => term_nat q j) (ho.congr_fun fun j => term_neg q j)
  rw [ramanujanThetaRaw, hz.tsum_eq]
  exact he.even_add_odd ho

private theorem eulerFunction_ne_zero {q : ℂ} (h : ‖q‖ < 1) : eulerFunction q ≠ 0 := by
  rw [eulerFunction_eq_tprod h]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have he' : q ^ (n + 1) = 1 := by linear_combination -he
    have := pow_lt_one₀ (norm_nonneg q) h (Nat.succ_ne_zero n)
    rwa [← norm_pow, he', norm_one, lt_self_iff_false] at this
  · simpa [pow_succ, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) h).mul_right ‖q‖

/-- Gauss's identity `ψ(q) f(q) = f(q²)²` on the unit disk, from `ψ(q) = f(q, q³) = f₂² / f₁`. -/
private theorem gauss_analytic {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanThetaRaw (q ^ 3) q * eulerFunction q =
      eulerFunction (q ^ 2) * eulerFunction (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by simpa using hq
  have h := (ramanujan_psi_f_chi_eq_qPochhammer q hq).1
  rw [QPochhammer.qPochhammerInfRaw_eq_eulerFunction hq,
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction hq2] at h
  rw [ramanujanThetaRaw_symm, h, div_mul_cancel₀ _ (eulerFunction_ne_zero hq), sq]

/-! ### From functions on the disk to integer power series -/

section Transfer

open UpperHalfPlane Function

local notation "𝕢" => Periodic.qParam 1

/-- A complex function represented by an integer power series on the punctured unit disk. -/
private def Represents (F : ℤ⟦X⟧) (f : ℂ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * 𝕢 τ ^ n) (f (𝕢 τ))

private theorem Represents.mul {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g) :
    Represents (F * G) (fun q ↦ f q * g q) := by
  intro τ
  let ι := Int.castRingHom ℂ
  simpa [← map_mul, coeff_map, ι] using
    ModularCurve.hasSum_qParam_mul 1 one_pos (map ι F) (map ι G)
      (fun z ↦ f (𝕢 z)) (fun z ↦ g (𝕢 z))
      (by simpa [coeff_map, ι, Represents] using hf)
      (by simpa [coeff_map, ι, Represents] using hg) τ

private theorem Represents.eq_of_eval {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g)
    (heq : ∀ q : ℂ, ‖q‖ < 1 → f q = g q) : F = G := by
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
  let c (m : ℕ) : ℂ := (F.coeff m : ℂ) - G.coeff m
  have hh := hasFPowerSeriesOnBall_cuspFunction (c := c) one_pos han (fun τ ↦ by
    have he := heq _ (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    simpa [c, smul_eq_mul, sub_mul, he] using (hf τ).sub (hg τ))
  rw [hzero] at hh
  have hz := hh.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
  apply PowerSeries.ext
  intro n
  have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c) n).mp
    (congrFun hz n)
  simpa [c, sub_eq_zero] using hc

/-- For `‖q‖ < 1`, the coefficients of `pentagonalSeries ℤ`, cast to `ℂ`, sum against the
powers of `q` to `eulerFunction q`. -/
private theorem hasSum_eulerFunction_pentagonalSeries_int {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((coeff n (pentagonalSeries ℤ) : ℤ) : ℂ) * q ^ n) (eulerFunction q) := by
  refine (hasSum_eulerFunction_pentagonalSeries hq).congr_fun fun n ↦ ?_
  congr 1
  have hℤ := coeff_pentagonalSeries_mul_eq_extend ℤ n fun _ ↦ 1
  have hℂ := coeff_pentagonalSeries_mul_eq_extend ℂ n fun _ ↦ 1
  simp only [mul_one] at hℤ hℂ
  rw [hℤ, hℂ, Function.apply_extend (Int.cast : ℤ → ℂ)]
  simp [Function.comp_def, Int.coe_negOnePow, Pi.zero_def]

private theorem represents_pentagonal : Represents (pentagonalSeries ℤ) eulerFunction :=
  fun τ ↦ hasSum_eulerFunction_pentagonalSeries_int (Periodic.norm_qParam_lt_one one_pos τ.im_pos)

private theorem represents_expand_two :
    Represents (expand 2 two_ne_zero (pentagonalSeries ℤ)) (fun q ↦ eulerFunction (q ^ 2)) := by
  intro τ
  have lt1 : ‖𝕢 τ‖ < 1 := Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hk1 : ‖𝕢 τ ^ 2‖ < 1 := by simpa using lt1
  have inj : Function.Injective (2 * ·) := mul_right_injective₀ two_ne_zero
  apply (inj.hasSum_iff ?_).mp
  · refine (hasSum_eulerFunction_pentagonalSeries_int hk1).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
  · intro n hn
    have hd : ¬ 2 ∣ n := fun ⟨c, hc⟩ => hn ⟨c, hc.symm⟩
    simp [coeff_expand_of_not_dvd _ _ _ hd]

private theorem represents_triSeries :
    Represents triSeries (fun q ↦ ramanujanThetaRaw (q ^ 3) q) := by
  intro τ
  have lt1 : ‖𝕢 τ‖ < 1 := Periodic.norm_qParam_lt_one one_pos τ.im_pos
  apply (tri_strictMono.injective.hasSum_iff ?_).mp
  · refine (hasSum_tri lt1).congr_fun fun k ↦ ?_
    simp [coeff_triSeries_tri]
  · intro n hn
    simp [coeff_triSeries_of_notMem hn]

/-- Gauss's identity `ψ(q) f(q) = f(q²)²` in `ℤ⟦X⟧`. -/
private theorem triSeries_mul_pentagonal :
    triSeries * pentagonalSeries ℤ =
      expand 2 two_ne_zero (pentagonalSeries ℤ) * expand 2 two_ne_zero (pentagonalSeries ℤ) :=
  (represents_triSeries.mul represents_pentagonal).eq_of_eval
    (represents_expand_two.mul represents_expand_two) fun _ hq => gauss_analytic hq

end Transfer

/-! ### Overpartitions and distinct parts -/

/-- The generating function `∑ p̄(n) X^n = ∏_{m ≥ 1} (1 + X^m) / (1 - X^m)` of overpartitions. -/
private noncomputable abbrev opSeries : ℤ⟦X⟧ := Nat.Partition.genFun fun _ _ => (2 : ℤ)

private theorem coeff_opSeries (n : ℕ) : coeff n opSeries = overpartitionCount n := by
  rw [Nat.Partition.coeff_genFun, overpartitionCount_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Finsupp.prod, Multiset.toFinsupp_support]

-- Each factor `1 + 2 ∑_{j ≥ 1} X^{mj}` of `opSeries` times `1 - X^m` is `1 + X^m`.
private theorem hasProd_distinct :
    HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (i + 1)) (opSeries * pentagonalSeries ℤ) := by
  refine ((Nat.Partition.hasProd_genFun fun _ _ => (2 : ℤ)).mul
    (WithPiTopology.hasProd_one_sub_X_pow ℤ)).congr_fun fun i => ?_
  have hc : constantCoeff (X ^ (i + 1) : ℤ⟦X⟧) = 0 := by simp
  have hS := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hc
  have hA : ∑' j : ℕ, (2 * X ^ ((i + 1) * (j + 1)) : ℤ⟦X⟧) =
      2 * X ^ (i + 1) * ∑' j : ℕ, (X ^ (i + 1) : ℤ⟦X⟧) ^ j := by
    rw [← (WithPiTopology.summable_pow_of_constantCoeff_eq_zero hc).tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [pow_mul, pow_succ]
    ring
  simp only [smul_eq_C_mul, map_ofNat, hA]
  linear_combination (-2 * X ^ (i + 1) : ℤ⟦X⟧) * hS

private theorem continuous_expand (k : ℕ) (hk : k ≠ 0) :
    Continuous (expand k hk : ℤ⟦X⟧ → ℤ⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  by_cases hd : k ∣ n
  · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / k)).tendsto F
  · simp [coeff_expand, hd]

private theorem hasProd_expand_two :
    HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * (i + 1)))
      (expand 2 two_ne_zero (pentagonalSeries ℤ)) := by
  have h := (WithPiTopology.hasProd_one_sub_X_pow ℤ).map (expand 2 two_ne_zero)
    (continuous_expand 2 two_ne_zero)
  simpa [Function.comp_def, pow_mul] using h

/-- The distinct-part series `opSeries * f(q)` satisfies `D(q) f(q) = f(q²)`. -/
private theorem distinct_mul_pentagonal :
    opSeries * pentagonalSeries ℤ * pentagonalSeries ℤ =
      expand 2 two_ne_zero (pentagonalSeries ℤ) :=
  (hasProd_distinct.mul (WithPiTopology.hasProd_one_sub_X_pow ℤ)).unique
    (hasProd_expand_two.congr_fun fun i => by ring)

-- Factors that are `1` modulo `X^(n+1)` do not change a product below degree `n + 1`.
private theorem X_pow_dvd_sub_prod {u : ℕ → ℤ⟦X⟧} {P : ℤ⟦X⟧} (hP : HasProd u P) (n : ℕ)
    (hu : ∀ i, n ≤ i → X ^ (n + 1) ∣ u i - 1) :
    X ^ (n + 1) ∣ P - ∏ i ∈ range n, u i := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto] at hP
  have hev : ∀ᶠ s in Filter.atTop, ∀ d ∈ range (n + 1),
      coeff d (∏ i ∈ s, u i) = coeff d P := by
    refine (Filter.eventually_all_finset _).2 fun d _ => ?_
    have h := hP d
    rw [nhds_discrete, Filter.tendsto_pure] at h
    exact h
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 hev
  have h1 : X ^ (n + 1) ∣ P - ∏ i ∈ s₀ ∪ range n, u i := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [map_sub, hs₀ _ subset_union_left d (mem_range.2 hd), sub_self]
  have h2 : X ^ (n + 1) ∣ ∏ i ∈ s₀ ∪ range n, u i - ∏ i ∈ range n, u i := by
    rw [← prod_sdiff (subset_union_right : range n ⊆ s₀ ∪ range n)]
    have h3 : X ^ (n + 1) ∣ ∏ i ∈ (s₀ ∪ range n) \ range n, u i - 1 := by
      refine Finset.prod_induction _ (fun x => X ^ (n + 1) ∣ x - 1) (fun a b ha hb => ?_)
        (by simp) fun i hi => hu i ?_
      · have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
        rw [e]
        exact dvd_add (dvd_mul_of_dvd_left ha _) hb
      · simpa using (mem_sdiff.1 hi).2
    have e : (∏ i ∈ (s₀ ∪ range n) \ range n, u i) * ∏ i ∈ range n, u i -
        ∏ i ∈ range n, u i = (∏ i ∈ (s₀ ∪ range n) \ range n, u i - 1) * ∏ i ∈ range n, u i := by
      ring
    rw [e]
    exact dvd_mul_of_dvd_left h3 _
  have := dvd_add h1 h2
  rwa [sub_add_sub_cancel] at this

private theorem X_pow_dvd_distinct_sub (n : ℕ) :
    X ^ (n + 1) ∣ opSeries * pentagonalSeries ℤ - ∏ m ∈ Icc 1 n, ((1 : ℤ⟦X⟧) + X ^ m) := by
  have h := X_pow_dvd_sub_prod hasProd_distinct n fun i hi => by
    rw [add_sub_cancel_left]
    exact pow_dvd_pow X (by omega)
  have e : ∏ i ∈ range n, ((1 : ℤ⟦X⟧) + X ^ (i + 1)) =
      ∏ m ∈ Icc 1 n, ((1 : ℤ⟦X⟧) + X ^ m) := by
    rw [range_eq_Ico, prod_Ico_add' (fun m => (1 : ℤ⟦X⟧) + X ^ m), zero_add,
      Ico_add_one_right_eq_Icc]
  rwa [e] at h

-- Expanding `∏_{m ≤ n} (1 + X^m)` over subsets reads off the triples counted by `D3`.
private theorem coeff_prod_cube (n : ℕ) :
    coeff n ((∏ m ∈ Icc 1 n, ((1 : ℤ⟦X⟧) + X ^ m)) ^ 3) = (D3 n : ℤ) := by
  have hF : ∏ m ∈ Icc 1 n, ((1 : ℤ⟦X⟧) + X ^ m) =
      ∑ t ∈ (Icc 1 n).powerset, X ^ (t.sum id) := by
    rw [prod_one_add]
    exact sum_congr rfl fun t _ => prod_pow_eq_pow_sum t id (X : ℤ⟦X⟧)
  rw [hF, pow_three, sum_mul_sum, sum_mul, D3, card_filter]
  simp only [Finset.product_eq_sprod, sum_product, mul_sum, ← pow_add, map_sum, coeff_X_pow,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
  simp only [eq_comm, add_assoc]

-- The coefficients of `opSeries * triSeries` are the shifted overpartition sums.
private theorem coeff_opSeries_mul_triSeries (n : ℕ) :
    coeff n (opSeries * triSeries) = sigmaMexOverpartition 1 n := by
  classical
  rw [← sigmaMexOverpartition_eq_sum_shifted_count n 1 le_rfl, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i triSeries * coeff j opSeries)]
  simp only [one_mul, coeff_opSeries, triSeries, coeff_mk, Set.indicator_apply, Pi.one_apply,
    ite_mul, zero_mul, Nat.cast_sum]
  rw [← sum_filter]
  have himage : ((range (n + 1)).filter fun k => k * (k + 1) / 2 ≤ n).image tri =
      (range (n + 1)).filter fun j => j ∈ Set.range tri := by
    ext j
    simp only [mem_image, mem_filter, mem_range, Set.mem_range]
    constructor
    · rintro ⟨k, ⟨-, hk⟩, rfl⟩
      exact ⟨by unfold tri; omega, k, rfl⟩
    · rintro ⟨hj, k, rfl⟩
      exact ⟨k, ⟨by have := le_tri k; omega, by unfold tri at hj; omega⟩, rfl⟩
  rw [← himage, sum_image fun a _ b _ h => tri_strictMono.injective h]
  rfl

end sigmaMexOverpartition_eq_D3

open sigmaMexOverpartition_eq_D3 PowerSeries in
/--
**The overpartition mex sum counts three-colored distinct-part partitions.** For an
overpartition $\pi$, let $\overline{\mathrm{mex}}(\pi)$ be the least positive integer that does
not occur among the non-overlined parts of $\pi$, and let $\sigma\overline{\mathrm{mex}}(n)$ be
the sum of $\overline{\mathrm{mex}}(\pi)$ over all overpartitions $\pi$ of $n$. For every
positive integer $n$, $\sigma\overline{\mathrm{mex}}(n) = D_3(n)$, the number of partitions of
$n$ into distinct parts in three colors: the number of triples $(A, B, C)$ of subsets of
$\{1, \dots, n\}$ whose three element sums add up to $n$.

Source: Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over Overpartitions*,
Journal of Integer Sequences 27 (2024), Article 24.7.1, Theorem 2.
-/
public theorem sigmaMexOverpartition_eq_D3 (n : ℕ) (hn : 0 < n) :
    sigmaMexOverpartition 1 n = D3 n := by
  -- The argument works for every `n`; the source states the identity for positive `n`.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hE : pentagonalSeries ℤ ≠ 0 := by
    intro h
    have h0 := coeff_pentagonalSeries_pentagonal (R := ℤ) 0
    rw [h] at h0
    simp at h0
  -- With `D = opSeries * f(q)`, Gauss's identity gives `ψ = D² f(q)`, so `opSeries * ψ = D³`.
  have htri : triSeries = (opSeries * pentagonalSeries ℤ) ^ 2 * pentagonalSeries ℤ := by
    apply mul_right_cancel₀ hE
    rw [triSeries_mul_pentagonal, ← distinct_mul_pentagonal]
    ring
  have hcube : opSeries * triSeries = (opSeries * pentagonalSeries ℤ) ^ 3 := by
    rw [htri]
    ring
  have h3 := (X_pow_dvd_distinct_sub (m + 1)).trans (sub_dvd_pow_sub_pow _ _ 3)
  rw [X_pow_dvd_iff] at h3
  have h := h3 (m + 1) (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero, ← hcube, coeff_opSeries_mul_triSeries, coeff_prod_cube] at h
  exact_mod_cast h

namespace sigmaMexOverpartition_generating_function

open PowerSeries Finset UpperHalfPlane Function QPochhammer sigmaMexOverpartition_eq_D3
open scoped PowerSeries.WithPiTopology

local notation "𝕢" => Periodic.qParam 1

/-! ### Growth of the overpartition counts -/

private theorem overlines_val_le {n : ℕ} (O : Nat.Overpartition n) :
    O.overlines.val ≤ O.toPartition.parts :=
  (Multiset.le_iff_subset O.overlines.nodup).2 fun _ ha =>
    Multiset.mem_toFinset.mp (O.overlines_subset ha)

/-- Splitting off the overlined parts maps an overpartition of `n` to a pair of partitions of
complementary sizes: the non-overlined parts and the overlined ones. -/
private def split {n : ℕ} (O : Nat.Overpartition n) :
    Σ ab : antidiagonal n, Nat.Partition ab.1.1 × Nat.Partition ab.1.2 :=
  ⟨⟨((O.toPartition.parts - O.overlines.val).sum, O.overlines.val.sum), by
      rw [mem_antidiagonal, ← Multiset.sum_add, Multiset.sub_add_cancel (overlines_val_le O),
        O.toPartition.parts_sum]⟩,
    ⟨⟨O.toPartition.parts - O.overlines.val,
      fun ha => O.toPartition.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha), rfl⟩,
     ⟨O.overlines.val,
      fun ha => O.toPartition.parts_pos (Multiset.mem_of_le (overlines_val_le O) ha), rfl⟩⟩⟩

private theorem split_injective (n : ℕ) : Injective (split (n := n)) := by
  let h : (Σ ab : antidiagonal n, Nat.Partition ab.1.1 × Nat.Partition ab.1.2) →
      Multiset ℕ × Multiset ℕ := fun x => (x.2.1.parts, x.2.2.parts)
  refine Injective.of_comp (f := h) fun O O' hOO' => ?_
  simp only [h, split, comp_apply, Prod.mk.injEq] at hOO'
  obtain ⟨h1, h2⟩ := hOO'
  refine Nat.Overpartition.ext (Nat.Partition.ext ?_) (Finset.val_inj.mp h2)
  rw [← Multiset.sub_add_cancel (overlines_val_le O),
    ← Multiset.sub_add_cancel (overlines_val_le O'), h1, h2]

private theorem overpartitionCount_le (n : ℕ) :
    overpartitionCount n ≤ ∑ ab ∈ antidiagonal n,
      Fintype.card (Nat.Partition ab.1) * Fintype.card (Nat.Partition ab.2) := by
  have h := Fintype.card_le_of_injective _ (split_injective n)
  simp only [Fintype.card_sigma, Fintype.card_prod] at h
  rwa [overpartitionCount, ← Finset.sum_coe_sort (antidiagonal n)]

private theorem summable_overpartitionCount {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable fun n => (overpartitionCount n : ℝ) * t ^ n := by
  have hp : Summable fun n => (Fintype.card (Nat.Partition n) : ℝ) * t ^ n := by
    have := ColoredPartitionsJensen.summable_card_restricted (fun _ => True) ht0 ht1
    simpa [Nat.Partition.restricted, Finset.card_univ] using this
  have hn : Summable fun n => ‖(Fintype.card (Nat.Partition n) : ℝ) * t ^ n‖ := by
    simpa only [Real.norm_eq_abs] using hp.abs
  have hc := summable_norm_sum_mul_antidiagonal_of_summable_norm hn hn
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hc
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)]
  calc (overpartitionCount n : ℝ) * t ^ n
      ≤ ((∑ ab ∈ antidiagonal n,
          Fintype.card (Nat.Partition ab.1) * Fintype.card (Nat.Partition ab.2) : ℕ) : ℝ) *
          t ^ n := by
        gcongr
        exact_mod_cast overpartitionCount_le n
    _ = _ := by
        push_cast
        rw [sum_mul]
        refine sum_congr rfl fun ab hab => ?_
        rw [mem_antidiagonal] at hab
        rw [← hab, pow_add]
        ring

/-! ### The two factors on the unit disk -/

/-- The overpartition series `∑ p̄(n) q^n` as a function of `q`. -/
private noncomputable def opFun (q : ℂ) : ℂ := ∑' n : ℕ, (overpartitionCount n : ℂ) * q ^ n

private theorem represents_op : Represents opSeries opFun := fun τ => by
  have hs : Summable fun n : ℕ => (overpartitionCount n : ℂ) * 𝕢 τ ^ n :=
    (summable_overpartitionCount (norm_nonneg _)
      (Periodic.norm_qParam_lt_one one_pos τ.im_pos)).of_norm_bounded fun n => by
        simp [norm_pow]
  refine hs.hasSum.congr_fun fun n => ?_
  simp only [coeff_opSeries, Int.cast_natCast]

/-- The series `∑_{k ≥ 0} X^{r k(k+1)/2}`. -/
private noncomputable def triSeriesR (r : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => Set.indicator (Set.range fun k => r * tri k) 1 n

private theorem triR_injective {r : ℕ} (hr : 0 < r) : Injective fun k => r * tri k :=
  (mul_right_injective₀ hr.ne').comp tri_strictMono.injective

private theorem norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq hk

private theorem represents_triSeriesR {r : ℕ} (hr : 0 < r) :
    Represents (triSeriesR r) (fun q => ramanujanThetaRaw ((q ^ r) ^ 3) (q ^ r)) := by
  intro τ
  have lt1 := norm_pow_lt_one (Periodic.norm_qParam_lt_one one_pos τ.im_pos) hr.ne'
  apply ((triR_injective hr).hasSum_iff ?_).mp
  · refine (hasSum_tri lt1).congr_fun fun k => ?_
    simp [triSeriesR, Set.indicator_of_mem (Set.mem_range_self k), pow_mul]
  · intro n hn
    simp [triSeriesR, Set.indicator_of_notMem hn]

-- The coefficients of `opSeries * triSeriesR r` are the shifted overpartition sums.
private theorem coeff_opSeries_mul_triSeriesR (n : ℕ) {r : ℕ} (hr : 0 < r) :
    coeff n (opSeries * triSeriesR r) = sigmaMexOverpartition r n := by
  classical
  rw [← sigmaMexOverpartition_eq_sum_shifted_count n r hr, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (triSeriesR r) * coeff j opSeries)]
  simp only [coeff_opSeries, triSeriesR, coeff_mk, Set.indicator_apply, Pi.one_apply,
    ite_mul, one_mul, zero_mul, Nat.cast_sum]
  rw [← sum_filter]
  have himage : ((range (n + 1)).filter fun k => r * (k * (k + 1) / 2) ≤ n).image
      (fun k => r * tri k) = (range (n + 1)).filter fun j => j ∈ Set.range fun k => r * tri k := by
    ext j
    simp only [mem_image, mem_filter, mem_range, Set.mem_range]
    constructor
    · rintro ⟨k, ⟨-, hk⟩, rfl⟩
      exact ⟨Nat.lt_succ_of_le hk, k, rfl⟩
    · rintro ⟨hj, k, rfl⟩
      exact ⟨k, ⟨lt_of_le_of_lt ((le_tri k).trans (Nat.le_mul_of_pos_left _ hr)) hj,
        Nat.le_of_lt_succ hj⟩, rfl⟩
  rw [← himage, sum_image fun a _ b _ h => triR_injective hr h]
  rfl

/-- `(-q; q)_∞ (q; q)_∞ = (q²; q²)_∞` for `‖q‖ < 1`, factor by factor. -/
private theorem qPochhammer_neg_mul {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInfRaw (-q) q * qPochhammerInfRaw q q = qPochhammerInfRaw (q ^ 2) (q ^ 2) :=
  ((QPochhammer.hasProd_qPochhammerInf (-q) q hq).mul
    (QPochhammer.hasProd_qPochhammerInf q q hq)).unique
    ((QPochhammer.hasProd_qPochhammerInf (q ^ 2) (q ^ 2)
      (norm_pow_lt_one hq two_ne_zero)).congr_fun fun n => by ring)

end sigmaMexOverpartition_generating_function

open sigmaMexOverpartition_eq_D3 sigmaMexOverpartition_generating_function QPochhammer
  UpperHalfPlane Function in
/--
**Generating function of the overpartition r-mex sums.** Let $r$ be a positive integer and $q$
a complex number with $|q| < 1$. Write $(a;q)_\infty = \prod_{j \ge 0} (1 - a q^j)$, and let
$\sigma_r\overline{\mathrm{mex}}(n)$ be the sum over all overpartitions $\pi$ of $n$ of
$\overline{\mathrm{mex}}_r(\pi)$, the least positive integer occurring fewer than $r$ times among
the non-overlined parts of $\pi$. Then
$$
\sum_{n \ge 0} \sigma_r\overline{\mathrm{mex}}(n)\, q^n =
\frac{(-q;q)_\infty\,(q^{2r};q^{2r})_\infty}{(q;q)_\infty\,(q^r;q^{2r})_\infty}.
$$

Source: Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over Overpartitions*,
Journal of Integer Sequences 27 (2024), Article 24.7.1, Theorem 6, stated there as an identity of
$q$-series; the evaluation at complex $q$ with $|q| < 1$ is proved here.
-/
public theorem sigmaMexOverpartition_generating_function
    (r : ℕ) (hr : 0 < r) (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sigmaMexOverpartition r n : ℂ) * q ^ n) =
      qPochhammerInfRaw (-q) q * qPochhammerInfRaw (q ^ (2 * r)) (q ^ (2 * r)) /
        (qPochhammerInfRaw q q *
          qPochhammerInfRaw (q ^ r) (q ^ (2 * r))) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [tsum_eq_single 0 fun n hn => by simp [hn]]
    have h0 := sigmaMexOverpartition_eq_sum_shifted_count 0 r hr
    rw [Finset.sum_filter, Finset.sum_range_one] at h0
    simp [overpartitionCount_zero] at h0
    simp [← h0, qPochhammerInfRaw, hr.ne']
  -- Write `q = 𝕢 τ` with `τ` in the upper half-plane.
  let τ : ℍ := ⟨Periodic.invQParam 1 q, Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
  have hτ : Periodic.qParam 1 (τ : ℂ) = q := Periodic.qParam_right_inv one_ne_zero hq0
  -- The sum is the overpartition series times `ψ(q^r)`.
  have hS := (represents_op.mul (represents_triSeriesR hr)) τ
  simp only [hτ, coeff_opSeries_mul_triSeriesR _ hr, Int.cast_natCast] at hS
  -- The overpartition series times `f(q)²` is `f(q²)`.
  have hP := ((represents_op.mul represents_pentagonal).mul represents_pentagonal) τ
  rw [distinct_mul_pentagonal] at hP
  have hP' := hP.unique (represents_expand_two τ)
  simp only [hτ] at hP'
  have hq2 := norm_pow_lt_one hq two_ne_zero
  have hqr := norm_pow_lt_one hq hr.ne'
  have hq2r := norm_pow_lt_one hq (by omega : 2 * r ≠ 0)
  have e : (q ^ r) ^ 2 = q ^ (2 * r) := by ring
  have hψ := (ramanujan_psi_f_chi_eq_qPochhammer (q ^ r) hqr).1
  have h4 := (ramanujan_psi_f_chi_eq_qPochhammer (q ^ r) hqr).2.2.2
  rw [e] at hψ h4
  have hneg := qPochhammer_neg_mul hq
  rw [hS.tsum_eq, ramanujanThetaRaw_symm, hψ, h4]
  rw [qPochhammerInfRaw_eq_eulerFunction hq, qPochhammerInfRaw_eq_eulerFunction hq2] at hneg
  rw [qPochhammerInfRaw_eq_eulerFunction hq, qPochhammerInfRaw_eq_eulerFunction hqr,
    qPochhammerInfRaw_eq_eulerFunction hq2r]
  have h1 := eulerFunction_ne_zero hq
  have hr1 := eulerFunction_ne_zero hqr
  have h2r := eulerFunction_ne_zero hq2r
  have hO : opFun q = eulerFunction (q ^ 2) / (eulerFunction q * eulerFunction q) := by
    field_simp
    linear_combination hP'
  rw [hO, ← hneg]
  field_simp

namespace OverpartitionMexEta

open PowerSeries UpperHalfPlane Function QPochhammer
open sigmaMexOverpartition_eq_D3 sigmaMexOverpartition_generating_function

local notation "𝕢" => Periodic.qParam 1
local notation "𝔣" => qEulerProduct

-- Eliminate the upper-half-plane parameter at a nonzero point of the disk.
private theorem repAt {F : ℤ⟦X⟧} {f : ℂ → ℂ} (h : Represents F f)
    {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasSum (fun n : ℕ => (F.coeff n : ℂ) * q ^ n) (f q) := by
  let τ : ℍ := ⟨Periodic.invQParam 1 q, Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
  have hτ : 𝕢 (τ : ℂ) = q := Periodic.qParam_right_inv one_ne_zero hq0
  simpa only [hτ] using h τ

private theorem repExpand {F : ℤ⟦X⟧} {f : ℂ → ℂ} (h : Represents F f)
    (d : ℕ) (hd : d ≠ 0) : Represents (expand d hd F) (fun q => f (q ^ d)) := by
  intro τ
  have hh := repAt h (norm_pow_lt_one (Periodic.norm_qParam_lt_one one_pos τ.im_pos) hd)
    (pow_ne_zero _ (Periodic.qParam_ne_zero _))
  have hi : Injective (d * ·) := mul_right_injective₀ hd
  apply (hi.hasSum_iff ?_).mp
  · refine hh.congr_fun fun n => ?_
    rw [Function.comp_apply, coeff_expand_mul, pow_mul]
  · intro n hn
    have hn' : ¬ d ∣ n := by simpa [dvd_def, eq_comm] using hn
    simp [coeff_expand_of_not_dvd _ _ _ hn']

private theorem repOne : Represents (1 : ℤ⟦X⟧) (fun _ => 1) := by
  intro τ
  refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n => ?_
  rw [coeff_one]
  split_ifs with h <;> simp_all

private theorem repX : Represents X (fun q => q) := by
  intro τ
  simpa +contextual [coeff_X, ite_mul] using hasSum_ite_eq (1 : ℕ) (𝕢 τ)

private theorem repPow {F : ℤ⟦X⟧} {f : ℂ → ℂ} (h : Represents F f) (n : ℕ) :
    Represents (F ^ n) (fun q => f q ^ n) := by
  induction n with
  | zero => simpa using repOne
  | succ n ih => simpa only [pow_succ] using ih.mul h

private theorem repEuler (d : ℕ) (hd : d ≠ 0) :
    Represents (𝔣 d) (fun q => eulerFunction (q ^ d)) := by
  rw [qEulerProduct_eq_expand d hd]
  exact repExpand represents_pentagonal d hd

-- The reciprocal Euler product has the ordinary partition numbers as its coefficients.
private noncomputable def partSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => Fintype.card (Nat.Partition n)

private theorem repPart : Represents partSeries (fun q => (eulerFunction q)⁻¹) := by
  intro τ
  have hq : ‖𝕢 τ‖ < 1 := Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have h := (ColoredPartitionsJensen.hasSum_card_partition hq).1
  change HasSum (fun n : ℕ => (partSeries.coeff n : ℂ) * 𝕢 τ ^ n) (eulerFunction (𝕢 τ))⁻¹
  rw [eulerFunction_eq_tprod hq]
  simpa [ColoredPartitionsJensen.partGen, ColoredPartitionsJensen.eulerP, partSeries] using h

private theorem euler_mul_part (d : ℕ) (hd : d ≠ 0) :
    𝔣 d * expand d hd partSeries = 1 := by
  refine ((repEuler d hd).mul (repExpand repPart d hd)).eq_of_eval repOne ?_
  intro q hq
  exact mul_inv_cancel₀ (eulerFunction_ne_zero (norm_pow_lt_one hq hd))

-- Multiplication by this series changes none of the coefficients modulo `2 ^ k`.
private noncomputable def correction (d k : ℕ) (hd : d ≠ 0) : ℤ⟦X⟧ :=
  𝔣 d ^ (2 ^ k) * (expand (d * 2) (Nat.mul_ne_zero hd two_ne_zero) partSeries) ^ (2 ^ (k - 1))

private theorem map_correction (d k : ℕ) (hd : d ≠ 0) (hk : 1 ≤ k) :
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ k))) (correction d k hd) = 1 := by
  let ρ := Int.castRingHom (ZMod (2 ^ k))
  have hpow : PowerSeries.map ρ (𝔣 d ^ (2 ^ k)) =
      PowerSeries.map ρ (𝔣 (d * 2) ^ (2 ^ (k - 1))) := by
    ext n
    simp only [coeff_map, ρ, Int.coe_castRingHom]
    apply (ZMod.intCast_eq_intCast_iff _ _ _).2
    simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_one, mul_one, Nat.sub_add_cancel hk] using
      qEulerProduct_iterated_primePower_congruence 2 k d 1 1 Nat.prime_two
        (Nat.pos_of_ne_zero hd) one_pos one_pos hk n
  rw [correction, map_mul, hpow, ← map_mul, ← mul_pow,
    euler_mul_part (d * 2) (Nat.mul_ne_zero hd two_ne_zero), one_pow, map_one]

-- Evaluation of the mex series in Euler-product form, with summability retained.
private theorem repMex (r : ℕ) (hr : 0 < r) :
    Represents (opSeries * triSeriesR r) (fun q =>
      eulerFunction (q ^ 2) / eulerFunction q ^ 2 *
        (eulerFunction (q ^ (2 * r)) ^ 2 / eulerFunction (q ^ r))) := by
  intro τ
  have hq : ‖𝕢 τ‖ < 1 := Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hop := (((represents_op.mul represents_pentagonal).mul represents_pentagonal) τ)
  rw [distinct_mul_pentagonal] at hop
  have hop' := hop.unique (represents_expand_two τ)
  have he : opFun (𝕢 τ) = eulerFunction (𝕢 τ ^ 2) / eulerFunction (𝕢 τ) ^ 2 := by
    apply (eq_div_iff (pow_ne_zero _ (eulerFunction_ne_zero hq))).2
    simpa only [pow_two, mul_assoc] using hop'
  have hrq := norm_pow_lt_one hq hr.ne'
  have hψ := gauss_analytic hrq
  have hf : ramanujanThetaRaw ((𝕢 τ ^ r) ^ 3) (𝕢 τ ^ r) =
      eulerFunction (𝕢 τ ^ (2 * r)) ^ 2 / eulerFunction (𝕢 τ ^ r) := by
    apply (eq_div_iff (eulerFunction_ne_zero hrq)).2
    have hpow : (𝕢 τ ^ r) ^ 2 = 𝕢 τ ^ (2 * r) := by rw [← pow_mul, Nat.mul_comm r 2]
    rw [hpow] at hψ
    simpa only [pow_two] using hψ
  simpa only [he, hf] using (represents_op.mul (represents_triSeriesR hr)) τ

-- The analytic simplification uses integer powers, including the negative exponent at `k = 1`.
private theorem foldFactors (x a b c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0)
    (n m : ℕ) (hn : 1 ≤ n) :
    x * (a / b ^ 2 * (d ^ 2 / c)) * (c ^ n * d⁻¹ ^ m) =
      x * a * c ^ (n - 1) / (b ^ 2 * d ^ ((m : ℤ) - 2)) := by
  have hn' : c ^ n / c = c ^ (n - 1) := by
    apply (div_eq_iff hc).2
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hm' : d ^ ((m : ℤ) - 2) = d ^ m / d ^ 2 := by
    rw [zpow_sub₀ hd]
    simp
  rw [hm', ← hn']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, inv_pow]
  ac_rfl

end OverpartitionMexEta

open PowerSeries QPochhammer UpperHalfPlane Function OverpartitionMexEta
  sigmaMexOverpartition_eq_D3 sigmaMexOverpartition_generating_function in
/--
**Eta-quotient congruence for sums of overpartition minimal excludants.** Let $r \ge 1$ and
$k \ge 1$ be integers, and for $n \ge 0$ let $\sigma_r \overline{\mathrm{mex}}(n)$ be the sum, over
all overpartitions of $n$, of the least positive integer occurring fewer than $r$ times among the
non-overlined parts. Then there are integers $c_0, c_1, c_2, \dots$ such that for every complex $q$
with $|q| < 1$, writing $f_d = (q^d; q^d)_\infty = \prod_{m \ge 1} (1 - q^{dm})$,
$$q^{3r} \frac{f_{48} f_{24r}^{2^k - 1}}{f_{24}^2 f_{48r}^{2^{k-1} - 2}} = \sum_{j \ge 0} c_j q^j,$$
and for every $j \ge 0$ we have $c_j \equiv \sigma_r \overline{\mathrm{mex}}(n) \pmod{2^k}$ when
$j = 24n + 3r$ with $n \ge 0$, and $c_j \equiv 0 \pmod{2^k}$ otherwise.

The exponent $2^{k-1} - 2$ is an integer; at $k = 1$ it equals $-1$, so $f_{48r}$ then appears
in the numerator.

Source: Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over Overpartitions*,
Journal of Integer Sequences 27 (2024), Article 24.7.1, Proposition 16.
-/
public theorem etaQuotient_sigmaMexOverpartition_modEq
    (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∃ c : ℕ → ℤ,
      (∀ q : ℂ, ‖q‖ < 1 →
        q ^ (3 * r) *
            qPochhammerInfRaw (q ^ 48) (q ^ 48) *
            qPochhammerInfRaw (q ^ (24 * r)) (q ^ (24 * r)) ^
              ((2 : ℕ) ^ k - 1) /
          (qPochhammerInfRaw (q ^ 24) (q ^ 24) ^ 2 *
            qPochhammerInfRaw (q ^ (48 * r)) (q ^ (48 * r)) ^
              ((2 : ℤ) ^ (k - 1) - 2)) =
          ∑' j : ℕ, (c j : ℂ) * q ^ j) ∧
      ∀ j : ℕ,
        Int.ModEq ((2 : ℤ) ^ k) (c j)
          (if 3 * r ≤ j ∧ 24 ∣ j - 3 * r then
            (sigmaMexOverpartition r ((j - 3 * r) / 24) : ℤ)
          else 0) := by
  classical
  have hr' : 0 < r := hr
  have hd : 24 * r ≠ 0 := by positivity
  let B : ℤ⟦X⟧ := X ^ (3 * r) * expand 24 (by decide) (opSeries * triSeriesR r)
  let F := B * correction (24 * r) k hd
  refine ⟨fun j => F.coeff j, ?_, ?_⟩
  · intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · have hs : 3 * r ≠ 0 := by positivity
      rw [tsum_eq_single 0 fun n hn => by simp [hn]]
      have hF : F.coeff 0 = 0 := by
        simp [F, B, mul_assoc, coeff_X_pow_mul', show ¬3 * r ≤ 0 by omega]
      simp [hs, hF]
    have hB := (repPow repX (3 * r)).mul (repExpand (repMex r hr') 24 (by decide))
    have hp := repEuler (24 * r) hd
    have hi := repExpand repPart (24 * r * 2) (Nat.mul_ne_zero hd two_ne_zero)
    have h := repAt (hB.mul ((repPow hp (2 ^ k)).mul (repPow hi (2 ^ (k - 1))))) hq hq0
    have hexp : (24 * r) * 2 = 48 * r := by omega
    have h24 := norm_pow_lt_one hq (show 24 ≠ 0 by decide)
    have h48 := norm_pow_lt_one hq (show 48 ≠ 0 by decide)
    have h24r := norm_pow_lt_one hq hd
    have h48r := norm_pow_lt_one hq (show 48 * r ≠ 0 by positivity)
    change HasSum (fun j : ℕ => (F.coeff j : ℂ) * q ^ j) _ at h
    rw [h.tsum_eq, qPochhammerInfRaw_eq_eulerFunction h24,
      qPochhammerInfRaw_eq_eulerFunction h48, qPochhammerInfRaw_eq_eulerFunction h24r,
      qPochhammerInfRaw_eq_eulerFunction h48r]
    simp only [← pow_mul, hexp, show (24 : ℕ) * (2 * r) = 48 * r by omega]
    have hm : ((2 ^ (k - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (k - 1) := by push_cast; rfl
    rw [← hm]
    have hn : 1 ≤ (2 : ℕ) ^ k := pow_pos (show 0 < (2 : ℕ) by decide) k
    exact (foldFactors (q ^ (3 * r)) (eulerFunction (q ^ 48)) (eulerFunction (q ^ 24))
      (eulerFunction (q ^ (24 * r))) (eulerFunction (q ^ (48 * r)))
      (eulerFunction_ne_zero h24r) (eulerFunction_ne_zero h48r) _ _ hn).symm
  · intro j
    have hm : PowerSeries.map (Int.castRingHom (ZMod (2 ^ k))) F =
        PowerSeries.map (Int.castRingHom (ZMod (2 ^ k))) B := by
      simp only [F, map_mul, map_correction (24 * r) k hd hk, mul_one]
    have hj := congrArg (PowerSeries.coeff j) hm
    simp only [coeff_map, Int.coe_castRingHom] at hj
    have hc := (ZMod.intCast_eq_intCast_iff (F.coeff j) (B.coeff j) (2 ^ k)).mp hj
    have he : B.coeff j = if 3 * r ≤ j ∧ 24 ∣ j - 3 * r then
        (sigmaMexOverpartition r ((j - 3 * r) / 24) : ℤ) else 0 := by
      simp only [B, coeff_X_pow_mul', coeff_expand]
      simp [coeff_opSeries_mul_triSeriesR _ hr', ite_and]
    simpa only [he, Nat.cast_pow, Nat.cast_ofNat] using hc

end

end MetaMathlibExt
