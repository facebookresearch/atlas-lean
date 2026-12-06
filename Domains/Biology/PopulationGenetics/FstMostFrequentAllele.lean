/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Domains.Biology.PopulationGenetics.HomozygosityMajorization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import MathlibExt.Analysis.Convex.GreedyMajorization
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Upper bound on multiallelic `F_ST` given the most frequent allele

Consider `K` equally weighted subpopulations and a locus whose alleles form a type `α`, finite or
infinite, with `p k i` the frequency of allele `i` in subpopulation `k`; sums over the alleles are
series (`∑'`). The fixation index `F_ST = (H_T - H_S) / H_T` compares the mean
within-subpopulation heterozygosity `H_S = 1 - (1/K) ∑_k ∑_i p_{k,i}²` with the total
heterozygosity `H_T = 1 - ∑_i p̄_i²`, where `p̄_i = (1/K) ∑_k p_{k,i}`. For frequency arrays
(`p ≥ 0`, each row summing to `1`) and an allele `a` of largest total `σ₁ = ∑_k p_{k,a} = K M`:

* `F_ST ≥ 0`, with equality exactly when all subpopulations have the same frequencies;
* for `σ₁ < K`, `F_ST ≤ B_K(σ₁)`, where `B_K = fstUpperBound K` is `1` at the integers, equals
  `(K - 1) T / (K - T)` with `T = 1 - s (J - 1) (2 - J s)` and `J = ⌈1/s⌉` for `0 < s < 1`, and
  a ratio of quadratics in `s`, `⌊s⌋` and `{s}` for non-integer `1 < s < K`;
* `B_K` is continuous on `(0, K)` and equals `1` there exactly at `s = 1, …, K - 1`;
* for an integer `σ₁ = m ∈ [1, K)`, `F_ST = 1` exactly when allele `a` is fixed in exactly `m`
  subpopulations and every other subpopulation is fixed for some other allele.

## Main definitions

* `fst`: the fixation index of `K` equally weighted subpopulations.
* `fstUpperBound`: the bound `B_K` on `F_ST` as a function of `σ₁`.

## Main results

* `fst_bounds_of_most_frequent_allele`: the four statements above, and the values of `B_K` in
  its three cases.

## Implementation notes

With `S = ∑_k ∑_i p_{k,i}²`, `σ_i = ∑_k p_{k,i}` and `Q = ∑_i σ_i²`,
`F_ST = (K S - Q) / (K² - Q)` for `K ≥ 1`. For a frequency array with allele `a` of largest
total, `S ≤ K`, `S ≤ Q ≤ K S` and `Q ≤ σ₁ K`, so `Q < K²` when `σ₁ < K`.

* The lower bound and its equality case come from
  `2 (K ∑_k x_k² - (∑_k x_k)²) = ∑_k ∑_l (x_k - x_l)²` for each allele.
* For `σ₁ < K`, `F_ST = 1` exactly when `S = K`, that is, when every row is fixed for some
  allele.
* The greedy bound `ConvexOn.sum_le_mul_add_of_sum_eq`
  (`MathlibExt.Analysis.Convex.GreedyMajorization`) gives `∑ x_i² ≤ c² g(t/c)` for finitely
  many `x_i ∈ [0, c]` with sum `t ≥ 0`, where `g(x) = ⌊x⌋ + {x}²`. As `g` is monotone, the same
  bound holds for a summable family, through its finite partial sums.
* For `0 < σ₁ < 1`, every frequency is at most `σ_i ≤ σ₁`, so each row's squared sum is at most
  `σ₁² g(1/σ₁) = ⌊1/σ₁⌋ σ₁² + ({1/σ₁} σ₁)²`, which item 6 of
  `HomozygosityMajorization.majorization_bounds_of_most_frequent_allele` turns into `T`.
  Then `S ≤ K T`, and `Q ≥ S` gives the bound.
* For non-integer `1 < σ₁ < K`, split `S = S₁ + R` into allele `a` and the other alleles; then
  `Q ≥ σ₁² + R`. The greedy bound with cap `1` gives `S₁ ≤ g(σ₁)`. It also gives
  `R ≤ ∑_k (1 - p_{k,a})² ≤ g(K - σ₁)`, because each row has
  `∑_{i ≠ a} p_{k,i}² ≤ (1 - p_{k,a})²`.
* As `g(x) = x - {x} (1 - {x})`, `g` is continuous by `ContinuousOn.comp_fract''`. For `K ≥ 2`,
  the bound is `(K - 1) T / (K - T)` with `T = s² g(1/s)` on `(0, 1]`. On `[1, K)` it is
  `(K g(s) + (K - 1) g(K - s) - s²) / (K² - g(K - s) - s²)`, whose numerator is smaller than its
  denominator by `2 K {s} (1 - {s})`.

## References

* N. Alcala and N. A. Rosenberg, *Mathematical constraints on `F_ST`: multiallelic markers in
  arbitrarily many populations*, Phil. Trans. R. Soc. B 377 (2022) 20200414, Sections 2 and 3
  and Appendix A.
-/

@[expose] public section

open Finset Set

namespace Domains.Biology.PopulationGenetics.FstMostFrequentAllele

variable {K : ℕ} {α : Type*}

/-- **Fixation index of equally weighted subpopulations.** For $K$ subpopulations, a set of
alleles, finite or infinite, and real numbers $p_{k,i}$, the frequency of allele $i$ in
subpopulation $k$, let
$H_S = 1 - \frac1K \sum_k \sum_i p_{k,i}^2$ and $H_T = 1 - \sum_i \bar p_i^2$ with
$\bar p_i = \frac1K \sum_k p_{k,i}$. The fixation index is

$$
F_{ST} = \frac{H_T - H_S}{H_T}
  = \frac{\frac{1}{K}\sum_{k=1}^{K}\sum_{i} p_{k,i}^2
      - \sum_{i}\big(\sum_{k=1}^{K} \frac{p_{k,i}}{K}\big)^2}
    {1 - \sum_{i}\big(\sum_{k=1}^{K} \frac{p_{k,i}}{K}\big)^2},
$$

where the sums over alleles are series, a sum of a family that is not summable is read as $0$,
the ratio is read as $0$ when $H_T = 0$, and $\frac1K$ is read as $0$ when $K = 0$. When the
frequencies of each subpopulation are nonnegative and sum to $1$, $H_S$ and $H_T$ are the mean
within-subpopulation and the total heterozygosity.

Source: N. Alcala and N. A. Rosenberg, *Mathematical constraints on $F_{ST}$: multiallelic markers
in arbitrarily many populations*, Phil. Trans. R. Soc. B 377 (2022) 20200414, Equation (1.1) in
Section 1 and Equation (2.1) in Section 2. -/
noncomputable def fst (p : Fin K → α → ℝ) : ℝ :=
  ((1 / K) * ∑ k, ∑' i, p k i ^ 2 - ∑' i, (∑ k, p k i / K) ^ 2) /
    (1 - ∑' i, (∑ k, p k i / K) ^ 2)

/-- **Bound on F_ST from the frequency of the most frequent allele.** For a natural number $K$ and
a real number $s$, with $J = \lceil 1/s \rceil$, $\lfloor s \rfloor$ the integer part and
$\{s\} = s - \lfloor s \rfloor$ the fractional part, the bound $B_K(s)$ is $1$ if $s$ is an
integer;

$$
\frac{(K-1)\,\big[1 - s(J-1)(2 - Js)\big]}{K - \big[1 - s(J-1)(2 - Js)\big]}
$$

if $s < 1$ is not an integer; and otherwise

$$
\frac{K(K-1) - s^2 + \lfloor s\rfloor - 2(K-1)\{s\} + (2K-1)\{s\}^2}
  {K(K-1) - s^2 - \lfloor s\rfloor + 2s - \{s\}^2},
$$

with a ratio read as $0$ when its denominator is $0$.

Source: N. Alcala and N. A. Rosenberg, *Mathematical constraints on $F_{ST}$: multiallelic markers
in arbitrarily many populations*, Phil. Trans. R. Soc. B 377 (2022) 20200414, Equation (3.1) in
Section 3(b), which gives the bound for $0 < s < K$, with $s$ the total $\sigma_1$ of the most
frequent allele over the $K$ subpopulations. -/
noncomputable def fstUpperBound (K : ℕ) (s : ℝ) : ℝ :=
  if Int.fract s = 0 then 1
  else if s < 1 then
    (K - 1) * (1 - s * (⌈1 / s⌉ - 1) * (2 - ⌈1 / s⌉ * s)) /
      (K - (1 - s * (⌈1 / s⌉ - 1) * (2 - ⌈1 / s⌉ * s)))
  else
    (K * (K - 1) - s ^ 2 + ⌊s⌋ - 2 * (K - 1) * Int.fract s + (2 * K - 1) * Int.fract s ^ 2) /
      (K * (K - 1) - s ^ 2 - ⌊s⌋ + 2 * s - Int.fract s ^ 2)

/-! ### The greedy sum of squares `⌊x⌋ + {x}²` -/

-- `x ↦ ⌊x⌋ + {x}²`, which bounds the sum of squares of numbers in `[0, 1]` summing to `x ≥ 0`.
private noncomputable def greedySq (x : ℝ) : ℝ := ⌊x⌋ + Int.fract x ^ 2

-- `⌊x⌋ + {x}² = x - {x} (1 - {x})`.
private theorem greedySq_eq (x : ℝ) :
    greedySq x = x - Int.fract x * (1 - Int.fract x) := by
  have h := Int.floor_add_fract x
  unfold greedySq
  linear_combination h

private theorem continuous_greedySq : Continuous greedySq := by
  have hc : Continuous ((fun y : ℝ => y * (1 - y)) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (by fun_prop) (by norm_num)
  have : greedySq = fun x => x - ((fun y : ℝ => y * (1 - y)) ∘ Int.fract) x := by
    funext x
    rw [greedySq_eq]
    rfl
  rw [this]
  exact continuous_id.sub hc

private theorem fract_mul_one_sub_nonneg (x : ℝ) : 0 ≤ Int.fract x * (1 - Int.fract x) :=
  mul_nonneg (Int.fract_nonneg x) (sub_nonneg.2 (Int.fract_lt_one x).le)

-- For an integer `m`, `{m - x} (1 - {m - x}) = {x} (1 - {x})`.
private theorem fract_int_sub_mul (m : ℤ) (x : ℝ) :
    Int.fract ((m : ℝ) - x) * (1 - Int.fract ((m : ℝ) - x)) =
      Int.fract x * (1 - Int.fract x) := by
  rw [sub_eq_add_neg, Int.fract_intCast_add]
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.2 h, h]
  · rw [Int.fract_neg h]
    ring

private theorem greedySq_int_sub (m : ℤ) (x : ℝ) :
    greedySq ((m : ℝ) - x) = m - x - Int.fract x * (1 - Int.fract x) := by
  rw [greedySq_eq, fract_int_sub_mul]

private theorem greedySq_le (x : ℝ) : greedySq x ≤ x := by
  rw [greedySq_eq]
  linarith [fract_mul_one_sub_nonneg x]

-- `⌊y⌋ + {y}² < y²` for `y > 1`.
private theorem greedySq_lt_sq {y : ℝ} (hy : 1 < y) : greedySq y < y ^ 2 := by
  have h := Int.floor_add_fract y
  have hf0 := Int.fract_nonneg y
  have hfl : (1 : ℝ) ≤ ⌊y⌋ := by
    have : (1 : ℤ) ≤ ⌊y⌋ := Int.le_floor.2 (by exact_mod_cast hy.le)
    exact_mod_cast this
  have e : greedySq y = (⌊y⌋ : ℝ) + Int.fract y ^ 2 := rfl
  rw [e]
  generalize (⌊y⌋ : ℝ) = n at h hfl
  generalize Int.fract y = f at h hf0
  subst h
  rcases eq_or_lt_of_le hfl with h1 | h1
  · subst h1
    nlinarith
  · nlinarith

-- `⌊y⌋ + {y}² ≤ y²` for `y ≥ 0`.
private theorem greedySq_le_sq {y : ℝ} (hy : 0 ≤ y) : greedySq y ≤ y ^ 2 := by
  rcases lt_or_ge 1 y with h1 | h1
  · exact (greedySq_lt_sq h1).le
  · rcases eq_or_lt_of_le h1 with h | h
    · subst h
      norm_num [greedySq]
    · have hfl : ⌊y⌋ = 0 := Int.floor_eq_iff.2 ⟨by simpa using hy, by simpa using h⟩
      have hfr : Int.fract y = y := Int.fract_eq_self.2 ⟨hy, h⟩
      simp [greedySq, hfl, hfr]

-- `⌊x⌋ + {x}²` is monotone.
private theorem monotone_greedySq : Monotone greedySq := by
  intro y y' h
  have hf0 := Int.fract_nonneg y
  have hf1 := Int.fract_lt_one y
  have hf0' := Int.fract_nonneg y'
  rcases eq_or_lt_of_le (Int.floor_mono h) with he | hl
  · have hf : Int.fract y ≤ Int.fract y' := by
      unfold Int.fract
      rw [he]
      linarith
    unfold greedySq
    rw [he]
    nlinarith
  · have h1 : (⌊y⌋ : ℝ) + 1 ≤ ⌊y'⌋ := by exact_mod_cast Int.add_one_le_iff.2 hl
    unfold greedySq
    nlinarith

-- The greedy bound with cap `c > 0`: finitely many numbers in `[0, c]` summing to `t ≥ 0` have
-- squared sum at most `c² (⌊t/c⌋ + {t/c}²)`.
private theorem sum_sq_le_greedySq {ι : Type*} {s : Finset ι} {x : ι → ℝ} {c t : ℝ} (hc : 0 < c)
    (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 c) (hsum : ∑ i ∈ s, x i = t) (ht : 0 ≤ t) :
    ∑ i ∈ s, x i ^ 2 ≤ c ^ 2 * greedySq (t / c) := by
  have hconv : ConvexOn ℝ (Set.Icc 0 c) fun y : ℝ => y ^ 2 :=
    (convexOn_pow 2).subset Set.Icc_subset_Ici_self (convex_Icc 0 c)
  have h0 : 0 ≤ t / c := div_nonneg ht hc.le
  have hq : ((⌊t / c⌋₊ : ℕ) : ℝ) = (⌊t / c⌋ : ℝ) := by
    rw [← Int.natCast_floor_eq_floor h0]
    norm_cast
  have hq0 := Nat.floor_le h0
  have hq1 := Nat.lt_floor_add_one (t / c)
  have hr : t - ⌊t / c⌋₊ * c ∈ Set.Icc 0 c := by
    rw [le_div_iff₀ hc] at hq0
    rw [div_lt_iff₀ hc] at hq1
    constructor <;> nlinarith
  have h := ConvexOn.sum_le_mul_add_of_sum_eq hconv (by simp) hx hr (by rw [hsum]; ring)
  calc ∑ i ∈ s, x i ^ 2 ≤ ⌊t / c⌋₊ * c ^ 2 + (t - ⌊t / c⌋₊ * c) ^ 2 := h
    _ = c ^ 2 * greedySq (t / c) := by
      rw [hq, greedySq, Int.fract]
      field_simp

-- Cap `1`: numbers in `[0, 1]` summing to `t ≥ 0` have squared sum at most `⌊t⌋ + {t}²`.
private theorem sum_sq_le_greedySq_one {ι : Type*} {s : Finset ι} {x : ι → ℝ} {t : ℝ}
    (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 1) (hsum : ∑ i ∈ s, x i = t) (ht : 0 ≤ t) :
    ∑ i ∈ s, x i ^ 2 ≤ greedySq t := by
  simpa using sum_sq_le_greedySq one_pos hx hsum ht

-- The greedy bound with cap `c > 0` for a summable family of numbers in `[0, c]`.
private theorem tsum_sq_le_greedySq {ι : Type*} {x : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hx : ∀ i, x i ∈ Set.Icc 0 c) (hs : Summable x) :
    ∑' i, x i ^ 2 ≤ c ^ 2 * greedySq ((∑' i, x i) / c) := by
  have hsq : Summable fun i => x i ^ 2 :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg _)
      (fun i => by nlinarith [(hx i).1, (hx i).2]) (hs.mul_left c)
  refine Summable.tsum_le_of_sum_le hsq fun s => ?_
  refine (sum_sq_le_greedySq hc (fun i _ => hx i) rfl (sum_nonneg fun i _ => (hx i).1)).trans ?_
  exact mul_le_mul_of_nonneg_left (monotone_greedySq (div_le_div_of_nonneg_right
    (hs.sum_le_tsum s fun i _ => (hx i).1) hc.le)) (sq_nonneg c)

/-! ### The two pieces of the bound -/

-- The bound for `s ≤ 1`, with `T = s² (⌊1/s⌋ + {1/s}²)`.
private noncomputable def boundLeft (K : ℕ) (s : ℝ) : ℝ :=
  (K - 1) * (s ^ 2 * greedySq (1 / s)) / (K - s ^ 2 * greedySq (1 / s))

-- The bound for `s ≥ 1`.
private noncomputable def boundRight (K : ℕ) (s : ℝ) : ℝ :=
  (K * greedySq s + (K - 1) * greedySq (K - s) - s ^ 2) / (K ^ 2 - greedySq (K - s) - s ^ 2)

-- The bound's `T = 1 - s (J - 1) (2 - J s)`, `J = ⌈1/s⌉`, is `s² (⌊1/s⌋ + {1/s}²)` for
-- `0 < s ≤ 1` (item 6 of `majorization_bounds_of_most_frequent_allele`).
private theorem boundT_eq {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    1 - s * (⌈1 / s⌉ - 1) * (2 - ⌈1 / s⌉ * s) = s ^ 2 * greedySq (1 / s) := by
  rw [← (HomozygosityMajorization.majorization_bounds_of_most_frequent_allele).2.2.2.2.2.1 s hs
    hs1, greedySq]
  ring

private theorem sq_mul_greedySq_inv_le {s : ℝ} (hs : 0 < s) : s ^ 2 * greedySq (1 / s) ≤ 1 := by
  have h := greedySq_le_sq (y := 1 / s) (by positivity)
  calc s ^ 2 * greedySq (1 / s) ≤ s ^ 2 * (1 / s) ^ 2 :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by field_simp

private theorem sq_mul_greedySq_inv_lt {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    s ^ 2 * greedySq (1 / s) < 1 := by
  have h := greedySq_lt_sq (y := 1 / s) (by rw [lt_div_iff₀ hs]; linarith)
  calc s ^ 2 * greedySq (1 / s) < s ^ 2 * (1 / s) ^ 2 :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ = 1 := by field_simp

-- For `K ≥ 1`, the denominator of the right piece is positive on `(0, K)`.
private theorem boundRight_den_pos {K : ℕ} {s : ℝ} (hK : 1 ≤ K) (hs : 0 < s) (hsK : s < K) :
    0 < (K : ℝ) ^ 2 - greedySq (K - s) - s ^ 2 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h := greedySq_le ((K : ℝ) - s)
  nlinarith

private theorem continuousOn_boundLeft {K : ℕ} (hK : 2 ≤ K) :
    ContinuousOn (boundLeft K) (Ioi 0) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hT : ContinuousOn (fun s : ℝ => s ^ 2 * greedySq (1 / s)) (Ioi 0) := by
    refine (continuous_pow 2).continuousOn.mul (continuous_greedySq.comp_continuousOn ?_)
    exact (continuousOn_const.div continuousOn_id fun x hx => ne_of_gt hx)
  refine (continuousOn_const.mul hT).div (continuousOn_const.sub hT) fun s hs => ?_
  have := sq_mul_greedySq_inv_le (s := s) hs
  linarith

private theorem continuousOn_boundRight {K : ℕ} (hK : 1 ≤ K) :
    ContinuousOn (boundRight K) (Ioo 0 K) := by
  have hg : Continuous fun s : ℝ => greedySq (K - s) :=
    continuous_greedySq.comp (continuous_const.sub continuous_id)
  refine ((continuous_const.mul continuous_greedySq).add (continuous_const.mul hg) |>.sub
    (continuous_pow 2)).continuousOn.div
    ((continuous_const.sub hg).sub (continuous_pow 2)).continuousOn fun s hs => ?_
  exact (boundRight_den_pos hK hs.1 hs.2).ne'

-- For `K ≥ 2`, on `(0, K)`, the bound is the left piece up to `1` and the right piece from `1`
-- on.
private theorem fstUpperBound_eq_if {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs : 0 < s) (hsK : s < K) :
    fstUpperBound K s = if s ≤ 1 then boundLeft K s else boundRight K s := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hD := boundRight_den_pos (by omega) hs hsK
  have hfr := greedySq_int_sub K s
  have hgs := greedySq_eq s
  have hfl := Int.floor_add_fract s
  push_cast at hfr
  rcases lt_trichotomy s 1 with h1 | rfl | h1
  · have hfs : Int.fract s = s := Int.fract_eq_self.2 ⟨hs.le, h1⟩
    rw [fstUpperBound, ite_eq_right (by rw [hfs]; exact hs.ne'), ite_eq_left h1,
      ite_eq_left h1.le, boundLeft, boundT_eq hs h1.le]
  · have hg1 : greedySq 1 = 1 := by norm_num [greedySq]
    rw [fstUpperBound, ite_eq_left (by simp), ite_eq_left le_rfl, boundLeft]
    simp only [one_pow, div_one, hg1, mul_one]
    have : (K : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  · rw [ite_eq_right (not_le.2 h1), boundRight, fstUpperBound]
    split_ifs with hf hlt
    · rw [eq_div_iff hD.ne', one_mul, hfr, hgs, hf]
      ring
    · exact absurd hlt (not_lt.2 h1.le)
    · rw [hfr, hgs]
      congr 1
      · linear_combination hfl
      · linear_combination (-1 : ℝ) * hfl

private theorem continuousOn_fstUpperBound {K : ℕ} (hK : 2 ≤ K) :
    ContinuousOn (fstUpperBound K) (Ioo 0 K) := by
  have hif : ContinuousOn (fun s => if s ≤ 1 then boundLeft K s else boundRight K s)
      (Ioo 0 K) := by
    refine ContinuousOn.if ?_ ?_ ?_
    · intro s ⟨hs, hfr⟩
      have h1 : s = 1 := by
        have : frontier {a : ℝ | a ≤ 1} = {1} := frontier_Iic
        rw [this] at hfr
        exact hfr
      subst h1
      have := fstUpperBound_eq_if hK hs.1 hs.2
      have h2 : fstUpperBound K 1 = 1 := by simp [fstUpperBound]
      rw [ite_eq_left le_rfl] at this
      have hK1 : (1 : ℝ) < K := hs.2
      have hD := boundRight_den_pos (by omega) one_pos hK1
      have hK1' := greedySq_int_sub K 1
      push_cast at hK1'
      rw [← this, h2, boundRight, eq_comm, div_eq_one_iff_eq hD.ne', hK1']
      norm_num [greedySq]
      ring
    · refine (continuousOn_boundLeft hK).mono fun s hs => hs.1.1
    · refine (continuousOn_boundRight (by omega)).mono fun s hs => hs.1
  exact hif.congr fun s hs => fstUpperBound_eq_if hK hs.1 hs.2

-- For `K ≥ 2`, on `(0, K)`, the bound equals `1` exactly at the integers.
private theorem fstUpperBound_eq_one_iff {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs : 0 < s)
    (hsK : s < K) : fstUpperBound K s = 1 ↔ ∃ m : ℕ, 1 ≤ m ∧ m < K ∧ s = m := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  constructor
  · intro h
    by_cases hf : Int.fract s = 0
    · obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.1 hf
      have hz0 : 0 < z := by
        have : (0 : ℝ) < z := by rw [hz]; exact hs
        exact_mod_cast this
      have hzK : z < K := by
        have : (z : ℝ) < K := by rw [hz]; exact hsK
        exact_mod_cast this
      refine ⟨z.toNat, by omega, by omega, ?_⟩
      rw [← hz]
      have : ((z.toNat : ℤ) : ℝ) = z := by rw [Int.toNat_of_nonneg hz0.le]
      exact_mod_cast this.symm
    · exfalso
      rw [fstUpperBound_eq_if hK hs hsK] at h
      split_ifs at h with h1
      · have hlt : s < 1 := lt_of_le_of_ne h1 fun h1' => hf (by rw [h1']; simp)
        have hT := sq_mul_greedySq_inv_lt hs hlt
        have hden : 0 < (K : ℝ) - s ^ 2 * greedySq (1 / s) := by linarith
        rw [boundLeft, div_eq_one_iff_eq hden.ne'] at h
        nlinarith
      · have hD := boundRight_den_pos (by omega) hs hsK
        rw [boundRight, div_eq_one_iff_eq hD.ne'] at h
        have hfr := greedySq_int_sub K s
        push_cast at hfr
        rw [hfr, greedySq_eq] at h
        have hf0 : 0 < Int.fract s := lt_of_le_of_ne (Int.fract_nonneg s) (Ne.symm hf)
        have hf1 := Int.fract_lt_one s
        have : 0 < Int.fract s * (1 - Int.fract s) := mul_pos hf0 (by linarith)
        nlinarith
  · rintro ⟨m, -, -, rfl⟩
    simp [fstUpperBound]

/-! ### `F_ST` as `(K S - Q) / (K² - Q)` -/

-- The sum `S` of the squared frequencies over subpopulations and alleles.
private noncomputable def sumSq (p : Fin K → α → ℝ) : ℝ := ∑ k, ∑' i, p k i ^ 2

-- The sum `Q` of the squared allele totals `σ_i = ∑_k p_{k,i}`.
private noncomputable def poolSq (p : Fin K → α → ℝ) : ℝ := ∑' i, (∑ k, p k i) ^ 2

private theorem fst_eq (hK : K ≠ 0) (p : Fin K → α → ℝ) :
    fst p = (K * sumSq p - poolSq p) / (K ^ 2 - poolSq p) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have hpool : ∑' i, (∑ k, p k i / K) ^ 2 = poolSq p / K ^ 2 := by
    rw [poolSq, ← tsum_div_const]
    refine tsum_congr fun i => ?_
    rw [← sum_div, div_pow]
  rw [fst, hpool, ← sumSq,
    show 1 / (K : ℝ) * sumSq p - poolSq p / K ^ 2 = (K * sumSq p - poolSq p) / K ^ 2 by
      field_simp,
    show 1 - poolSq p / (K : ℝ) ^ 2 = (K ^ 2 - poolSq p) / K ^ 2 by field_simp,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hK')]

-- `2 (K ∑ x² - (∑ x)²) = ∑_k ∑_l (x_k - x_l)²`.
private theorem sum_sum_sub_sq (x : Fin K → ℝ) :
    ∑ k, ∑ l, (x k - x l) ^ 2 = 2 * (K * ∑ k, x k ^ 2 - (∑ k, x k) ^ 2) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

-- `K ∑ x² - (∑ x)² ≥ 0`, with equality exactly when `x` is constant.
private theorem card_mul_sum_sq_sub_nonneg (x : Fin K → ℝ) :
    0 ≤ K * ∑ k, x k ^ 2 - (∑ k, x k) ^ 2 := by
  have h := sum_sum_sub_sq x
  have : 0 ≤ ∑ k, ∑ l, (x k - x l) ^ 2 :=
    sum_nonneg fun k _ => sum_nonneg fun l _ => sq_nonneg _
  linarith

private theorem card_mul_sum_sq_sub_eq_zero_iff (x : Fin K → ℝ) :
    K * ∑ k, x k ^ 2 - (∑ k, x k) ^ 2 = 0 ↔ ∀ k l, x k = x l := by
  have h2 := sum_sum_sub_sq x
  constructor
  · intro h k l
    rw [h, mul_zero] at h2
    have hk := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun l _ =>
      sq_nonneg (x k - x l)).1 h2 k (Finset.mem_univ k)
    have hkl := (sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (x k - x l)).1 hk l
      (Finset.mem_univ l)
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hkl)
  · intro h
    have h0 : ∑ k, ∑ l, (x k - x l) ^ 2 = 0 :=
      sum_eq_zero fun k _ => sum_eq_zero fun l _ => by rw [h k l, sub_self]; ring
    linarith

-- A nonnegative summable family has sum `0` exactly when it vanishes.
private theorem tsum_eq_zero_iff_of_nonneg {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (h0 : ∀ i, 0 ≤ f i) : ∑' i, f i = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i
    exact congrFun ((hasSum_zero_iff_of_nonneg h0).1 (h ▸ hf.hasSum)) i
  · intro h
    simp [h]

/-! ### Frequency arrays

The lemmas in this section assume `p ≥ 0` with every row summing to `1`; each one takes the other
hypotheses it uses, such as `K ≠ 0`, as arguments.
-/

section Frequencies

variable {p : Fin K → α → ℝ} (hp : ∀ k i, 0 ≤ p k i) (hrow : ∀ k, ∑' i, p k i = 1)
include hp hrow

omit hp in
private theorem summable_row (k : Fin K) : Summable (p k) := by
  by_contra h
  have := hrow k
  rw [tsum_eq_zero_of_not_summable h] at this
  exact zero_ne_one this

private theorem le_one (k : Fin K) (i : α) : p k i ≤ 1 := by
  rw [← hrow k]
  exact (summable_row hrow k).le_tsum i fun j _ => hp k j

private theorem sq_le_self (k : Fin K) (i : α) : p k i ^ 2 ≤ p k i := by
  nlinarith [hp k i, le_one hp hrow k i]

private theorem summable_sq_row (k : Fin K) : Summable fun i => p k i ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (sq_le_self hp hrow k) (summable_row hrow k)

private theorem summable_sum_sq : Summable fun i => ∑ k, p k i ^ 2 :=
  summable_sum fun k _ => summable_sq_row hp hrow k

omit hp in
private theorem summable_pool : Summable fun i => ∑ k, p k i :=
  summable_sum fun k _ => summable_row hrow k

omit hp in
private theorem sum_sum_eq : ∑' i, ∑ k, p k i = K := by
  rw [Summable.tsum_finsetSum fun k _ => summable_row hrow k]
  simp [hrow]

private theorem summable_pool_sq : Summable fun i => (∑ k, p k i) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
    ((summable_pool hrow).mul_left (K : ℝ))
  have h1 : ∑ k, p k i ≤ K := by
    calc ∑ k, p k i ≤ ∑ _k : Fin K, (1 : ℝ) := sum_le_sum fun k _ => le_one hp hrow k i
      _ = K := by simp
  rw [sq]
  exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun k _ => hp k i)

private theorem sumSq_eq : sumSq p = ∑' i, ∑ k, p k i ^ 2 :=
  (Summable.tsum_finsetSum fun k _ => summable_sq_row hp hrow k).symm

private theorem sum_sq_row_le (k : Fin K) : ∑' i, p k i ^ 2 ≤ 1 := by
  rw [← hrow k]
  exact Summable.tsum_le_tsum (sq_le_self hp hrow k) (summable_sq_row hp hrow k)
    (summable_row hrow k)

private theorem sumSq_le : sumSq p ≤ K := by
  calc sumSq p ≤ ∑ _k : Fin K, (1 : ℝ) := sum_le_sum fun k _ => sum_sq_row_le hp hrow k
    _ = K := by simp

private theorem sumSq_le_poolSq : sumSq p ≤ poolSq p := by
  rw [sumSq_eq hp hrow, poolSq]
  exact Summable.tsum_le_tsum (fun i => sum_sq_le_sq_sum_of_nonneg fun k _ => hp k i)
    (summable_sum_sq hp hrow) (summable_pool_sq hp hrow)

private theorem card_mul_sumSq_sub_poolSq :
    K * sumSq p - poolSq p = ∑' i, (K * ∑ k, p k i ^ 2 - (∑ k, p k i) ^ 2) := by
  rw [sumSq_eq hp hrow, poolSq, ← tsum_mul_left,
    ← Summable.tsum_sub ((summable_sum_sq hp hrow).mul_left _) (summable_pool_sq hp hrow)]

private theorem poolSq_le_card_mul_sumSq : poolSq p ≤ K * sumSq p := by
  have h := card_mul_sumSq_sub_poolSq hp hrow
  have : 0 ≤ ∑' i, (K * ∑ k, p k i ^ 2 - (∑ k, p k i) ^ 2) :=
    tsum_nonneg fun i => card_mul_sum_sq_sub_nonneg _
  linarith

-- `σ_i² - ∑_k p_{k,i}² ≤ Q - S` for every allele `i`.
private theorem sq_sub_le_poolSq_sub_sumSq (i : α) :
    (∑ k, p k i) ^ 2 - ∑ k, p k i ^ 2 ≤ poolSq p - sumSq p := by
  rw [sumSq_eq hp hrow, poolSq,
    ← Summable.tsum_sub (summable_pool_sq hp hrow) (summable_sum_sq hp hrow)]
  exact ((summable_pool_sq hp hrow).sub (summable_sum_sq hp hrow)).le_tsum i fun j _ =>
    sub_nonneg.2 (sum_sq_le_sq_sum_of_nonneg fun k _ => hp k j)

-- With allele `a` the most frequent, `Q ≤ σ_a K`.
private theorem poolSq_le {a : α} (hmax : ∀ i, ∑ k, p k i ≤ ∑ k, p k a) :
    poolSq p ≤ (∑ k, p k a) * K := by
  rw [← sum_sum_eq hrow, ← tsum_mul_left, poolSq]
  refine Summable.tsum_le_tsum (fun i => ?_) (summable_pool_sq hp hrow)
    ((summable_pool hrow).mul_left _)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hmax i) (sum_nonneg fun k _ => hp k i)

private theorem fst_nonneg (hK : K ≠ 0) : 0 ≤ fst p := by
  rw [fst_eq hK]
  have h1 := poolSq_le_card_mul_sumSq hp hrow
  have h2 := sumSq_le hp hrow
  have h3 : poolSq p ≤ (K : ℝ) ^ 2 := by
    have := sumSq_le_poolSq hp hrow
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  exact div_nonneg (by linarith) (by linarith)

private theorem fst_eq_zero_iff (hK : K ≠ 0) : fst p = 0 ↔ ∀ k l, p k = p l := by
  rw [fst_eq hK]
  have h1 := poolSq_le_card_mul_sumSq hp hrow
  have h2 := sumSq_le hp hrow
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have hnum : (K : ℝ) * sumSq p - poolSq p = 0 ↔ ∀ k l, p k = p l := by
    rw [card_mul_sumSq_sub_poolSq hp hrow, tsum_eq_zero_iff_of_nonneg
      (((summable_sum_sq hp hrow).mul_left _).sub (summable_pool_sq hp hrow))
      fun i => card_mul_sum_sq_sub_nonneg _]
    simp only [card_mul_sum_sq_sub_eq_zero_iff]
    exact ⟨fun h k l => funext fun i => h i k l, fun h i k l => congrFun (h k l) i⟩
  rw [div_eq_zero_iff, ← hnum]
  constructor
  · rintro (h | h)
    · exact h
    · nlinarith
  · exact Or.inl

-- In a fixed row, every other allele has frequency `0`.
private theorem eq_zero_of_eq_one {k : Fin K} {i j : α} (hi : p k i = 1) (hj : j ≠ i) :
    p k j = 0 := by
  classical
  have hsum := hrow k
  rw [(summable_row hrow k).tsum_eq_add_tsum_ite i, hi, add_eq_left] at hsum
  have h0 : ∀ n, 0 ≤ if n = i then (0 : ℝ) else p k n := fun n => by
    split_ifs
    · exact le_rfl
    · exact hp k n
  have hs : Summable fun n => if n = i then (0 : ℝ) else p k n :=
    Summable.of_nonneg_of_le h0 (fun n => by split_ifs <;> simp [hp k n]) (summable_row hrow k)
  have := (tsum_eq_zero_iff_of_nonneg hs h0).1 hsum j
  rwa [ite_eq_right hj] at this

-- A row has squared sum `1` exactly when it is fixed for some allele.
private theorem sum_sq_row_eq_one_iff (k : Fin K) :
    ∑' i, p k i ^ 2 = 1 ↔ ∃ i, p k i = 1 := by
  constructor
  · intro h
    have h0 : ∑' i, (p k i - p k i ^ 2) = 0 := by
      rw [Summable.tsum_sub (summable_row hrow k) (summable_sq_row hp hrow k), hrow k, h,
        sub_self]
    have hz := (tsum_eq_zero_iff_of_nonneg ((summable_row hrow k).sub (summable_sq_row hp hrow k))
      fun i => sub_nonneg.2 (sq_le_self hp hrow k i)).1 h0
    by_contra hne
    push Not at hne
    have hall : ∀ i, p k i = 0 := fun i => by
      have : p k i * (1 - p k i) = 0 := by linarith [hz i]
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd (by linarith) (hne i)
    have := hrow k
    simp [hall] at this
  · rintro ⟨i, hi⟩
    rw [tsum_eq_single i fun j hj => by rw [eq_zero_of_eq_one hp hrow hi hj]; ring, hi]
    ring

-- Each row has `∑_i p_{k,i}² ≤ p_{k,a}² + (1 - p_{k,a})²`.
private theorem tsum_sq_row_le (k : Fin K) (a : α) :
    ∑' i, p k i ^ 2 ≤ p k a ^ 2 + (1 - p k a) ^ 2 := by
  classical
  refine Summable.tsum_le_of_sum_le (summable_sq_row hp hrow k) fun s => ?_
  have hat : a ∉ s.erase a := Finset.notMem_erase a s
  have hsub : s ⊆ insert a (s.erase a) := fun i hi => by
    by_cases h : i = a
    · rw [h]
      exact Finset.mem_insert_self a _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, hi⟩)
  have h1 : ∑ i ∈ s, p k i ^ 2 ≤ ∑ i ∈ insert a (s.erase a), p k i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sq_nonneg _
  have h2 : ∑ i ∈ insert a (s.erase a), p k i ≤ 1 := by
    rw [← hrow k]
    exact (summable_row hrow k).sum_le_tsum _ fun i _ => hp k i
  rw [Finset.sum_insert hat] at h1 h2
  have h3 : ∑ i ∈ s.erase a, p k i ^ 2 ≤ (∑ i ∈ s.erase a, p k i) ^ 2 :=
    sum_sq_le_sq_sum_of_nonneg fun i _ => hp k i
  have h4 : 0 ≤ ∑ i ∈ s.erase a, p k i := sum_nonneg fun i _ => hp k i
  have h5 : (∑ i ∈ s.erase a, p k i) ^ 2 ≤ (1 - p k a) ^ 2 :=
    pow_le_pow_left₀ h4 (by linarith) 2
  linarith

private theorem poolSq_lt {a : α} (hmax : ∀ i, ∑ k, p k i ≤ ∑ k, p k a) (hK : K ≠ 0)
    (hσK : ∑ k, p k a < K) : poolSq p < (K : ℝ) ^ 2 := by
  have h := poolSq_le hp hrow hmax
  have hK0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  nlinarith

private theorem fst_le_one {a : α} (hmax : ∀ i, ∑ k, p k i ≤ ∑ k, p k a) (hK : K ≠ 0)
    (hσK : ∑ k, p k a < K) : fst p ≤ 1 := by
  have hX := poolSq_lt hp hrow hmax hK hσK
  have hS := sumSq_le hp hrow
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  rw [fst_eq hK, div_le_one (by linarith)]
  nlinarith

private theorem fst_eq_one_iff {a : α} (hmax : ∀ i, ∑ k, p k i ≤ ∑ k, p k a) (hK : K ≠ 0)
    {m : ℕ} (hmK : m < K) (hσ : ∑ k, p k a = m) :
    fst p = 1 ↔ (Finset.univ.filter fun k => p k a = 1).card = m ∧
      ∀ k, p k a ≠ 1 → ∃ i, i ≠ a ∧ p k i = 1 := by
  classical
  have hσK : ∑ k, p k a < K := by rw [hσ]; exact_mod_cast hmK
  have hX := poolSq_lt hp hrow hmax hK hσK
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  -- `F_ST = 1` exactly when every row is fixed for some allele.
  have hfix : fst p = 1 ↔ ∀ k, ∃ i, p k i = 1 := by
    rw [fst_eq hK, div_eq_one_iff_eq (by linarith)]
    have hS : (K : ℝ) * sumSq p - poolSq p = K ^ 2 - poolSq p ↔ sumSq p = K := by
      constructor
      · intro h
        have : (K : ℝ) * sumSq p = K * K := by linarith
        exact mul_left_cancel₀ hK0 this
      · intro h
        rw [h]
        ring
    rw [hS, sumSq]
    have hsumK : (K : ℝ) = ∑ _k : Fin K, (1 : ℝ) := by simp
    rw [hsumK, sum_eq_sum_iff_of_le fun k _ => sum_sq_row_le hp hrow k]
    simp only [Finset.mem_univ, true_implies, sum_sq_row_eq_one_iff hp hrow]
  rw [hfix]
  constructor
  · intro h
    -- Each frequency of `a` is `0` or `1`.
    have h01 : ∀ k, p k a = if p k a = 1 then 1 else 0 := fun k => by
      obtain ⟨i, hi⟩ := h k
      split_ifs with ha
      · exact ha
      · exact eq_zero_of_eq_one hp hrow hi fun hai => ha (hai ▸ hi)
    refine ⟨?_, fun k hk => ?_⟩
    · have : ∑ k, p k a = ((Finset.univ.filter fun k => p k a = 1).card : ℝ) := by
        rw [sum_congr rfl fun k _ => h01 k, sum_boole]
      exact_mod_cast this.symm.trans hσ
    · obtain ⟨i, hi⟩ := h k
      exact ⟨i, fun hia => hk (hia ▸ hi), hi⟩
  · rintro ⟨-, h⟩ k
    by_cases hk : p k a = 1
    · exact ⟨a, hk⟩
    · obtain ⟨i, -, hi⟩ := h k hk
      exact ⟨i, hi⟩

-- Case `0 < σ₁ < 1`: every frequency is at most `σ₁`, so each row has squared sum at most `T`.
private theorem fst_le_boundLeft {a : α} (hmax : ∀ i, ∑ k, p k i ≤ ∑ k, p k a) (hK : 2 ≤ K)
    (hσ0 : 0 < ∑ k, p k a) (hσ1 : ∑ k, p k a < 1) : fst p ≤ boundLeft K (∑ k, p k a) := by
  set σ := ∑ k, p k a with hσdef
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hσK : σ < K := by linarith
  have hX := poolSq_lt hp hrow hmax (by omega) hσK
  set T := σ ^ 2 * greedySq (1 / σ) with hTdef
  have hT1 : T ≤ 1 := sq_mul_greedySq_inv_le hσ0
  -- Each row has squared sum at most `T`.
  have hrowT : ∀ k, ∑' i, p k i ^ 2 ≤ T := by
    intro k
    have hx : ∀ i, p k i ∈ Set.Icc 0 σ := fun i =>
      ⟨hp k i, (single_le_sum (fun l _ => hp l i) (Finset.mem_univ k)).trans (hmax i)⟩
    have h := tsum_sq_le_greedySq hσ0 hx (summable_row hrow k)
    rwa [hrow k] at h
  have hST : sumSq p ≤ K * T := by
    calc sumSq p ≤ ∑ _k : Fin K, T := sum_le_sum fun k _ => hrowT k
      _ = K * T := by simp
  have hQS := sumSq_le_poolSq hp hrow
  rw [fst_eq (by omega), boundLeft, ← hTdef, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.2 hT1))
      (sub_nonneg.2 hQS),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K) (by linarith : (0 : ℝ) ≤ K - 1))
      (sub_nonneg.2 hST)]

-- Case `1 < σ₁ < K`: allele `a` contributes at most `⌊σ₁⌋ + {σ₁}²` to the squared sum, and the
-- other alleles at most `⌊K - σ₁⌋ + {K - σ₁}²`.
private theorem fst_le_boundRight {a : α} (hmax : ∀ i, ∑ k, p k i ≤ ∑ k, p k a) (hK : 2 ≤ K)
    (hσ1 : 1 < ∑ k, p k a) (hσK : ∑ k, p k a < K) : fst p ≤ boundRight K (∑ k, p k a) := by
  set σ := ∑ k, p k a with hσdef
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hX := poolSq_lt hp hrow hmax (by omega) hσK
  set S₁ := ∑ k, p k a ^ 2 with hS₁def
  have hQ : σ ^ 2 - S₁ ≤ poolSq p - sumSq p := sq_sub_le_poolSq_sub_sumSq hp hrow a
  have hS₁ : S₁ ≤ greedySq σ :=
    sum_sq_le_greedySq_one (x := fun k => p k a) (fun k _ => ⟨hp k a, le_one hp hrow k a⟩) rfl
      (by linarith)
  have hR1 : sumSq p - S₁ ≤ ∑ k, (1 - p k a) ^ 2 := by
    rw [sumSq, hS₁def, ← sum_sub_distrib]
    exact sum_le_sum fun k _ => by linarith [tsum_sq_row_le hp hrow k a]
  have hR2 : ∑ k, (1 - p k a) ^ 2 ≤ greedySq (K - σ) := by
    refine sum_sq_le_greedySq_one (x := fun k => 1 - p k a)
      (fun k _ => ⟨by linarith [le_one hp hrow k a], by linarith [hp k a]⟩) ?_ (by linarith)
    rw [sum_sub_distrib]
    simp [hσdef]
  have hD := boundRight_den_pos (by omega) (by linarith) hσK
  have hG1 := greedySq_eq σ
  have hG2 := greedySq_int_sub K σ
  push_cast at hG2
  set h := Int.fract σ * (1 - Int.fract σ) with hhdef
  have hh0 : 0 ≤ h := fract_mul_one_sub_nonneg σ
  -- `D - 2h = (K - σ)(K + σ - 1) - h ≥ 0`, as `K - σ ≥ 1 - {σ}`.
  have hD2h : 0 ≤ (K : ℝ) ^ 2 - greedySq (K - σ) - σ ^ 2 - 2 * h := by
    have hfl : (⌊σ⌋ : ℝ) + 1 ≤ K := by
      have : ⌊σ⌋ < (K : ℤ) := Int.floor_lt.2 (by exact_mod_cast hσK)
      exact_mod_cast this
    have hf := Int.floor_add_fract σ
    have hf0 := Int.fract_nonneg σ
    have hf1 := Int.fract_lt_one σ
    have hmul : (1 - Int.fract σ) * Int.fract σ ≤ (K - σ) * (K + σ - 1) :=
      mul_le_mul (by linarith) (by linarith) hf0 (by linarith)
    rw [hG2, hhdef]
    nlinarith
  rw [fst_eq (by omega), boundRight, div_le_div_iff₀ (by linarith) hD]
  rw [hG1] at hS₁ ⊢
  rw [hG2] at hR2 hD hD2h ⊢
  nlinarith [mul_nonneg (mul_nonneg hK0 (sub_nonneg.2 hS₁)) hD.le,
    mul_nonneg (mul_nonneg hK0 (sub_nonneg.2 (hR1.trans hR2))) hD2h,
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hK0) hh0) (sub_nonneg.2 hQ)]

-- For `K ≥ 1`, the most frequent allele has a positive total.
omit hp in
private theorem sum_pos_of_most_frequent {a : α} (hmax : ∀ i, ∑ k, p k i ≤ ∑ k, p k a)
    (hK : K ≠ 0) : 0 < ∑ k, p k a := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  by_contra hσ
  push Not at hσ
  have h : ∑' i, ∑ k, p k i ≤ 0 := tsum_nonpos fun i => (hmax i).trans hσ
  rw [sum_sum_eq hrow] at h
  linarith

private theorem fst_le_fstUpperBound {a : α} (hmax : ∀ i, ∑ k, p k i ≤ ∑ k, p k a)
    (hK : 2 ≤ K) (hσK : ∑ k, p k a < K) : fst p ≤ fstUpperBound K (∑ k, p k a) := by
  have hσ0 := sum_pos_of_most_frequent hrow hmax (by omega)
  rw [fstUpperBound_eq_if hK hσ0 hσK]
  by_cases hf : Int.fract (∑ k, p k a) = 0
  · have h1 := fstUpperBound_eq_if hK hσ0 hσK
    rw [fstUpperBound, ite_eq_left hf] at h1
    rw [← h1]
    exact fst_le_one hp hrow hmax (by omega) hσK
  · split_ifs with h1
    · have hlt : ∑ k, p k a < 1 := lt_of_le_of_ne h1 fun h1' => hf (by rw [h1']; simp)
      exact fst_le_boundLeft hp hrow hmax hK hσ0 hlt
    · exact fst_le_boundRight hp hrow hmax hK (not_le.1 h1) hσK

end Frequencies

/-- **Range of F_ST given the frequency of the most frequent allele.** Let $K \ge 2$, let the
alleles at a locus form a set, finite or infinite, and let $p_{k,i} \ge 0$ be the frequency of
allele $i$ in subpopulation $k$, with $\sum_i p_{k,i} = 1$ for every $k$. Let $a$ be an allele of
largest total $\sigma_1 = \sum_k p_{k,a}$, that is, $\sum_k p_{k,i} \le \sigma_1$ for every allele
$i$, so that $\sigma_1 = KM$ for the largest pooled frequency $M$. Let $F_{ST}$ be the fixation
index of the $K$ equally weighted subpopulations, read as $0$ when $H_T = 0$, and let $B_K$ be the
bound on $F_{ST}$ from the frequency of the most frequent allele.

Lower bound: $F_{ST} \ge 0$, with $F_{ST} = 0$ exactly when all $K$ subpopulations have the same
allele frequencies.

Upper bound: if $\sigma_1 < K$, then $F_{ST} \le B_K(\sigma_1)$, where $B_K(m) = 1$ for every
natural number $m$ and, with $J = \lceil 1/s \rceil$ and $\{s\} = s - \lfloor s \rfloor$,

$$
B_K(s) = \frac{(K-1)\,\big[1 - s(J-1)(2 - Js)\big]}{K - \big[1 - s(J-1)(2 - Js)\big]}
  \quad \text{for } 0 < s < 1,
$$

$$
B_K(s) = \frac{K(K-1) - s^2 + \lfloor s\rfloor - 2(K-1)\{s\} + (2K-1)\{s\}^2}
  {K(K-1) - s^2 - \lfloor s\rfloor + 2s - \{s\}^2}
  \quad \text{for } 1 < s < K \text{ not an integer}.
$$

The bound $B_K$ is continuous on $(0, K)$, and for $0 < s < K$, $B_K(s) = 1$ exactly when
$s \in \{1, \dots, K - 1\}$.

Equality at integers: if $\sigma_1 = m$ for an integer $1 \le m < K$, then $F_{ST} = 1$ exactly when
allele $a$ has frequency $1$ in exactly $m$ subpopulations and every subpopulation in which it does
not have frequency $1$ has frequency $1$ for some other allele.

The source's version: Alcala and Rosenberg state these results for a polymorphic locus, with
$\sigma_i < K$ for every allele $i$, and number the alleles from most to least frequent.

Source: N. Alcala and N. A. Rosenberg, *Mathematical constraints on $F_{ST}$: multiallelic markers
in arbitrarily many populations*, Phil. Trans. R. Soc. B 377 (2022) 20200414: Section 3(a) for the
lower bound; Equation (3.1) in Section 3(b), with Appendix A (Theorems A.1 and A.2), for the upper
bound; the remark after Equation (3.1) and Section 3(c)(ii) for the continuity of the bound and its
values $1$; and Theorem A.1 for the equality at integers. -/
theorem fst_bounds_of_most_frequent_allele {K : ℕ} (hK : 2 ≤ K) {α : Type*}
    {p : Fin K → α → ℝ} (hp : ∀ k i, 0 ≤ p k i) (hrow : ∀ k, ∑' i, p k i = 1) {a : α}
    (hmax : ∀ i, ∑ k, p k i ≤ ∑ k, p k a) :
    (0 ≤ fst p ∧ (fst p = 0 ↔ ∀ k l, p k = p l)) ∧
    (∑ k, p k a < K → fst p ≤ fstUpperBound K (∑ k, p k a)) ∧
    (∀ m : ℕ, fstUpperBound K m = 1) ∧
    (∀ s : ℝ, 0 < s → s < 1 → fstUpperBound K s =
      (K - 1) * (1 - s * (⌈1 / s⌉ - 1) * (2 - ⌈1 / s⌉ * s)) /
        (K - (1 - s * (⌈1 / s⌉ - 1) * (2 - ⌈1 / s⌉ * s)))) ∧
    (∀ s : ℝ, 1 < s → s < K → Int.fract s ≠ 0 → fstUpperBound K s =
      (K * (K - 1) - s ^ 2 + ⌊s⌋ - 2 * (K - 1) * Int.fract s + (2 * K - 1) * Int.fract s ^ 2) /
        (K * (K - 1) - s ^ 2 - ⌊s⌋ + 2 * s - Int.fract s ^ 2)) ∧
    ContinuousOn (fstUpperBound K) (Ioo 0 K) ∧
    (∀ s ∈ Ioo (0 : ℝ) K, fstUpperBound K s = 1 ↔ ∃ m : ℕ, 1 ≤ m ∧ m < K ∧ s = m) ∧
    (∀ m : ℕ, 1 ≤ m → m < K → ∑ k, p k a = m →
      (fst p = 1 ↔ (Finset.univ.filter fun k => p k a = 1).card = m ∧
        ∀ k, p k a ≠ 1 → ∃ i, i ≠ a ∧ p k i = 1)) := by
  have hK0 : K ≠ 0 := by omega
  refine ⟨⟨fst_nonneg hp hrow hK0, fst_eq_zero_iff hp hrow hK0⟩,
    fst_le_fstUpperBound hp hrow hmax hK, fun m => by simp [fstUpperBound],
    fun s hs hs1 => ?_, fun s hs1 hsK hf => ?_, continuousOn_fstUpperBound hK,
    fun s hs => fstUpperBound_eq_one_iff hK hs.1 hs.2,
    fun m _ hmK hσ => fst_eq_one_iff hp hrow hmax hK0 hmK hσ⟩
  · have hfs : Int.fract s = s := Int.fract_eq_self.2 ⟨hs.le, hs1⟩
    rw [fstUpperBound, ite_eq_right (by rw [hfs]; exact hs.ne'), ite_eq_left hs1]
  · rw [fstUpperBound, ite_eq_right hf, ite_eq_right (not_lt.2 hs1.le)]

end Domains.Biology.PopulationGenetics.FstMostFrequentAllele
