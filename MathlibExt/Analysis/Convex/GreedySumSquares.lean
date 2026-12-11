/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.Analysis.Convex.GreedyMajorization
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Greedy bound on sums of squares

For `c > 0`, reals `x_i ∈ [0, c]` with sum `t` have `∑ x_i² ≤ c² g(t / c)`, where
`g(y) = ⌊y⌋ + {y}²` and `{y} = y - ⌊y⌋` is the fractional part. The right-hand side is the sum of
squares of `⌊t/c⌋` numbers equal to `c` and one number `c {t/c}`.

## Main results

* `Int.fract_mul_one_sub_fract_nonneg`, `Int.fract_intCast_sub_mul_one_sub_fract`: the product
  `{y} (1 - {y})` is nonnegative and takes the same value at `x` and at `m - x` for an integer `m`.
* `floor_add_fract_sq_eq_sub`, `floor_add_fract_sq_intCast_sub`: `⌊y⌋ + {y}² = y - {y} (1 - {y})`,
  and its value at `m - x`.
* `floor_add_fract_sq_le_self`, `floor_add_fract_sq_le_sq`, `floor_add_fract_sq_lt_sq`:
  `⌊y⌋ + {y}² ≤ y`, `⌊y⌋ + {y}² ≤ y²` for `y ≥ 0`, strictly for `y > 1`.
* `monotone_floor_add_fract_sq`, `continuous_floor_add_fract_sq`: `y ↦ ⌊y⌋ + {y}²` is monotone
  and continuous on `ℝ`.
* `Finset.sum_sq_le_sq_mul_floor_add_fract_sq`: the bound for finitely many reals.
* `tsum_sq_le_sq_mul_floor_add_fract_sq`: the bound for a summable family.

## Implementation notes

The finite bound is `ConvexOn.sum_le_mul_add_of_sum_eq`
(`MathlibExt/Analysis/Convex/GreedyMajorization.lean`) for `x ↦ x²`, with
`t = ⌊t/c⌋ c + c {t/c}`. The summable bound follows from it through the finite partial sums, since
`g` is monotone and each partial sum is at most `t`.
-/

@[expose] public section

open Finset

/-! ### The function `y ↦ ⌊y⌋ + {y}²` -/

/-- **Product of the fractional part and its complement.** For every real $y$, with
$\{y\} = y - \lfloor y \rfloor$ the fractional part, $0 \le \{y\}(1 - \{y\})$.

Source: derived here: $0 \le \{y\} < 1$. -/
theorem Int.fract_mul_one_sub_fract_nonneg (y : ℝ) : 0 ≤ Int.fract y * (1 - Int.fract y) :=
  mul_nonneg (Int.fract_nonneg y) (sub_nonneg.2 (Int.fract_lt_one y).le)

/-- **The fractional-part product at an integer minus a real.** For an integer $m$ and a real
$x$, with $\{y\} = y - \lfloor y \rfloor$ the fractional part,
$\{m - x\}(1 - \{m - x\}) = \{x\}(1 - \{x\})$.

Source: derived here: $\{m - x\}$ is $0$ when $\{x\} = 0$ and $1 - \{x\}$ otherwise, and
$u(1 - u)$ is unchanged by $u \mapsto 1 - u$. -/
theorem Int.fract_intCast_sub_mul_one_sub_fract (m : ℤ) (x : ℝ) :
    Int.fract ((m : ℝ) - x) * (1 - Int.fract ((m : ℝ) - x)) =
      Int.fract x * (1 - Int.fract x) := by
  rw [sub_eq_add_neg, Int.fract_intCast_add]
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.2 h, h]
  · rw [Int.fract_neg h]
    ring

/-- **The floor plus the squared fractional part as a difference.** For every real $y$, with
$\{y\} = y - \lfloor y \rfloor$ the fractional part,
$\lfloor y \rfloor + \{y\}^2 = y - \{y\}(1 - \{y\})$.

Source: derived here: $\lfloor y \rfloor = y - \{y\}$. -/
theorem floor_add_fract_sq_eq_sub (y : ℝ) :
    (⌊y⌋ : ℝ) + Int.fract y ^ 2 = y - Int.fract y * (1 - Int.fract y) := by
  linear_combination Int.floor_add_fract y

/-- **The floor plus the squared fractional part at an integer minus a real.** For an integer
$m$ and a real $x$, with $\{y\} = y - \lfloor y \rfloor$ the fractional part,
$\lfloor m - x \rfloor + \{m - x\}^2 = m - x - \{x\}(1 - \{x\})$.

Source: derived here: $\lfloor y \rfloor + \{y\}^2 = y - \{y\}(1 - \{y\})$ at $y = m - x$,
and $\{m - x\}(1 - \{m - x\}) = \{x\}(1 - \{x\})$. -/
theorem floor_add_fract_sq_intCast_sub (m : ℤ) (x : ℝ) :
    (⌊(m : ℝ) - x⌋ : ℝ) + Int.fract ((m : ℝ) - x) ^ 2 =
      m - x - Int.fract x * (1 - Int.fract x) := by
  rw [floor_add_fract_sq_eq_sub, Int.fract_intCast_sub_mul_one_sub_fract]

/-- **The floor plus the squared fractional part is at most the number.** For every real $y$,
with $\{y\} = y - \lfloor y \rfloor$ the fractional part, $\lfloor y \rfloor + \{y\}^2 \le y$.

Source: derived here: $\{y\}^2 \le \{y\}$, as $0 \le \{y\} < 1$. -/
theorem floor_add_fract_sq_le_self (y : ℝ) : (⌊y⌋ : ℝ) + Int.fract y ^ 2 ≤ y := by
  rw [floor_add_fract_sq_eq_sub]
  linarith [Int.fract_mul_one_sub_fract_nonneg y]

/-- **The floor plus the squared fractional part is below the square.** For a real $y > 1$,
with $\{y\} = y - \lfloor y \rfloor$ the fractional part, $\lfloor y \rfloor + \{y\}^2 < y^2$.

Source: derived here: with $n = \lfloor y \rfloor \ge 1$ and $f = \{y\}$,
$y^2 - (n + f^2) = n(n - 1) + 2nf$, which is positive unless $n = 1$ and $f = 0$, that is,
unless $y = 1$. -/
theorem floor_add_fract_sq_lt_sq {y : ℝ} (hy : 1 < y) : (⌊y⌋ : ℝ) + Int.fract y ^ 2 < y ^ 2 := by
  have h := Int.floor_add_fract y
  have hf0 := Int.fract_nonneg y
  have hfl : (1 : ℝ) ≤ ⌊y⌋ := by
    have : (1 : ℤ) ≤ ⌊y⌋ := Int.le_floor.2 (by exact_mod_cast hy.le)
    exact_mod_cast this
  generalize (⌊y⌋ : ℝ) = n at h hfl ⊢
  generalize Int.fract y = f at h hf0 ⊢
  subst h
  rcases eq_or_lt_of_le hfl with h1 | h1
  · subst h1
    nlinarith
  · nlinarith

/-- **The floor plus the squared fractional part is at most the square.** For a real $y \ge 0$,
with $\{y\} = y - \lfloor y \rfloor$ the fractional part,
$\lfloor y \rfloor + \{y\}^2 \le y^2$.

Source: derived here: both sides are equal for $0 \le y \le 1$, and the inequality is strict for
$y > 1$. -/
theorem floor_add_fract_sq_le_sq {y : ℝ} (hy : 0 ≤ y) : (⌊y⌋ : ℝ) + Int.fract y ^ 2 ≤ y ^ 2 := by
  rcases lt_or_ge 1 y with h1 | h1
  · exact (floor_add_fract_sq_lt_sq h1).le
  · rcases eq_or_lt_of_le h1 with h | h
    · subst h
      norm_num
    · have hfl : ⌊y⌋ = 0 := Int.floor_eq_iff.2 ⟨by simpa using hy, by simpa using h⟩
      have hfr : Int.fract y = y := Int.fract_eq_self.2 ⟨hy, h⟩
      simp [hfl, hfr]

/-- **Monotonicity of the floor plus the squared fractional part.** The function
$y \mapsto \lfloor y \rfloor + \{y\}^2$ on the reals, where $\{y\} = y - \lfloor y \rfloor$, is
monotone.

Source: derived here: on each interval $[n, n + 1)$ with $n$ an integer it is $n + (y - n)^2$,
which is increasing and less than $n + 1$. -/
theorem monotone_floor_add_fract_sq : Monotone fun y : ℝ => (⌊y⌋ : ℝ) + Int.fract y ^ 2 := by
  intro y y' h
  have hf0 := Int.fract_nonneg y
  have hf1 := Int.fract_lt_one y
  have hf0' := Int.fract_nonneg y'
  rcases eq_or_lt_of_le (Int.floor_mono h) with he | hl
  · have hf : Int.fract y ≤ Int.fract y' := by
      unfold Int.fract
      rw [he]
      linarith
    simp only [he]
    nlinarith
  · have h1 : (⌊y⌋ : ℝ) + 1 ≤ ⌊y'⌋ := by exact_mod_cast Int.add_one_le_iff.2 hl
    simp only
    nlinarith

/-- **Continuity of the floor plus the squared fractional part.** The function
$y \mapsto \lfloor y \rfloor + \{y\}^2$ on the reals, where $\{y\} = y - \lfloor y \rfloor$, is
continuous.

Source: derived here: it equals $y - \{y\}(1 - \{y\})$, and $y \mapsto \{y\}(1 - \{y\})$ is
continuous because $u \mapsto u(1 - u)$ is continuous on $[0, 1]$ and takes the same value at $0$
and at $1$. -/
theorem continuous_floor_add_fract_sq :
    Continuous fun y : ℝ => (⌊y⌋ : ℝ) + Int.fract y ^ 2 := by
  have hc : Continuous ((fun u : ℝ => u * (1 - u)) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (by fun_prop) (by norm_num)
  have h : (fun y : ℝ => (⌊y⌋ : ℝ) + Int.fract y ^ 2) =
      fun y => y - ((fun u : ℝ => u * (1 - u)) ∘ Int.fract) y :=
    funext floor_add_fract_sq_eq_sub
  rw [h]
  exact continuous_id.sub hc

/-! ### The greedy bounds -/

/-- **Greedy bound on a finite sum of squares.** Let $c > 0$, let $s$ be a finite set and let
$x_i \in [0, c]$ for $i \in s$, with sum $t = \sum_{i \in s} x_i$. Then

$$\sum_{i \in s} x_i^2 \le c^2 \big(\lfloor t/c \rfloor + \{t/c\}^2\big),$$

where $\{y\} = y - \lfloor y \rfloor$ is the fractional part.

Source: derived here: it is the bound `ConvexOn.sum_le_mul_add_of_sum_eq` for the convex function
$x \mapsto x^2$ on $[0, c]$, with $t = \lfloor t/c \rfloor c + c\{t/c\}$. -/
theorem Finset.sum_sq_le_sq_mul_floor_add_fract_sq {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    {c : ℝ} (hc : 0 < c) (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 c) :
    ∑ i ∈ s, x i ^ 2 ≤
      c ^ 2 * ((⌊(∑ i ∈ s, x i) / c⌋ : ℝ) + Int.fract ((∑ i ∈ s, x i) / c) ^ 2) := by
  set t := ∑ i ∈ s, x i with htdef
  have ht : 0 ≤ t := sum_nonneg fun i hi => (hx i hi).1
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
  have h := ConvexOn.sum_le_mul_add_of_sum_eq hconv (by simp) hx hr (by ring)
  calc ∑ i ∈ s, x i ^ 2 ≤ ⌊t / c⌋₊ * c ^ 2 + (t - ⌊t / c⌋₊ * c) ^ 2 := h
    _ = c ^ 2 * ((⌊t / c⌋ : ℝ) + Int.fract (t / c) ^ 2) := by
      rw [hq, Int.fract]
      field_simp

/-- **Greedy bound on a convergent sum of squares.** Let $c > 0$ and let $(x_i)$ be a summable
family of reals in $[0, c]$, with sum $t = \sum_i x_i$. Then

$$\sum_i x_i^2 \le c^2 \big(\lfloor t/c \rfloor + \{t/c\}^2\big),$$

where $\{y\} = y - \lfloor y \rfloor$ is the fractional part.

Source: derived here: every finite partial sum of the squares satisfies the finite bound with a
total at most $t$, and $y \mapsto \lfloor y \rfloor + \{y\}^2$ is monotone. -/
theorem tsum_sq_le_sq_mul_floor_add_fract_sq {ι : Type*} {x : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hx : ∀ i, x i ∈ Set.Icc 0 c) (hs : Summable x) :
    ∑' i, x i ^ 2 ≤ c ^ 2 * ((⌊(∑' i, x i) / c⌋ : ℝ) + Int.fract ((∑' i, x i) / c) ^ 2) := by
  have hsq : Summable fun i => x i ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => by nlinarith [(hx i).1, (hx i).2]) (hs.mul_left c)
  refine Summable.tsum_le_of_sum_le hsq fun s => ?_
  refine (Finset.sum_sq_le_sq_mul_floor_add_fract_sq hc fun i _ => hx i).trans ?_
  exact mul_le_mul_of_nonneg_left (monotone_floor_add_fract_sq (div_le_div_of_nonneg_right
    (hs.sum_le_tsum s fun i _ => (hx i).1) hc.le)) (sq_nonneg c)
