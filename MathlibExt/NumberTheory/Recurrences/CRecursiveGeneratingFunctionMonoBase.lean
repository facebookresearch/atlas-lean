/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Term extraction from the generating function in larger bases

For a sequence of natural numbers, suppose its generating series converges at `c⁻ⁿ` and
its scaled floor gives `t n` modulo `c ^ n` for each `n ≥ m`, where `c ≥ 2` and `m ≥ 2`.
The same formula holds for each `n ≥ m` in any natural base `r ≥ c`, without a separate
convergence assumption at `r⁻ⁿ`. The representation itself supplies the growth bound
needed here, so the stronger sufficient conditions in the source's Theorem 2 are not assumed.

## References

* M. Prunescu and J. M. Shunia, *On Modular Representations of C-Recursive Integer Sequences*,
  Journal of Integer Sequences 28 (2025), Article 25.5.3, pp. 1–10, Corollary 3 (p. 4).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Prunescu/prunescu3.pdf
-/

public section

namespace MetaMathlibExt

private noncomputable def extractionTailTerm (t : ℕ → ℕ) (n : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  (t (i + (n + 1)) : ℝ) * q⁻¹ ^ (i + 1)

-- The scaled prefix obeys Horner's rule: each step multiplies by the radix and adds a digit.
private theorem scaled_prefix (t : ℕ → ℕ) (q : ℕ) (hq : (q : ℝ) ≠ 0) (n : ℕ) :
    ∃ a : ℕ, (q : ℝ) ^ n * (∑ k ∈ Finset.range (n + 1), (t k : ℝ) * (q : ℝ)⁻¹ ^ k) =
      ((q * a + t n : ℕ) : ℝ) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    have hlast : (q : ℝ) ^ (n + 1) * ((t (n + 1) : ℝ) * (q : ℝ)⁻¹ ^ (n + 1)) =
        (t (n + 1) : ℝ) := by
      rw [mul_left_comm, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one]
    refine ⟨q * a + t n, ?_⟩
    rw [Finset.sum_range_succ, mul_add, hlast, pow_succ', mul_assoc, ha]
    norm_cast

private theorem floor_tsum_mod_eq (t : ℕ → ℕ) (q n : ℕ) (hq : 0 < q)
    (hs : Summable (fun k : ℕ => (t k : ℝ) * (q : ℝ)⁻¹ ^ k)) :
    Nat.floor ((q : ℝ) ^ n * (∑' k : ℕ, (t k : ℝ) * (q : ℝ)⁻¹ ^ k)) % q =
      (t n + Nat.floor (∑' i : ℕ, extractionTailTerm t n q i)) % q := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨a, ha⟩ := scaled_prefix t q hqR.ne' n
  have htail (i : ℕ) :
      (q : ℝ) ^ n * ((t (i + (n + 1)) : ℝ) * (q : ℝ)⁻¹ ^ (i + (n + 1))) =
        extractionTailTerm t n q i := by
    have hsplit : (q : ℝ)⁻¹ ^ (i + (n + 1)) = ((q : ℝ) ^ n)⁻¹ * (q : ℝ)⁻¹ ^ (i + 1) := by
      rw [show i + (n + 1) = n + (i + 1) by omega, pow_add, inv_pow (q : ℝ) n]
    calc
      _ = ((q : ℝ) ^ n * ((q : ℝ) ^ n)⁻¹) * extractionTailTerm t n q i := by
        rw [hsplit, extractionTailTerm]
        ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hqR.ne'), one_mul]
  have hnonneg : 0 ≤ ∑' i : ℕ, extractionTailTerm t n q i :=
    tsum_nonneg fun i => by unfold extractionTailTerm; positivity
  rw [← hs.sum_add_tsum_nat_add (n + 1), mul_add, ha, ← tsum_mul_left]
  simp only [htail]
  rw [add_comm (((q * a + t n : ℕ)) : ℝ), Nat.floor_add_natCast hnonneg]
  rw [show Nat.floor (∑' i : ℕ, extractionTailTerm t n q i) + (q * a + t n) =
    (t n + Nat.floor (∑' i : ℕ, extractionTailTerm t n q i)) + q * a by ac_rfl]
  exact Nat.add_mul_mod_self_left ..

private theorem extractionTailTerm_lt_geometric
    (t : ℕ → ℕ) (c n : ℕ) (hc₀ : 0 < (c : ℝ)) (hq : 2 * (c : ℝ) ≤ (c : ℝ) ^ n)
    (hbound : ∀ j, n ≤ j → t j < c ^ j) (i : ℕ) :
    extractionTailTerm t n ((c : ℝ) ^ n) i < (c : ℝ) * (2 : ℝ)⁻¹ ^ i := by
  have hq₀ : 0 < (c : ℝ) ^ n := pow_pos hc₀ _
  have hratio : (c : ℝ) * ((c : ℝ) ^ n)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hq₀, le_inv_mul_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact hq
  have ht : (t (i + (n + 1)) : ℝ) < (c : ℝ) ^ (i + (n + 1)) := by
    exact_mod_cast hbound (i + (n + 1)) (by omega)
  calc
    extractionTailTerm t n ((c : ℝ) ^ n) i <
        (c : ℝ) ^ (i + (n + 1)) * (((c : ℝ) ^ n)⁻¹) ^ (i + 1) :=
      mul_lt_mul_of_pos_right ht (pow_pos (inv_pos.mpr hq₀) _)
    _ = (c : ℝ) * ((c : ℝ) * ((c : ℝ) ^ n)⁻¹) ^ i * ((c : ℝ) ^ n * ((c : ℝ) ^ n)⁻¹) := by
      rw [pow_add (c : ℝ) i, pow_succ (c : ℝ) n, pow_succ _ i, mul_pow]
      ring
    _ = (c : ℝ) * ((c : ℝ) * ((c : ℝ) ^ n)⁻¹) ^ i := by
      rw [mul_inv_cancel₀ hq₀.ne', mul_one]
    _ ≤ (c : ℝ) * (2 : ℝ)⁻¹ ^ i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) hc₀.le

/--
**Term extraction from the generating function persists in larger bases.** Let
$t_0, t_1, t_2, \dots$ be natural numbers and let $c$, $m$ and $r$ be natural numbers with
$c \ge 2$, $m \ge 2$ and $c \le r$. Suppose that for every $n \ge m$ the real series
$\sum_{k \ge 0} t_k \, (c^{-n})^k$ is summable and

$$t_n = \Bigl\lfloor c^{n^2} \sum_{k \ge 0} t_k \, (c^{-n})^k \Bigr\rfloor \bmod c^n.$$

Then for every $n \ge m$,

$$t_n = \Bigl\lfloor r^{n^2} \sum_{k \ge 0} t_k \, (r^{-n})^k \Bigr\rfloor \bmod r^n.$$

No summability at $r^{-n}$ is assumed: the hypothesis gives $t_n < c^n \le r^n$ for $n \ge m$,
which makes the series at $r^{-n}$ converge.

Source: M. Prunescu and J. M. Shunia, *On Modular Representations of C-Recursive Integer Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.3, Corollary 3.
-/
theorem generating_function_term_representation_mono_base
    (t : ℕ → ℕ) (c m r : ℕ)
    (hc : 2 ≤ c) (hm : 2 ≤ m) (hcr : c ≤ r)
    (hrep : ∀ n, m ≤ n →
      t n = Nat.floor ((c : ℝ) ^ (n ^ 2) *
        (∑' k : ℕ, (t k : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ k)) % c ^ n)
    (hconv : ∀ n, m ≤ n →
      Summable (fun k : ℕ => (t k : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ k))
    (n : ℕ) (hmn : m ≤ n) :
    t n = Nat.floor ((r : ℝ) ^ (n ^ 2) *
      (∑' k : ℕ, (t k : ℝ) * (((r : ℝ) ^ n)⁻¹) ^ k)) % r ^ n := by
  have hc₀ : 0 < c := by omega
  have hr₀ : 0 < r := hc₀.trans_le hcr
  have hbound (j : ℕ) (hj : m ≤ j) : t j < c ^ j :=
    hrep j hj ▸ Nat.mod_lt _ (pow_pos hc₀ _)
  have hpow : c ^ n ≤ r ^ n := pow_le_pow_left₀ (Nat.zero_le _) hcr _
  have hinv : ((r : ℝ) ^ n)⁻¹ ≤ ((c : ℝ) ^ n)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hpow)
  have hterm (k j : ℕ) : (t k : ℝ) * ((r : ℝ) ^ n)⁻¹ ^ j ≤
      (t k : ℝ) * ((c : ℝ) ^ n)⁻¹ ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv _) (Nat.cast_nonneg _)
  have hsumr : Summable (fun k : ℕ => (t k : ℝ) * (((r : ℝ) ^ n)⁻¹) ^ k) :=
    Summable.of_nonneg_of_le (fun k => by positivity) (fun k => hterm k k) (hconv n hmn)
  let tail (b : ℕ) := extractionTailTerm t n ((b : ℝ) ^ n)
  have hnonneg (b i : ℕ) : 0 ≤ tail b i := by
    unfold tail extractionTailTerm
    positivity
  have hformula (b : ℕ) (hb : 0 < b)
      (hs : Summable (fun k : ℕ => (t k : ℝ) * (((b : ℝ) ^ n)⁻¹) ^ k)) :
      Nat.floor ((b : ℝ) ^ (n ^ 2) *
        (∑' k : ℕ, (t k : ℝ) * (((b : ℝ) ^ n)⁻¹) ^ k)) % b ^ n =
      (t n + Nat.floor (∑' i : ℕ, tail b i)) % b ^ n := by
    rw [pow_two n, pow_mul]
    simpa only [Nat.cast_pow, tail] using
      floor_tsum_mod_eq t (b ^ n) n (pow_pos hb _) (by simpa only [Nat.cast_pow] using hs)
  -- First rule out a full wrap modulo `c ^ n`, not just a carry of one.
  have hdouble : 2 * c ≤ c ^ n := calc
    2 * c ≤ c ^ 2 := by rw [pow_two]; gcongr
    _ ≤ c ^ n := pow_le_pow_right₀ (by omega) (hm.trans hmn)
  have hgeom (i : ℕ) : tail c i < (c : ℝ) * (2 : ℝ)⁻¹ ^ i :=
    extractionTailTerm_lt_geometric t c n (Nat.cast_pos.mpr hc₀) (by exact_mod_cast hdouble)
      (fun j hj => hbound j (hmn.trans hj)) i
  have hgeo : Summable (fun i : ℕ => (c : ℝ) * (2 : ℝ)⁻¹ ^ i) := by
    simpa only [one_div] using summable_geometric_two.mul_left (c : ℝ)
  have hsumcTail : Summable (tail c) :=
    Summable.of_nonneg_of_le (hnonneg c) (fun i => (hgeom i).le) hgeo
  have hcTail : (∑' i : ℕ, tail c i) < ((c ^ n : ℕ) : ℝ) := calc
    _ < ∑' i : ℕ, (c : ℝ) * (2 : ℝ)⁻¹ ^ i :=
      Summable.tsum_lt_tsum (fun i => (hgeom i).le) (hgeom 0) hsumcTail hgeo
    _ = (c : ℝ) * 2 := by rw [tsum_mul_left, tsum_geometric_inv_two]
    _ ≤ ((c ^ n : ℕ) : ℝ) := by exact_mod_cast (mul_comm c 2).le.trans hdouble
  have hrep' := (hrep n hmn).trans (hformula c hc₀ (hconv n hmn))
  have hmod : t n + Nat.floor (∑' i : ℕ, tail c i) ≡ t n + 0 [MOD c ^ n] := by
    unfold Nat.ModEq
    rw [add_zero, Nat.mod_eq_of_lt (hbound n hmn)]
    exact hrep'.symm
  have hfFloor := Nat.ModEq.add_left_cancel' (t n) hmod
  have hfLt := (Nat.floor_lt (tsum_nonneg (hnonneg c))).mpr hcTail
  have hcNoCarry : (∑' i : ℕ, tail c i) < 1 := by
    apply Nat.floor_eq_zero.mp
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hfLt, Nat.zero_mod] using hfFloor
  -- After scaling, each term of the tail is nonincreasing in the base.
  have htail_le (i : ℕ) : tail r i ≤ tail c i := hterm (i + (n + 1)) (i + 1)
  have hsumrTail : Summable (tail r) :=
    Summable.of_nonneg_of_le (hnonneg r) htail_le hsumcTail
  have hrNoCarry := (hsumrTail.tsum_le_tsum htail_le hsumcTail).trans_lt hcNoCarry
  rw [hformula r hr₀ hsumr, Nat.floor_eq_zero.mpr hrNoCarry, add_zero,
    Nat.mod_eq_of_lt ((hbound n hmn).trans_le hpow)]

end MetaMathlibExt
