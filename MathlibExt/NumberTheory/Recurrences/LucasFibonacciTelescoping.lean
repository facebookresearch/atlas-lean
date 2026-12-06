/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoping relations and sums of Lucas and Fibonacci numbers

The Lucas number at an odd index, divided by the corresponding Fibonacci square plus one,
is a difference of neighboring even-index ratios. Clearing factors gives a reciprocal form.
For natural `n`, summing both differences from `1` to `n` gives
closed forms; in the first, the even-index remainder tends to zero, giving an infinite sum.
Proposition 4 prints “integer”; the finite sums here use the nonnegative upper limits of
ordinary finite summation, not signed sums for reversed limits.

## References

* Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of Integer Sequences
  27 (2024), Article 24.6.2, pp. 1–57. Proposition 3, equations (52)–(53) (p. 16), and
  Proposition 4 (p. 17). https://cs.uwaterloo.ca/journals/JIS/VOL27/Adegoke/adegoke12.pdf
-/

namespace MetaMathlibExt

/-- **Two telescoping relations between Lucas and Fibonacci numbers.** Let $F_m$ be the Fibonacci
numbers extended to all integers $m$ ($F_0 = 0$, $F_1 = 1$, $F_{m+2} = F_{m+1} + F_m$) and
$L_m = F_{m-1} + F_{m+1}$ the Lucas numbers. Then for every integer $k$,
$$\frac{L_{2k+1}}{F_{2k+1}^2 + 1} = \frac{L_{2k}}{F_{2k}^2 + 1} - \frac{L_{2k+2}}{F_{2k+2}^2 + 1}$$
and
$$\frac{L_{2k+1}}{L_{2k} L_{2k+2}} \cdot \frac{(F_{2k}^2 + 1)(F_{2k+2}^2 + 1)}{F_{2k+1}^2 + 1}
= \frac{F_{2k+2}^2 + 1}{L_{2k+2}} - \frac{F_{2k}^2 + 1}{L_{2k}}.$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 3
(`jis-2024-24.6.2-prop-3`). -/
public theorem lucas_div_fib_sq_add_one_telescoping
    (L : ℤ → ℝ) (hL : ∀ m : ℤ, L m = Int.fib (m - 1) + Int.fib (m + 1)) (k : ℤ) :
    L (2 * k + 1) / ((Int.fib (2 * k + 1) : ℝ) ^ 2 + 1) =
        L (2 * k) / ((Int.fib (2 * k) : ℝ) ^ 2 + 1) -
          L (2 * k + 2) / ((Int.fib (2 * k + 2) : ℝ) ^ 2 + 1) ∧
      L (2 * k + 1) / (L (2 * k) * L (2 * k + 2)) *
          (((Int.fib (2 * k) : ℝ) ^ 2 + 1) * ((Int.fib (2 * k + 2) : ℝ) ^ 2 + 1) /
            ((Int.fib (2 * k + 1) : ℝ) ^ 2 + 1)) =
        ((Int.fib (2 * k + 2) : ℝ) ^ 2 + 1) / L (2 * k + 2) -
          ((Int.fib (2 * k) : ℝ) ^ 2 + 1) / L (2 * k) := by
  let F (i : ℤ) : ℝ := Int.fib i
  set n := 2 * k with hn
  have he : Even n := ⟨k, by omega⟩
  have ho : Odd (n - 1) := ⟨k - 1, by omega⟩
  -- At even indices, Cassini factors the denominator into its two odd neighbors.
  have even_sq (i : ℤ) (hi : Even i) : F i ^ 2 + 1 = F (i - 1) * F (i + 1) := by
    have h := Int.fib_succ_mul_fib_pred_sub_fib_sq i
    rw [hi.natAbs.neg_one_pow] at h
    dsimp only [F]
    norm_cast
    linear_combination -h
  have next_sq : F (n + 2) ^ 2 + 1 = F (n + 1) * F (n + 3) := by
    simpa only [show n + 2 - 1 = n + 1 by omega, show n + 2 + 1 = n + 3 by omega]
      using even_sq (n + 2) (he.add even_two)
  -- Catalan's identity at distance two gives the remaining denominator.
  have odd_sq : F (n + 1) ^ 2 + 1 = F (n - 1) * F (n + 3) := by
    have h := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (n - 1) 2
    rw [ho.natAbs.neg_one_pow, Int.fib_two] at h
    dsimp only [F]
    norm_cast
    linear_combination (norm := ring1_nf) h
  have lucas_odd : L (n + 1) = F (n + 3) - F (n - 1) := by
    rw [hL]
    dsimp only [F]
    norm_cast
    linear_combination (norm := ring1_nf) -Int.fib_add_two (n - 1) - Int.fib_add_two (n + 1)
  have lucas_next : L (n + 2) = F (n + 1) + F (n + 3) := by
    rw [hL, show n + 2 - 1 = n + 1 by omega, show n + 2 + 1 = n + 3 by omega]
  have odd_pos (j : ℤ) : 0 < F (2 * j + 1) := by
    dsimp only [F]
    exact_mod_cast Int.fib_two_mul_add_one_pos (n := j)
  have ha : 0 < F (n - 1) := by
    simpa only [show 2 * (k - 1) + 1 = n - 1 by omega] using odd_pos (k - 1)
  have hb : 0 < F (n + 1) := odd_pos k
  have hc : 0 < F (n + 3) := by
    simpa only [show 2 * (k + 1) + 1 = n + 3 by omega] using odd_pos (k + 1)
  have lucas_even : L n = F (n - 1) + F (n + 1) := hL n
  rw [odd_sq, even_sq n he, next_sq, lucas_odd, lucas_even, lucas_next]
  constructor <;> field_simp <;> ring

open Filter Topology

private noncomputable def evenLucasRatio (k : ℕ) : ℝ :=
  (lucasNumber (2 * k) : ℝ) / ((Nat.fib (2 * k) : ℝ) ^ 2 + 1)

-- Restrict the signed-index telescoping identities to positive natural indices.
private lemma nat_lucas_fib_telescope (k : ℕ) (hk : 0 < k) :
    (lucasNumber (2 * k + 1) : ℝ) / ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1) =
        evenLucasRatio k - evenLucasRatio (k + 1) ∧
      (lucasNumber (2 * k + 1) : ℝ) /
          ((lucasNumber (2 * k) : ℝ) * (lucasNumber (2 * k + 2) : ℝ)) *
        (((Nat.fib (2 * k) : ℝ) ^ 2 + 1) * ((Nat.fib (2 * k + 2) : ℝ) ^ 2 + 1) /
          ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1)) =
        (evenLucasRatio (k + 1))⁻¹ - (evenLucasRatio k)⁻¹ := by
  let L (m : ℤ) : ℝ := (Int.fib (m - 1) : ℝ) + Int.fib (m + 1)
  have hL (m : ℕ) (hm : 0 < m) : L (m : ℤ) = (lucasNumber m : ℝ) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [lucasNumber_add_one_eq_fib_add_fib j]
    dsimp only [L]
    rw [show (↑j.succ : ℤ) - 1 = (j : ℤ) by omega,
      show (↑j.succ : ℤ) + 1 = (↑(j + 2) : ℤ) by omega]
    simp only [Int.fib_natCast, Int.cast_natCast]
    rw [Nat.cast_add]
  have h := lucas_div_fib_sq_add_one_telescoping L (fun _ => rfl) (k : ℤ)
  rw [show 2 * (k : ℤ) = (↑(2 * k) : ℤ) by push_cast; rfl,
      show (↑(2 * k) : ℤ) + 1 = (↑(2 * k + 1) : ℤ) by push_cast; rfl,
      show (↑(2 * k) : ℤ) + 2 = (↑(2 * k + 2) : ℤ) by push_cast; rfl] at h
  simpa only [hL _ (by omega : 0 < 2 * k), hL _ (by omega : 0 < 2 * k + 1),
    hL _ (by omega : 0 < 2 * k + 2), Int.fib_natCast, Int.cast_natCast, evenLucasRatio,
    inv_div, Nat.mul_add, Nat.mul_one] using h

private lemma evenLucasRatio_one : evenLucasRatio 1 = 3 / 2 := by
  norm_num [evenLucasRatio, lucasNumber_add_one_eq_fib_add_fib 1]

private lemma evenLucasRatio_tendsto_zero :
    Tendsto (fun n : ℕ => evenLucasRatio (n + 1)) atTop (𝓝 0) := by
  have hbound (k : ℕ) : k + 1 ≤ Nat.fib (2 * (k + 1)) := by
    rcases k with _ | _ | k
    · norm_num
    · norm_num
    · exact (show k + 1 + 1 + 1 ≤ 2 * (k + 1 + 1 + 1) by omega).trans
        (Nat.le_fib_self (by omega))
  have hpos (k : ℕ) : 0 < (Nat.fib (2 * (k + 1)) : ℝ) := by
    exact_mod_cast (Nat.succ_pos k).trans_le (hbound k)
  have hupper : Tendsto (fun k : ℕ => (3 : ℝ) / (↑(k + 1) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).comp (tendsto_add_atTop_nat 1)
  refine tendsto_const_nhds.squeeze hupper (fun k => by unfold evenLucasRatio; positivity) ?_
  intro k
  let m := 2 * (k + 1)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hF : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
    simpa only [Nat.sub_add_cancel hm, show m - 1 + 2 = m + 1 by omega] using
      (Nat.fib_add_two (n := m - 1))
  have hL : lucasNumber m ≤ 3 * Nat.fib m := by
    have h := lucasNumber_add_one_eq_fib_add_fib (m - 1)
    rw [Nat.sub_add_cancel hm, show m - 1 + 2 = m + 1 by omega, hF] at h
    have hmono := Nat.fib_mono (Nat.sub_le m 1)
    omega
  have hmpos : 0 < (Nat.fib m : ℝ) := hpos k
  have hk : (↑(k + 1) : ℝ) ≤ (Nat.fib m : ℝ) := by exact_mod_cast hbound k
  calc
    evenLucasRatio (k + 1) ≤ 3 * (Nat.fib m : ℝ) / ((Nat.fib m : ℝ) ^ 2 + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hL) (by positivity)
    _ ≤ 3 / (Nat.fib m : ℝ) := by
      apply (div_le_div_iff₀ (by positivity) hmpos).2
      ring_nf
      linarith
    _ ≤ 3 / (↑(k + 1) : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hk

/-- **Telescoping sums of Lucas numbers over Fibonacci squares plus one.** Let $F_m$ denote the
Fibonacci numbers and $L_m$ the Lucas numbers ($L_0 = 2$, $L_1 = 1$, $L_{m+2} = L_{m+1} + L_m$).
For every natural number $n$,
$$\sum_{k=1}^{n} \frac{L_{2k+1}}{F_{2k+1}^2 + 1} = \frac{3}{2} - \frac{L_{2n+2}}{F_{2n+2}^2 + 1}$$
and
$$\sum_{k=1}^{n} \frac{L_{2k+1}}{L_{2k} L_{2k+2}} \cdot
\frac{(F_{2k}^2 + 1)(F_{2k+2}^2 + 1)}{F_{2k+1}^2 + 1} =
\frac{F_{2n+2}^2 + 1}{L_{2n+2}} - \frac{2}{3},$$
and the real series $\sum_{k \ge 1} L_{2k+1} / (F_{2k+1}^2 + 1)$ has sum $3/2$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 4
(`jis-2024-24.6.2-prop-4`). -/
public theorem sum_lucas_div_fib_sq_add_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
          (lucasNumber (2 * k + 1) : ℝ) / ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1) =
        3 / 2 - (lucasNumber (2 * (n + 1)) : ℝ) / ((Nat.fib (2 * (n + 1)) : ℝ) ^ 2 + 1) ∧
      ∑ k ∈ Finset.Icc 1 n,
          (lucasNumber (2 * k + 1) : ℝ) /
              ((lucasNumber (2 * k) : ℝ) * (lucasNumber (2 * k + 2) : ℝ)) *
            (((Nat.fib (2 * k) : ℝ) ^ 2 + 1) * ((Nat.fib (2 * k + 2) : ℝ) ^ 2 + 1) /
              ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1)) =
        ((Nat.fib (2 * (n + 1)) : ℝ) ^ 2 + 1) / (lucasNumber (2 * n + 2) : ℝ) - 2 / 3 ∧
      HasSum (fun k : ℕ => (lucasNumber (2 * (k + 1) + 1) : ℝ) /
        ((Nat.fib (2 * (k + 1) + 1) : ℝ) ^ 2 + 1)) (3 / 2) := by
  let f (k : ℕ) : ℝ :=
    (lucasNumber (2 * k + 1) : ℝ) / ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1)
  let g (k : ℕ) : ℝ :=
    (lucasNumber (2 * k + 1) : ℝ) /
        ((lucasNumber (2 * k) : ℝ) * (lucasNumber (2 * k + 2) : ℝ)) *
      (((Nat.fib (2 * k) : ℝ) ^ 2 + 1) * ((Nat.fib (2 * k + 2) : ℝ) ^ 2 + 1) /
        ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1))
  have hf (k : ℕ) : f (k + 1) = evenLucasRatio (k + 1) - evenLucasRatio (k + 1 + 1) :=
    (nat_lucas_fib_telescope (k + 1) (Nat.succ_pos k)).1
  have hg (k : ℕ) : g (k + 1) = (evenLucasRatio (k + 1 + 1))⁻¹ - (evenLucasRatio (k + 1))⁻¹ :=
    (nat_lucas_fib_telescope (k + 1) (Nat.succ_pos k)).2
  have hsum (N : ℕ) : ∑ k ∈ Finset.range N, f (k + 1) = 3 / 2 - evenLucasRatio (N + 1) := by
    simp_rw [hf]
    rw [Finset.sum_range_sub' (fun k => evenLucasRatio (k + 1)), evenLucasRatio_one]
  have hg_sum : ∑ k ∈ Finset.range n, g (k + 1) = (evenLucasRatio (n + 1))⁻¹ - 2 / 3 := by
    simp_rw [hg]
    rw [Finset.sum_range_sub (fun k => (evenLucasRatio (k + 1))⁻¹), evenLucasRatio_one]
    norm_num
  have shift (h : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 n, h k = ∑ k ∈ Finset.range n, h (k + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.range_eq_Ico]
    simpa only [zero_add] using (Finset.sum_Ico_add' h 0 n 1).symm
  refine ⟨?_, ?_, ?_⟩
  · simpa only [f, evenLucasRatio] using (shift f).trans (hsum n)
  · simpa only [g, evenLucasRatio, inv_div, Nat.mul_add, Nat.mul_one] using (shift g).trans hg_sum
  · refine (hasSum_iff_tendsto_nat_of_nonneg (f := fun k => f (k + 1))
      (fun k => by unfold f; positivity) _).2 ?_
    simp_rw [hsum]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (3 / 2 : ℝ))).sub
      evenLucasRatio_tendsto_zero

end MetaMathlibExt
