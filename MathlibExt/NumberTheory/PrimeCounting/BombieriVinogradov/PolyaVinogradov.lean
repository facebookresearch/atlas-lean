/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The Pólya–Vinogradov inequality for primitive characters

For a primitive character $\chi$ modulo $q \ge 2$, the Gauss sum expansion
$\chi(n)\,\tau(\bar\chi) = \sum_{b \bmod q} \bar\chi(b)\, e(bn/q)$ reduces a character sum
over an interval to geometric sums, each bounded by $2/|e(b/q) - 1| \le 1/\sin(\pi b/q)$.
Jordan's inequality and $|\tau(\bar\chi)| = \sqrt q$ then give the bound
$\sqrt q\,(1 + \log q)$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 23.
-/

@[expose] public section

open Finset

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

/-- Jordan's inequality in the form $2t(1-t) \le \sin(\pi t)$ for $0 \le t \le 1$. -/
private theorem two_mul_mul_one_sub_le_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    2 * t * (1 - t) ≤ Real.sin (Real.pi * t) := by
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 → 2 * s ≤ Real.sin (Real.pi * s) := by
    intro s hs0 hs1
    have := Real.mul_le_sin (x := Real.pi * s) (by positivity) (by nlinarith [Real.pi_pos])
    calc 2 * s = 2 / Real.pi * (Real.pi * s) := by field_simp
      _ ≤ _ := this
  rcases le_total t (1 / 2) with ht | ht
  · have := key t h0 ht
    nlinarith
  · have := key (1 - t) (by linarith) (by linarith)
    have hs : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [hs] at this
    nlinarith

/-- A geometric sum of a unimodular $z \ne 1$ over $(M, N]$ has norm at most $2/|z-1|$. -/
private theorem norm_geom_sum_Ioc_le {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (M N : ℕ) :
    ‖∑ n ∈ Ioc M N, z ^ n‖ ≤ 2 / ‖z - 1‖ := by
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  rcases le_or_gt M N with hMN | hMN
  · rw [le_div_iff₀ hpos, ← norm_mul, ← Finset.Ico_add_one_add_one_eq_Ioc,
      geom_sum_Ico_mul _ (by omega)]
    calc ‖z ^ (N + 1) - z ^ (M + 1)‖ ≤ ‖z ^ (N + 1)‖ + ‖z ^ (M + 1)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_pow, hz]; norm_num
  · rw [Finset.Ioc_eq_empty (by omega), sum_empty, norm_zero]
    positivity

section Fourier

variable {q : ℕ} [NeZero q]

/-- Lower bound $|e(b/q) - 1| \ge 4v(q-v)/q^2$, where $v$ is the least residue of $b$. -/
private theorem norm_stdAddChar_sub_one_ge (b : ZMod q) :
    4 * (b.val : ℝ) * (q - b.val) / (q : ℝ) ^ 2 ≤ ‖ZMod.stdAddChar b - 1‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hv : (b.val : ℝ) < q := by exact_mod_cast ZMod.val_lt b
  have hv0 : (0 : ℝ) ≤ b.val := by positivity
  set t : ℝ := b.val / q with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hq]; exact hv.le
  have he : ZMod.stdAddChar b = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ht]
    push_cast
    ring_nf
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs := two_mul_mul_one_sub_le_sin ht0 ht1
  have hsin : 0 ≤ Real.sin (Real.pi * t) := le_trans (by nlinarith) hs
  rw [show 2 * Real.pi * t / 2 = Real.pi * t by ring, norm_mul, Real.norm_of_nonneg hsin]
  calc 4 * (b.val : ℝ) * (q - b.val) / (q : ℝ) ^ 2 = 2 * (2 * t * (1 - t)) := by
        rw [ht]; field_simp; ring
    _ ≤ ‖(2 : ℝ)‖ * Real.sin (Real.pi * t) := by
        rw [Real.norm_two]; linarith


/-- $\sum_{b \ne 0} 2/|e(b/q) - 1| \le q(1 + \log q)$. -/
private theorem sum_bound (hq : 2 ≤ q) :
    ∑ b : ZMod q, (if b = 0 then (0 : ℝ) else 2 / ‖ZMod.stdAddChar b - 1‖) ≤
      q * (1 + Real.log q) := by
  set H : ℕ → ℝ := fun v => if v = 0 then 0 else (q / 2 : ℝ) * ((v : ℝ)⁻¹ + ((q : ℝ) - v)⁻¹)
    with hH
  have hterm : ∀ b : ZMod q,
      (if b = 0 then (0 : ℝ) else 2 / ‖ZMod.stdAddChar b - 1‖) ≤ H b.val := by
    intro b
    by_cases hb : b = 0
    · simp [hb, hH]
    have hv0 : b.val ≠ 0 := (ZMod.val_ne_zero b).mpr hb
    have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hv1 : (1 : ℝ) ≤ b.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv0
    have hvq : (b.val : ℝ) < q := by exact_mod_cast ZMod.val_lt b
    have hlow := norm_stdAddChar_sub_one_ge b
    have hpos : 0 < 4 * (b.val : ℝ) * (q - b.val) / (q : ℝ) ^ 2 := by
      apply div_pos _ (by positivity)
      have : (0 : ℝ) < q - b.val := by linarith
      positivity
    simp only [hb, ite_false, hH, hv0]
    calc 2 / ‖ZMod.stdAddChar b - 1‖ ≤ 2 / (4 * (b.val : ℝ) * (q - b.val) / (q : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) hpos hlow
      _ = (q / 2 : ℝ) * ((b.val : ℝ)⁻¹ + ((q : ℝ) - b.val)⁻¹) := by
          have : (q : ℝ) - b.val ≠ 0 := by linarith
          have : (b.val : ℝ) ≠ 0 := by linarith
          field_simp
          ring
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hsum : ∑ b : ZMod (n + 1), H b.val = ∑ v ∈ range (n + 1), H v :=
    Fin.sum_univ_eq_sum_range H (n + 1)
  have hrange : ∑ v ∈ range (n + 1), H v =
      ((n + 1 : ℕ) / 2 : ℝ) * (∑ v ∈ Ico 1 (n + 1), (v : ℝ)⁻¹ +
        ∑ v ∈ Ico 1 (n + 1), (((n + 1 : ℕ) : ℝ) - v)⁻¹) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), ← sum_add_distrib, mul_sum]
    simp only [hH, ite_true, zero_add]
    refine sum_congr rfl fun v hv => ?_
    have : v ≠ 0 := by simp at hv; omega
    simp [this]
  have hrefl : ∑ v ∈ Ico 1 (n + 1), (((n + 1 : ℕ) : ℝ) - v)⁻¹ =
      ∑ v ∈ Ico 1 (n + 1), (v : ℝ)⁻¹ := by
    have h1 : ∑ v ∈ Ico 1 (n + 1), (((n + 1 : ℕ) : ℝ) - v)⁻¹ =
        ∑ v ∈ Ico 1 (n + 1), (((n + 1 - v : ℕ) : ℝ))⁻¹ := by
      refine sum_congr rfl fun v hv => ?_
      simp only [mem_Ico] at hv
      rw [Nat.cast_sub hv.2.le]
    rw [h1, sum_Ico_reflect (fun j => ((j : ℕ) : ℝ)⁻¹) 1 (n := n + 1) (m := n + 1) (by omega),
      show n + 1 + 1 - (n + 1) = 1 by omega, show n + 1 + 1 - 1 = n + 1 by omega]
  have hharm : ∑ v ∈ Ico 1 (n + 1), (v : ℝ)⁻¹ = (harmonic n : ℝ) := by
    rw [harmonic_eq_sum_Icc, ← Finset.Ico_add_one_right_eq_Icc]
    push_cast
    rfl
  have hlog : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hn) (by push_cast; linarith)
  calc _ ≤ ∑ b : ZMod (n + 1), H b.val := sum_le_sum fun b _ => hterm b
    _ = ((n + 1 : ℕ) : ℝ) * (harmonic n : ℝ) := by
        rw [hsum, hrange, hrefl, hharm]; push_cast; ring
    _ ≤ ((n + 1 : ℕ) : ℝ) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) := by
        gcongr
        exact (harmonic_le_one_add_log n).trans (by linarith)

end Fourier

/-- **Pólya–Vinogradov inequality.** Let $q \ge 2$ and let $\chi$ be a primitive Dirichlet
character modulo $q$. For all natural numbers $M$ and $N$,
$$\Bigl|\sum_{M < n \le N} \chi(n)\Bigr| \le \sqrt{q}\,(1 + \log q).$$

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 23, display (1), which
states the bound as $\ll \sqrt{q} \log q$ with an unspecified constant; the explicit constant
$\sqrt{q}\,(1 + \log q)$ here comes from the same Gauss sum argument with Jordan's inequality. -/
theorem norm_sum_Ioc_le_of_isPrimitive {q : ℕ} (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M N, χ n‖ ≤ Real.sqrt q * (1 + Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have hq1 : q ≠ 1 := by omega
  set e : AddChar (ZMod q) ℂ := ZMod.stdAddChar with he
  set ψ := χ⁻¹ with hψdef
  have hψ : ψ.IsPrimitive := hχ.inv
  set τ := gaussSum ψ e with hτ
  have hτn : ‖τ‖ = Real.sqrt q := DirichletCharacter.norm_gaussSum_stdAddChar hψ
  have key : ∀ n : ℕ, χ n * τ = ∑ b : ZMod q, ψ b * e b ^ n := by
    intro n
    have h := gaussSum_mulShift_of_isPrimitive e hψ (n : ZMod q)
    rw [hψdef, inv_inv] at h
    rw [hτ, hψdef, ← h, gaussSum]
    refine sum_congr rfl fun b _ => ?_
    rw [AddChar.mulShift_apply, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  have hST : (∑ n ∈ Finset.Ioc M N, χ n) * τ =
      ∑ b : ZMod q, ψ b * ∑ n ∈ Finset.Ioc M N, e b ^ n := by
    rw [sum_mul]
    simp_rw [key, mul_sum]
    exact sum_comm
  have hbound : ‖(∑ n ∈ Finset.Ioc M N, χ n) * τ‖ ≤ q * (1 + Real.log q) := by
    rw [hST]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun b _ => ?_).trans (sum_bound hq))
    rw [norm_mul]
    by_cases hb : b = 0
    · simp [hb, DirichletCharacter.map_zero' _ hq1]
    simp only [hb, ↓reduceIte]
    have hnorm : ‖e b‖ = 1 := by simp [he, ZMod.stdAddChar_apply]
    have hne : e b ≠ 1 := by
      rw [← e.map_zero_eq_one, he]
      exact fun h => hb (ZMod.injective_stdAddChar h)
    calc ‖ψ b‖ * ‖∑ n ∈ Finset.Ioc M N, e b ^ n‖ ≤ 1 * (2 / ‖e b - 1‖) :=
          mul_le_mul (DirichletCharacter.norm_le_one _ _) (norm_geom_sum_Ioc_le hnorm hne M N)
            (norm_nonneg _) zero_le_one
      _ = 2 / ‖ZMod.stdAddChar b - 1‖ := by rw [one_mul, he]
  rw [norm_mul, hτn] at hbound
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < q))
  have hqs : (q : ℝ) = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
  have h2 : ‖∑ n ∈ Finset.Ioc M N, χ n‖ * Real.sqrt q ≤
      (Real.sqrt q * (1 + Real.log q)) * Real.sqrt q := by
    calc _ ≤ (q : ℝ) * (1 + Real.log q) := by linarith [hbound]
      _ = _ := by rw [mul_right_comm, ← hqs]
  exact le_of_mul_le_mul_right h2 hs

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
