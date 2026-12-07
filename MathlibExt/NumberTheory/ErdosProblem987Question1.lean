/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős Problem 987, question 1

The exponential sums and their iterated extended-real limsup are defined here.
The frequency limsup is infinite for every sequence in `(0, 1)`. The proof combines
compactness of finite blocks with simultaneous Dirichlet approximation.

Source: J. Clunie, On a problem of Erdos, J. London Math. Soc. 42 (1967) 133-136,
https://doi.org/10.1112/jlms/s1-42.1.133; Erdos Problems #987,
https://www.erdosproblems.com/987; formal-conjectures erdos_987.parts.i,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/987.lean.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem987Question1Wanted

open Filter Topology

/-- The exponential sum `∑ j < n, exp (2π i k x j)`. -/
noncomputable def expSum (x : ℕ → ℝ) (k n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, Complex.exp (↑(2 * Real.pi * (k : ℝ) * x j) * Complex.I)

/-- `A k = limsup (n → ∞) ‖expSum x k n‖`, taken in `EReal`. -/
noncomputable def Aseq (x : ℕ → ℝ) (k : ℕ) : EReal :=
  Filter.limsup (fun n : ℕ => ((‖expSum x k n‖ : ℝ) : EReal)) Filter.atTop

/-- For every sequence `x` with all terms in the open interval `(0, 1)`, `limsup (k → ∞) Aseq x k =
⊤`. -/
def conjecture : Prop :=
  ∀ x : ℕ → ℝ, (∀ j, 0 < x j ∧ x j < 1) →
    Filter.limsup (Aseq x) Filter.atTop = (⊤ : EReal)

private lemma finite_alignment (m K : ℕ) (y : Fin m → ℝ) :
    ∃ k : ℕ, K ≤ k ∧ (m : ℝ) / 2 ≤
      ‖∑ i : Fin m, Complex.exp (↑(2 * Real.pi * (k : ℝ) * y i) * Complex.I)‖ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi + 1)
  have hNp : 0 < (N : ℝ) := by linarith [Real.pi_pos]
  have hNpos : 0 < N := Nat.cast_pos.mp hNp
  obtain ⟨a, q, hq, _, ha⟩ :=
    Real.exists_pi_nat_abs_mul_sub_lt (fun i => ((K + 1 : ℕ) : ℝ) * y i) hNpos
  refine ⟨q * (K + 1), by nlinarith, ?_⟩
  have hcos (i : Fin m) :
      (1 : ℝ) / 2 ≤ Real.cos (2 * Real.pi * (↑(q * (K + 1)) : ℝ) * y i) := by
    let t : ℝ := 2 * Real.pi * ((q : ℝ) * ((K + 1 : ℕ) : ℝ) * y i - a i)
    have ht : |t| < 1 := by
      have hmul := mul_lt_mul_of_pos_left (ha i) (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)
      have hdiv : 2 * Real.pi * (1 / (N : ℝ)) < 1 := by
        rw [mul_one_div, div_lt_one hNp]
        linarith
      dsimp only [t]
      rw [abs_mul, abs_of_pos (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)]
      simpa only [mul_assoc] using hmul.trans hdiv
    have heq : Real.cos t =
        Real.cos (2 * Real.pi * (↑(q * (K + 1)) : ℝ) * y i) := by
      have ht_eq : t = 2 * Real.pi * (↑(q * (K + 1)) : ℝ) * y i -
          (a i : ℝ) * (2 * Real.pi) := by
        dsimp [t]
        push_cast
        ring
      rw [ht_eq]
      exact Real.cos_sub_int_mul_two_pi _ _
    have hsq : t ^ 2 ≤ 1 := by
      nlinarith [mul_self_le_mul_self (abs_nonneg t) ht.le, sq_abs t]
    rw [← heq]
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  calc
    (m : ℝ) / 2 = ∑ _i : Fin m, (1 : ℝ) / 2 := by simp [div_eq_mul_inv]
    _ ≤ ∑ i : Fin m, Real.cos (2 * Real.pi * (↑(q * (K + 1)) : ℝ) * y i) :=
      Finset.sum_le_sum fun i _ => hcos i
    _ = (∑ i : Fin m, Complex.exp
        (↑(2 * Real.pi * (↑(q * (K + 1)) : ℝ) * y i) * Complex.I)).re := by
      simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re]
    _ ≤ _ := Complex.re_le_norm _

private lemma block_bound (x : ℕ → ℝ) (hx : ∀ j, 0 < x j ∧ x j < 1)
    (K m : ℕ) (M : ℝ) (hK : ∀ k, K ≤ k → Aseq x k < (M : EReal)) :
    ∃ y : Fin m → ℝ, ∀ k, K ≤ k →
      ‖∑ i : Fin m, Complex.exp (↑(2 * Real.pi * (k : ℝ) * y i) * Complex.I)‖ ≤ 2 * M := by
  let b (n : ℕ) (i : Fin m) : ℝ := x (n + i)
  have hc : IsCompact {z : Fin m → ℝ | ∀ i, z i ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨y, _, φ, hφ, hy⟩ := hc.tendsto_subseq (x := b)
    (fun n i => ⟨(hx (n + i)).1.le, (hx (n + i)).2.le⟩)
  refine ⟨y, fun k hk => ?_⟩
  have hcont : Continuous (fun z : Fin m → ℝ =>
      ‖∑ i : Fin m, Complex.exp (↑(2 * Real.pi * (k : ℝ) * z i) * Complex.I)‖) := by
    fun_prop
  have hlim := hcont.continuousAt.tendsto.comp hy
  have hs : ∀ᶠ n in atTop, ‖expSum x k n‖ < M := by
    simpa only [EReal.coe_lt_coe_iff] using
      (eventually_lt_of_limsup_lt (hK k hk))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  have hb : ∀ᶠ n in atTop,
      ‖∑ i : Fin m, Complex.exp (↑(2 * Real.pi * (k : ℝ) * b n i) * Complex.I)‖ ≤ 2 * M := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have heq : (∑ i : Fin m, Complex.exp (↑(2 * Real.pi * (k : ℝ) * b n i) * Complex.I)) =
        expSum x k (n + m) - expSum x k n := by
      dsimp only [b]
      rw [Fin.sum_univ_eq_sum_range
        (fun j => Complex.exp (↑(2 * Real.pi * (k : ℝ) * x (n + j)) * Complex.I))]
      simp only [expSum, Finset.sum_range_add]
      simp
    rw [heq]
    have h₁ := hN n hn
    have h₂ := hN (n + m) (hn.trans (Nat.le_add_right n m))
    exact (norm_sub_le _ _).trans (by linarith)
  exact le_of_tendsto hlim (hφ.tendsto_atTop.eventually hb)

/--
Resolved true: Holds. Clunie (1967) proved A_k >> k^{1/2} for infinitely many k, for every
sequence in (0,1), so limsup_k A_k = inf; Tao gave an independent proof. Encoding (EReal limsup
over n of |sum_{j<n} e(k x_j)|, then limsup over k = top, with 0-indexing) matches. Upstream
FormalConjectures marks it solved with a Lean proof. This records external mathematics; no
external Lean proof was replayed or imported by this migration. Source: J. Clunie, On a problem
of Erdos, J. London Math. Soc. 42 (1967) 133-136, https://doi.org/10.1112/jlms/s1-42.1.133;
Erdos Problems #987, https://www.erdosproblems.com/987; formal-conjectures erdos_987.parts.i,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/987.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem987Question1`.
-/
public theorem conjecture_holds : conjecture
    := by
  intro x hx
  by_contra h
  obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hM)
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * M)
  obtain ⟨y, hy⟩ := block_bound x hx K m M hK
  obtain ⟨k, hk, hlarge⟩ := finite_alignment m K y
  have hsmall := hy k hk
  linarith

end MathlibExt.NumberTheory.ErdosProblem987Question1Wanted
