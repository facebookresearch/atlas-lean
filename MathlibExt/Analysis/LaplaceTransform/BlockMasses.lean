/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.LaplaceTransform.Basic
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Tactic.Linarith

/-! # Reading absolute Laplace convergence from unit-interval masses -/

public section

open Set MeasureTheory Filter Real

namespace LaplaceConvergent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma exp_compare {x y r : ℝ} (h : |x - y| ≤ 1) :
    exp (-r * x) ≤ exp |r| * exp (-r * y) := by
  rw [← exp_add, exp_le_exp]
  have hb : |(-r) * (x - y)| ≤ |r| := by
    rw [abs_mul, abs_neg]; simpa using mul_le_mul_of_nonneg_left h (abs_nonneg r)
  linarith [(abs_le.mp hb).2]

/-- **Absolute Laplace convergence from masses on unit intervals.** Let $f$ be locally integrable
on $[0,\infty)$ with values in a complex normed space. Put $M_n=\int_n^{n+1}\|f(t)\|\,dt$ for
$n=0,1,\ldots$. For every $s\in\mathbb C$, the Laplace integral converges absolutely at $s$ if
and only if $\sum_{n\ge0}e^{-n\operatorname{Re}s}M_n$ converges.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.5, Exercise 5.5.6, p. 224, asks for convergence under an eventual exponential bound.
The necessary and sufficient test by interval masses is derived here. -/
theorem iff_summable_block_masses {f : ℝ → E} (hf : LocallyIntegrableOn f (Ici 0)) (s : ℂ) :
    LaplaceConvergent f s ↔ Summable (fun n : ℕ => exp (-s.re * n) *
      ∫ t in Ioc (n : ℝ) (n + 1), ‖f t‖) := by
  let B (n : ℕ) := Ioc (n : ℝ) (n + 1)
  have hU : ⋃ n, B n = Ioi 0 := by
    have hub : ¬BddAbove (range (fun n : ℕ => (n : ℝ))) := by
      rintro ⟨u, hu⟩; obtain ⟨n, hn⟩ := exists_nat_gt u
      exact hn.not_ge (hu (mem_range_self n))
    simpa [B, Nat.bot_eq_zero] using iUnion_Ioc_map_succ_eq_Ioi
      (f := fun n : ℕ => (n : ℝ)) (by simp) hub
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    refine Ioc_disjoint_Ioc.mpr ?_
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact (min_le_left _ _).trans (h'.trans (le_max_right _ _))
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact (min_le_right _ _).trans (h'.trans (le_max_left _ _))
  let F (t : ℝ) := Complex.exp (-s * t) • f t
  have hnorm (t : ℝ) : ‖F t‖ = exp (-s.re * t) * ‖f t‖ := by
    simp only [F, norm_smul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  have hF : LocallyIntegrableOn F (Ici 0) :=
    hf.continuousOn_smul isClosed_Ici.isLocallyClosed (by fun_prop)
  have hon {g : ℝ → E} (h : LocallyIntegrableOn g (Ici 0)) (n : ℕ) : IntegrableOn g (B n) :=
    (h.integrableOn_compact_subset (Icc_subset_Ici_self.trans <| Ici_subset_Ici.mpr n.cast_nonneg)
      (isCompact_Icc (a := (n : ℝ)) (b := n + 1))).mono_set Ioc_subset_Icc_self
  let X (n : ℕ) := exp (-s.re * n) * ∫ t in B n, ‖f t‖
  let Y (n : ℕ) := ∫ t in B n, ‖F t‖
  have habs {n : ℕ} {t : ℝ} (ht : t ∈ B n) : |t - n| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]; linarith [ht.2]
  have h₁ (n : ℕ) : Y n ≤ exp |s.re| * X n := by
    unfold X Y; rw [← mul_assoc, ← integral_const_mul]
    apply setIntegral_mono_on (hon hF n).norm ((hon hf n).norm.const_mul _) measurableSet_Ioc
    intro t ht; rw [hnorm]
    exact mul_le_mul_of_nonneg_right (exp_compare (r := s.re) (habs ht)) (norm_nonneg _)
  have h₂ (n : ℕ) : X n ≤ exp |s.re| * Y n := by
    unfold X Y; rw [← integral_const_mul, ← integral_const_mul]
    apply setIntegral_mono_on ((hon hf n).norm.const_mul _) ((hon hF n).norm.const_mul _)
      measurableSet_Ioc
    intro t ht; rw [hnorm, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact exp_compare ((abs_sub_comm _ _).trans_le (habs ht))
  change IntegrableOn F (Ioi 0) ↔ Summable X
  rw [← hU]
  constructor
  · intro h
    have hY := (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hd h.norm).summable
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (exp_nonneg _) (integral_nonneg
      (fun _ => norm_nonneg _))) h₂ (hY.mul_left _)
  · intro h
    exact integrableOn_iUnion_of_summable_integral_norm (hon hF) (Summable.of_nonneg_of_le
      (fun n => integral_nonneg (fun _ => norm_nonneg _)) h₁ (h.mul_left _))

/-- **A whole half-plane of absolute Laplace convergence from growth of interval masses.**
Let $f$ be locally integrable on $[0,\infty)$ with values in a complex normed space and let
$M_n=\int_n^{n+1}\|f(t)\|\,dt$. For a real $a$, the Laplace integral converges absolutely at
every $s$ with $\operatorname{Re}s>a$ if and only if, for each $b>a$, one has $M_n\le e^{bn}$
for all sufficiently large $n$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.5, Exercise 5.5.6, p. 224, asks for convergence from a pointwise exponential bound.
The characterization by growth of the interval masses is derived here. -/
theorem halfPlane_iff_eventually_block_mass_le {f : ℝ → E} (hf : LocallyIntegrableOn f (Ici 0))
    (a : ℝ) : (∀ s : ℂ, a < s.re → LaplaceConvergent f s) ↔
      ∀ b : ℝ, a < b → ∀ᶠ n : ℕ in atTop, (∫ t in Ioc (n : ℝ) (n + 1), ‖f t‖) ≤ exp (b * n) := by
  let M (n : ℕ) := ∫ t in Ioc (n : ℝ) (n + 1), ‖f t‖
  have hM (n : ℕ) : 0 ≤ M n := integral_nonneg fun _ => norm_nonneg _
  constructor
  · intro h b hb
    have hsum : Summable fun n : ℕ => exp (-b * n) * M n :=
      (iff_summable_block_masses hf (b : ℂ)).mp (h b hb)
    filter_upwards [hsum.tendsto_atTop_zero.eventually_lt_const zero_lt_one] with n hn
    change M n ≤ exp (b * n)
    rw [neg_mul, exp_neg, ← div_eq_inv_mul, div_lt_one (exp_pos _)] at hn
    exact hn.le
  · intro h s hs
    obtain ⟨b, hab, hbs⟩ := exists_between hs
    apply (iff_summable_block_masses hf s).mpr
    apply Summable.of_norm_bounded_eventually
      (summable_exp_nat_mul_of_ge (sub_neg.mpr hbs) (fun n : ℕ => (le_rfl : (n : ℝ) ≤ n)))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h b hab] with n hn
    change ‖exp (-s.re * n) * M n‖ ≤ exp ((b - s.re) * n)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_nonneg _) (hM n))]
    calc
      _ ≤ exp (-s.re * n) * exp (b * n) := mul_le_mul_of_nonneg_left hn (exp_nonneg _)
      _ = _ := by rw [← exp_add]; congr 1; ring

end LaplaceConvergent
