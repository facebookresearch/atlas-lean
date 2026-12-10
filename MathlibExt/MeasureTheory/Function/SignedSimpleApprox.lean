/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Data.EReal.Inv
import MathlibExt.MeasureTheory.Function.SimpleFuncUniformApprox

/-!
# Real simple approximations of extended-real measurable functions

Approximate the magnitude from below by finite-valued simple functions and restore its sign.
We use the increasing rational approximations of the magnitude rather than a dyadic grid.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, §2E, 2.89, p. 65
(https://measure.axler.net/).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory.SimpleFunc

variable {α : Type*} [MeasurableSpace α] {f : α → EReal}

private lemma abs_eq_pos_or_neg (z : EReal) :
    z.abs = if 0 ≤ z then z.toENNReal else (-z).toENNReal := by
  induction z with
  | bot => simp
  | top => simp
  | coe x => by_cases hx : 0 ≤ x <;> simp [EReal.abs_def, hx, abs_of_nonneg, abs_of_neg,
      ← EReal.coe_neg, lt_of_not_ge]

private lemma measurable_abs (hf : Measurable f) : Measurable (fun x ↦ (f x).abs) := by
  simp_rw [abs_eq_pos_or_neg]
  exact hf.ereal_toENNReal.ite (measurableSet_le measurable_const hf) hf.neg.ereal_toENNReal

/-- **Signed rational simple approximation.** Let $f:X\to[-\infty,\infty]$ be measurable on a
measurable space, and take $n\ge0$. Enumerate the rationals by their natural-number codes,
with an invalid code read as zero. At $x$, let $q$ be the largest of zero and all nonnegative
rationals among the first $n$ codes that are at most $|f(x)|$. The real simple function takes
value $q$ if $f(x)\ge0$ and $-q$ otherwise.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2E, proof of 2.89, p.
65 (https://measure.axler.net/). The source uses a dyadic grid; the rational-enumeration
construction is derived here. -/
noncomputable def signedEapprox (hf : Measurable f) (n : ℕ) : SimpleFunc α ℝ := by
  classical
  let s := eapprox (fun x ↦ (f x).abs) n
  exact piecewise {x | 0 ≤ f x} (measurableSet_le measurable_const hf)
    (s.map ENNReal.toReal) (s.map fun b ↦ -b.toReal)

private lemma signedEapprox_apply (hf : Measurable f) (n : ℕ) (x : α) :
    signedEapprox hf n x = if 0 ≤ f x then (eapprox (fun y ↦ (f y).abs) n x).toReal
      else -(eapprox (fun y ↦ (f y).abs) n x).toReal := by
  classical
  by_cases hx : 0 ≤ f x <;> simp [signedEapprox, piecewise_apply, hx]

private lemma abs_signedEapprox (hf : Measurable f) (n : ℕ) (x : α) :
    |signedEapprox hf n x| = (eapprox (fun y ↦ (f y).abs) n x).toReal := by
  rw [signedEapprox_apply]; split <;> simp [abs_of_nonneg ENNReal.toReal_nonneg]

/-- **Increasing magnitudes bounded by the target.** Let $f:X\to[-\infty,\infty]$ be
measurable and let $s_n$ be its signed rational simple approximations. At every point $x$,
$|s_n(x)|$ is nondecreasing in $n$ and never exceeds $|f(x)|$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2E, 2.89(b), p. 65
(https://measure.axler.net/). The rational construction is derived here. -/
theorem signedEapprox_abs_mono_le (hf : Measurable f) (x : α) :
    Monotone (fun n ↦ |signedEapprox hf n x|) ∧
      ∀ n, ENNReal.ofReal |signedEapprox hf n x| ≤ (f x).abs := by
  simp_rw [abs_signedEapprox]
  constructor
  · intro n m h
    exact ENNReal.toReal_mono (eapprox_lt_top _ _ _).ne (monotone_eapprox _ h x)
  · intro n
    rw [ENNReal.ofReal_toReal (eapprox_lt_top _ _ _).ne, ← iSup_eapprox_apply (measurable_abs hf) x]
    exact le_iSup (fun m ↦ eapprox (fun y ↦ (f y).abs) m x) n

/-- **Pointwise convergence with both infinite values allowed.** For a measurable function
$f:X\to[-\infty,\infty]$, its real-valued signed rational simple approximations converge to
$f(x)$ in the extended real line at every $x\in X$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2E, 2.89(c), p. 65
(https://measure.axler.net/). The rational construction is derived here. -/
theorem tendsto_signedEapprox (hf : Measurable f) (x : α) :
    Tendsto (fun n ↦ (signedEapprox hf n x : EReal)) atTop (𝓝 (f x)) := by
  have h := continuous_coe_ennreal_ereal.continuousAt.tendsto.comp
    (tendsto_eapprox (measurable_abs hf) x)
  by_cases hx : 0 ≤ f x
  · simpa only [signedEapprox_apply, ite_eq_left hx,
      EReal.coe_ennreal_toReal (eapprox_lt_top _ _ _).ne,
      Function.comp_def, abs_eq_pos_or_neg (f x), EReal.coe_toENNReal hx] using h
  · have hnx : 0 ≤ -f x := by simpa using (le_of_not_ge hx)
    simpa only [signedEapprox_apply, ite_eq_right hx, EReal.coe_neg,
      EReal.coe_ennreal_toReal (eapprox_lt_top _ _ _).ne, Function.comp_def,
      abs_eq_pos_or_neg (f x), EReal.coe_toENNReal hnx, neg_neg] using h.neg

/-- **Uniform approximation on bounded parts of the domain.** Let $f:X\to[-\infty,\infty]$
be measurable. For any finite nonnegative bound $B$, the signed rational simple approximations
converge uniformly to the real values of $f$ on $\{x:|f(x)|\le B\}$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2E, 2.89(d), p. 65
(https://measure.axler.net/). The source treats a globally bounded function; the version on each
bounded part is derived here. -/
theorem tendstoUniformlyOn_signedEapprox (hf : Measurable f) (B : ℝ≥0) :
    TendstoUniformlyOn (fun n x ↦ signedEapprox hf n x) (fun x ↦ (f x).toReal) atTop
      {x | (f x).abs ≤ B} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := MathlibExt.MeasureTheory.Function.SimpleFuncUniformApprox.eapprox_sub_lt_of_le
    (measurable_abs hf) (B := (B : ℝ≥0∞)) (ε := ENNReal.ofReal ε) ENNReal.coe_ne_top
    (ENNReal.ofReal_pos.mpr hε).ne'
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  have hFin : (f x).abs ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hx
  have hnorm : (eapprox (fun y ↦ (f y).abs) n x) ≤ (f x).abs := by
    rw [← iSup_eapprox_apply (measurable_abs hf) x]
    exact le_iSup (fun m ↦ eapprox (fun y ↦ (f y).abs) m x) n
  have hle := ENNReal.toReal_mono hFin hnorm
  have herr := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hN n hn x hx)
  rw [ENNReal.toReal_ofReal hε.le, ENNReal.toReal_sub_of_le hnorm hFin] at herr
  have ht : f x ≠ ⊤ := fun h ↦ hFin (by simp [h])
  have hb : f x ≠ ⊥ := fun h ↦ hFin (by simp [h])
  have hreal : (f x).abs.toReal = |(f x).toReal| := by
    conv_lhs => rw [← EReal.coe_toReal ht hb]
    simp [EReal.abs_def]
  rw [hreal] at hle herr
  rw [Real.dist_eq, signedEapprox_apply]
  by_cases h : 0 ≤ f x
  · have h' := EReal.toReal_nonneg h
    simp only [ite_eq_left h, abs_of_nonneg h'] at *
    exact (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · have h' := EReal.toReal_nonpos (le_of_not_ge h)
    simp only [ite_eq_right h, abs_of_nonpos h'] at *
    exact (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- **Simple approximation of an extended-real function.** If $X$ is a measurable space and
$f:X\to[-\infty,\infty]$ is measurable, there are real-valued measurable simple functions
$s_n$ such that, at each $x$, the magnitudes $|s_n(x)|$ increase weakly, stay at most $|f(x)|$,
and $s_n(x)$ tends to $f(x)$ in the extended real line. If $|f|$ is bounded above by a finite
constant, the same sequence converges uniformly to the real values of $f$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2E, 2.89(a)–(d), p. 65
(https://measure.axler.net/). -/
theorem exists_signed_simple_approx (hf : Measurable f) :
    ∃ s : ℕ → SimpleFunc α ℝ,
      (∀ x, Monotone fun n ↦ |s n x|) ∧ (∀ n x, ENNReal.ofReal |s n x| ≤ (f x).abs) ∧
      (∀ x, Tendsto (fun n ↦ (s n x : EReal)) atTop (𝓝 (f x))) ∧
      ((∃ B : ℝ≥0, ∀ x, (f x).abs ≤ B) →
        TendstoUniformly (fun n x ↦ s n x) (fun x ↦ (f x).toReal) atTop) := by
  refine ⟨signedEapprox hf, fun x ↦ (signedEapprox_abs_mono_le hf x).1,
    fun n x ↦ (signedEapprox_abs_mono_le hf x).2 n, tendsto_signedEapprox hf, ?_⟩
  rintro ⟨B, hB⟩
  have hset : {x | (f x).abs ≤ B} = univ := eq_univ_of_forall hB
  simpa only [hset, tendstoUniformlyOn_univ] using tendstoUniformlyOn_signedEapprox hf B

end MeasureTheory.SimpleFunc
