/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import MathlibExt.NumberTheory.WatsonCotangentDerivatives

/-!
# Singleton values of the cotangent ceiling sequence

`MetaMathlibExt.ceil_cot_singleton_iff` characterizes, for positive integers $r$ and
$m \ge 2$, when $m$ is the only positive integer whose cotangent ceiling is $r$.
The ceilings of $\cot(\pi/(2m))$ for integers $m \ge 1$ have increments of zero or one,
and each positive integer occurs once or twice. For the multiplicity bound, the mean
value theorem shows that the real-valued cotangent increases by more than one in
any two consecutive steps on this range.

## References

* Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29 (2026),
  Article 26.1.8, pp. 1–23, Lemma 9 (p. 13) and Lemma 11 (p. 14).
* The derivative computation uses `MetaMathlibExt.hasDerivAt_cot` from
  `MathlibExt.NumberTheory.WatsonCotangentDerivatives`.
-/

namespace MetaMathlibExt

open Real

/-- The chord of sine from zero to `π / 4`, evaluated at `π / (2 * x)`. -/
private theorem sqrt_two_div_le_sin {x : ℝ} (hx : 2 ≤ x) :
    √2 / x ≤ sin (π / (2 * x)) := by
  have hx₀ : 0 < x := by linarith
  have ht : 2 / x ≤ 1 := (div_le_one hx₀).2 hx
  have chord := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩
    (y := π / 4) ⟨by positivity, by linarith [pi_pos]⟩
    (sub_nonneg.mpr ht) (show 0 ≤ 2 / x by positivity) (sub_add_cancel _ _)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, sin_pi_div_four] at chord
  convert chord using 1 <;> ring_nf

/-- From the second index onwards the cotangents increase by at most one. -/
private theorem cot_step_bounds {x : ℝ} (hx : 2 ≤ x) :
    cot (π / (2 * (x + 1))) - cot (π / (2 * x)) ∈ Set.Icc 0 1 := by
  let a := π / (2 * x)
  let b := π / (2 * (x + 1))
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x + 1 := by positivity
  have hdiff : a - b = (π / 2) / (x * (x + 1)) := by
    dsimp [a, b]
    field_simp
    ring
  have hab : 0 ≤ a - b := hdiff ▸ by positivity
  have ha : a ≤ π := (div_le_iff₀ (by positivity : 0 < 2 * x)).2
    (le_mul_of_one_le_right pi_pos.le (by linarith))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsa : √2 / x ≤ sin a := sqrt_two_div_le_sin hx
  have hsb : √2 / (x + 1) ≤ sin b := sqrt_two_div_le_sin (by linarith)
  have hsa₀ : 0 < sin a := lt_of_lt_of_le (by positivity) hsa
  have hsb₀ : 0 < sin b := lt_of_lt_of_le (by positivity) hsb
  have hcot : cot b - cot a = sin (a - b) / (sin a * sin b) := by
    rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_sub]
    field_simp
  change cot b - cot a ∈ Set.Icc 0 1
  rw [hcot]
  refine ⟨div_nonneg (sin_nonneg_of_nonneg_of_le_pi hab (by linarith)) (by positivity), ?_⟩
  apply (div_le_one (mul_pos hsa₀ hsb₀)).2
  calc
    sin (a - b) ≤ a - b := sin_le hab
    _ = (π / 2) / (x * (x + 1)) := hdiff
    _ ≤ 2 / (x * (x + 1)) := by gcongr; linarith [pi_le_four]
    _ = √2 / x * (√2 / (x + 1)) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ sin a * sin b := mul_le_mul hsa hsb (by positivity) hsa₀.le

private theorem ceil_cot_step_bounds (n : ℕ) (hn : 1 ≤ n) :
    let g : ℕ → ℤ := fun m => ⌈Real.cot (Real.pi / (2 * m))⌉
    g n ≤ g (n + 1) ∧ g (n + 1) ≤ g n + 1 := by
  dsimp only
  rcases eq_or_lt_of_le hn with rfl | hn
  · norm_num [cot_eq_cos_div_sin, sin_pi_div_two, cos_pi_div_two,
      sin_pi_div_four, cos_pi_div_four]
  · obtain ⟨hlo, hhi⟩ := cot_step_bounds (x := n) (by exact_mod_cast hn)
    rw [Nat.cast_add, Nat.cast_one, ← Int.ceil_add_one]
    exact ⟨Int.ceil_mono (sub_nonneg.mp hlo), Int.ceil_mono (sub_le_iff_le_add'.mp hhi)⟩

set_option linter.unusedVariables false in
/-- **Values taken once by the ceiling of $\cot(\pi/(2m))$.** For $m \ge 1$ let
$g(m) = \lceil \cot(\pi/(2m)) \rceil$. Let $r \ge 1$ and $m \ge 2$ be integers. Then $m$ is the
only integer $m' \ge 1$ with $g(m') = r$ if and only if $g(m-1) = r - 1$, $g(m) = r$ and
$g(m+1) = r + 1$.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Lemma 11 (`jis-2026-26.1.8-lem-11`). -/
public theorem ceil_cot_singleton_iff (r m : ℕ) (hr : 1 ≤ r) (hm : 2 ≤ m) :
    let g : ℕ → ℤ := fun m => ⌈Real.cot (Real.pi / (2 * m))⌉
    {m' : ℕ | 1 ≤ m' ∧ g m' = r} = {m} ↔
      g (m - 1) = (r : ℤ) - 1 ∧ g m = r ∧ g (m + 1) = (r : ℤ) + 1 := by
  intro g
  have step (n : ℕ) (hn : 1 ≤ n) : g n ≤ g (n + 1) ∧ g (n + 1) ≤ g n + 1 :=
    ceil_cot_step_bounds n hn
  have mono : MonotoneOn g (Set.Ici 1) := monotoneOn_nat_Ici_of_le_succ fun n hn => (step n hn).1
  have hprev : 1 ≤ m - 1 := by omega
  rw [Set.eq_singleton_iff_unique_mem]
  constructor
  · rintro ⟨⟨_, hgm⟩, unique⟩
    have hp := step (m - 1) hprev
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hp
    have hs := step m (by omega)
    have hpne : g (m - 1) ≠ r := fun h => by
      have := unique (m - 1) ⟨hprev, h⟩
      omega
    have hsne : g (m + 1) ≠ r := fun h => by
      have := unique (m + 1) ⟨by omega, h⟩
      omega
    exact ⟨by omega, hgm, by omega⟩
  · rintro ⟨hp, hgm, hs⟩
    refine ⟨⟨by omega, hgm⟩, ?_⟩
    rintro n ⟨hn, heq⟩
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · have := mono hn hprev (show n ≤ m - 1 by omega)
      omega
    · rfl
    · have := mono (show 1 ≤ m + 1 by omega) hn (show m + 1 ≤ n by omega)
      omega

-- The derivative is greater than 1/2, so two steps of the cotangent span more than one.
private theorem cot_two_step_lt {x : ℝ} (hx : 1 ≤ x) :
    cot (π / (2 * x)) + 1 < cot (π / (2 * (x + 2))) := by
  let θ (y : ℝ) := π / (2 * y)
  let F (y : ℝ) := cot (θ y)
  let D (y : ℝ) := π / (2 * (y * sin (θ y)) ^ 2)
  have hsin (y : ℝ) (hy : 1 ≤ y) : 0 < sin (θ y) := by
    have hy₀ : 0 < y := by linarith
    apply sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity)
    exact (div_lt_iff₀ (by positivity)).mpr (lt_mul_of_one_lt_right pi_pos (by linarith))
  have hderiv (y : ℝ) (hy : 1 ≤ y) : HasDerivAt F (D y) y := by
    have hy₀ : 0 < y := by linarith
    have hs := (hsin y hy).ne'
    have hθ : HasDerivAt θ (-π / (2 * y ^ 2)) y := by
      convert (hasDerivAt_const y π).fun_div (hasDerivAt_const_mul (x := y) (2 : ℝ))
        (by positivity : (2 : ℝ) * y ≠ 0) using 1
      simp only [zero_mul, zero_sub]
      field_simp
    have hc := hasDerivAt_cot hs
    have hcot : -(1 + cot (θ y) ^ 2) = -1 / sin (θ y) ^ 2 := by
      rw [cot_eq_cos_div_sin]
      field_simp
      nlinarith [sin_sq_add_cos_sq (θ y)]
    rw [hcot] at hc
    have heq : (-1 / sin (θ y) ^ 2) * (-π / (2 * y ^ 2)) = D y := by
      dsimp only [D]
      field_simp
    rw [← heq]
    exact hc.comp y hθ
  have hbound (y : ℝ) (hy : 1 ≤ y) : 1 / 2 < D y := by
    have hy₀ : 0 < y := by linarith
    have hs := hsin y hy
    have ht : 0 < θ y := by dsimp [θ]; positivity
    have hprod : y * sin (θ y) ≤ π / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * y)).mp (sin_le ht.le)
      linarith only [h]
    have hsq : (y * sin (θ y)) ^ 2 ≤ (π / 2) ^ 2 := by gcongr
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [mul_pos pi_pos (sub_pos.mpr pi_lt_four)]
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope F D (show x < x + 2 by linarith)
    (fun y hy => (hderiv y (hx.trans hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hderiv y (hx.trans hy.1.le))
  have h := hbound c (hx.trans hc.1.le)
  rw [heq, show x + 2 - x = 2 by ring] at h
  change cot (π / (2 * x)) + 1 < F (x + 2)
  linarith only [h]

/-- **The ceiling of $\cot(\pi/(2m))$ rises in steps of $0$ or $1$.** For $m \ge 1$ let
$g(m) = \lceil \cot(\pi/(2m)) \rceil$. Then for every $m \ge 1$, $g(m) \le g(m+1)$ and
$g(m+1) - g(m) \in \{0, 1\}$; and for every integer $n \ge 1$, the number of $m \ge 1$ with
$g(m) = n$ is $1$ or $2$.

Source: Sela Fried, *Proofs of Ten Conjectures From the OEIS*, Journal of Integer Sequences 29
(2026), Article 26.1.8, Lemma 9 (`jis-2026-26.1.8-lem-9`). -/
public theorem ceil_cot_pi_div_two_mul_steps :
    let g : ℕ → ℤ := fun m => ⌈Real.cot (Real.pi / (2 * m))⌉
    (∀ m, 1 ≤ m → g m ≤ g (m + 1)) ∧ (∀ m, 1 ≤ m → g (m + 1) - g m ∈ ({0, 1} : Set ℤ)) ∧
      ∀ n : ℕ, 1 ≤ n → {m : ℕ | 1 ≤ m ∧ g m = n}.ncard ∈ ({1, 2} : Set ℕ) := by
  intro g
  have hstep (m : ℕ) (hm : 1 ≤ m) : g m ≤ g (m + 1) ∧ g (m + 1) ≤ g m + 1 :=
    ceil_cot_step_bounds m hm
  have hmono : MonotoneOn g (Set.Ici 1) :=
    monotoneOn_nat_Ici_of_le_succ fun m hm => (hstep m hm).1
  refine ⟨fun m hm => (hstep m hm).1, ?_, ?_⟩
  · intro m hm
    have := hstep m hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hgap (m : ℕ) (hm : 1 ≤ m) : g m < g (m + 2) := by
    have h := cot_two_step_lt (x := m) (by exact_mod_cast hm)
    apply Int.lt_ceil.mpr
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (Int.ceil_lt_add_one (cot (π / (2 * (m : ℝ))))).trans h
  have hg₁ : g 1 = 0 := by
    norm_num [g, cot_eq_cos_div_sin, cos_pi_div_two]
  have hlarge (k : ℕ) : (k : ℤ) ≤ g (2 * k + 1) := by
    induction k with
    | zero => simpa using hg₁.ge
    | succ k ih =>
      have h := hgap (2 * k + 1) (by omega)
      rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega] at h
      omega
  intro n hn
  have hex : ∃ m, 1 ≤ m ∧ (n : ℤ) ≤ g m := ⟨2 * n + 1, by omega, hlarge n⟩
  let k := Nat.find hex
  have hk : 1 ≤ k ∧ (n : ℤ) ≤ g k := Nat.find_spec hex
  have hk₁ : 1 < k := by
    by_contra! h
    have heq : k = 1 := le_antisymm h hk.1
    rw [heq, hg₁] at hk
    omega
  have hkprev : g (k - 1) < n := by
    by_contra! h
    exact (Nat.find_min hex (show k - 1 < k by omega)) ⟨by omega, h⟩
  have hgk : g k = n := by
    have h := (hstep (k - 1) (by omega)).2
    rw [Nat.sub_add_cancel hk.1] at h
    omega
  let S : Set ℕ := {m | 1 ≤ m ∧ g m = n}
  have hsub : S ⊆ {k, k + 1} := by
    intro m hm
    have hm' : 1 ≤ m ∧ g m = n := hm
    have hlo : k ≤ m := Nat.find_min' hex ⟨hm'.1, hm'.2.ge⟩
    have hhi : m < k + 2 := by
      by_contra! h
      have := hmono (show 1 ≤ k + 2 by omega) hm'.1 h
      have := hgap k hk.1
      omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hfin : ({k, k + 1} : Set ℕ).Finite := (Set.finite_singleton _).insert _
  have hlo : 0 < S.ncard := (Set.ncard_pos (hfin.subset hsub)).mpr ⟨k, hk.1, hgk⟩
  have hhi := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_pair (by omega : k ≠ k + 1)] at hhi
  change S.ncard ∈ ({1, 2} : Set ℕ)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end MetaMathlibExt
