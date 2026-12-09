/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Type of entire functions permuting the integers (Hayman–Lingham Problem 2.43)

W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Problem 2.43 (L. A. Rubel):
let `f` be a transcendental entire function which permutes the integers, i.e. gives an injective
mapping of the integers onto themselves; is `f` at least of order `1`, type `π`? The same question
is asked for functions permuting the positive integers, with the same conjectured answer.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import MathlibExt.Analysis.Complex.Wiman
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

namespace MathlibExt.Analysis.EntireIntegerPermutationTypeAMR22Problem2043Wanted

/-!
Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 2.43 (L. A. Rubel). UnsolvedMath record UM-02302043
(`AMR-022-2043`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Transcendental entire: `Differentiable ℂ f` (entire) and MathlibExt's `Complex.IsTranscendental f`
(not a polynomial). 'At least of order 1, type π' means order `> 1`, or order `1` and type `≥ π`;
with `M(r) = max_{|z|=r} |f(z)|` this is `limsup_{r → ∞} log M(r) / r ≥ π`. For entire `f` this is
equivalent to the statement that no bound `|f(z)| ≤ C e^{σ|z|}` with `σ < π` holds on all of `ℂ`,
which is what `IsAtLeastOrderOneTypePi` states for any `f : ℂ → ℂ`. 'Permutes the integers' is
`Set.BijOn f ℤ ℤ` for the integers inside `ℂ`, and likewise for the positive integers; one target
per question.
-/

/-- `f` is at least of order `1`, type `π`: no bound `‖f z‖ ≤ C exp (σ ‖z‖)` with `σ < π` holds on
all of `ℂ`. For entire `f`, equivalently, the exponential type `limsup_{r → ∞} log M(r) / r` of `f`
is at least `π` (order `> 1`, or order `1` and type `≥ π`). -/
def IsAtLeastOrderOneTypePi (f : ℂ → ℂ) : Prop :=
  ∀ σ : ℝ, σ < Real.pi → ∀ C : ℝ, ∃ z : ℂ, C * Real.exp (σ * ‖z‖) < ‖f z‖

/-- Rubel's question (Hayman–Lingham Problem 2.43), integers: every transcendental entire function
mapping the integers injectively onto themselves is at least of order `1`, type `π`. -/
def integerPermutationTypePi : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Complex.IsTranscendental f →
    Set.BijOn f (Set.range ((↑) : ℤ → ℂ)) (Set.range ((↑) : ℤ → ℂ)) → IsAtLeastOrderOneTypePi f

/-- Rubel's question (Hayman–Lingham Problem 2.43), positive integers: every transcendental entire
function mapping the positive integers injectively onto themselves is at least of order `1`,
type `π`. -/
def positiveIntegerPermutationTypePi : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Complex.IsTranscendental f →
    Set.BijOn f {z | ∃ n : ℕ, 0 < n ∧ z = n} {z | ∃ n : ℕ, 0 < n ∧ z = n} →
      IsAtLeastOrderOneTypePi f

namespace Linden

/-- Linden's function `z ↦ z + 4 cos (π (z - 2) / 3)`. -/
private noncomputable def f (z : ℂ) : ℂ := z + 4 * Complex.cos (↑Real.pi * (z - 2) / 3)

/-- The value of Linden's function at the integer `n`: `n` plus `4 cos (π (n - 2) / 3)`, which
is an integer depending only on `n` modulo `6`. -/
private def g (n : ℤ) : ℤ :=
  n + (if n % 6 = 0 then -2 else if n % 6 = 1 then 2 else if n % 6 = 2 then 4
    else if n % 6 = 3 then 2 else if n % 6 = 4 then -2 else -4)

private theorem differentiable : Differentiable ℂ f := by
  unfold f
  fun_prop

private theorem f_add_int_mul_six (z : ℂ) (q : ℤ) : f (z + 6 * q) = f z + 6 * q := by
  unfold f
  have h : (↑Real.pi * (z + 6 * ↑q - 2) / 3 : ℂ) =
      ↑Real.pi * (z - 2) / 3 + ↑q * (2 * ↑Real.pi) := by ring
  rw [h, Complex.cos_add_int_mul_two_pi]
  ring

private theorem f_zero : f 0 = -2 := by
  unfold f
  have h : (↑Real.pi * ((0 : ℂ) - 2) / 3 : ℂ) = ((Real.pi * ((0 : ℝ) - 2) / 3 : ℝ) : ℂ) := by
    push_cast; ring
  have hc : Real.cos (Real.pi * ((0 : ℝ) - 2) / 3) = -1 / 2 := by
    have : Real.pi * ((0 : ℝ) - 2) / 3 = -(Real.pi - Real.pi / 3) := by ring
    rw [this, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  rw [h, ← Complex.ofReal_cos, hc]; push_cast; ring

private theorem f_one : f 1 = 3 := by
  unfold f
  have h : (↑Real.pi * ((1 : ℂ) - 2) / 3 : ℂ) = ((Real.pi * ((1 : ℝ) - 2) / 3 : ℝ) : ℂ) := by
    push_cast; ring
  have hc : Real.cos (Real.pi * ((1 : ℝ) - 2) / 3) = 1 / 2 := by
    have : Real.pi * ((1 : ℝ) - 2) / 3 = -(Real.pi / 3) := by ring
    rw [this, Real.cos_neg, Real.cos_pi_div_three]
  rw [h, ← Complex.ofReal_cos, hc]; push_cast; ring

private theorem f_two : f 2 = 6 := by
  unfold f
  have h : (↑Real.pi * ((2 : ℂ) - 2) / 3 : ℂ) = ((Real.pi * ((2 : ℝ) - 2) / 3 : ℝ) : ℂ) := by
    push_cast; ring
  have hc : Real.cos (Real.pi * ((2 : ℝ) - 2) / 3) = 1 := by simp
  rw [h, ← Complex.ofReal_cos, hc]; push_cast; ring

private theorem f_three : f 3 = 5 := by
  unfold f
  have h : (↑Real.pi * ((3 : ℂ) - 2) / 3 : ℂ) = ((Real.pi * ((3 : ℝ) - 2) / 3 : ℝ) : ℂ) := by
    push_cast; ring
  have hc : Real.cos (Real.pi * ((3 : ℝ) - 2) / 3) = 1 / 2 := by
    have : Real.pi * ((3 : ℝ) - 2) / 3 = Real.pi / 3 := by ring
    rw [this, Real.cos_pi_div_three]
  rw [h, ← Complex.ofReal_cos, hc]; push_cast; ring

private theorem f_four : f 4 = 2 := by
  unfold f
  have h : (↑Real.pi * ((4 : ℂ) - 2) / 3 : ℂ) = ((Real.pi * ((4 : ℝ) - 2) / 3 : ℝ) : ℂ) := by
    push_cast; ring
  have hc : Real.cos (Real.pi * ((4 : ℝ) - 2) / 3) = -1 / 2 := by
    have : Real.pi * ((4 : ℝ) - 2) / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  rw [h, ← Complex.ofReal_cos, hc]; push_cast; ring

private theorem f_five : f 5 = 1 := by
  unfold f
  have h : (↑Real.pi * ((5 : ℂ) - 2) / 3 : ℂ) = ((Real.pi * ((5 : ℝ) - 2) / 3 : ℝ) : ℂ) := by
    push_cast; ring
  have hc : Real.cos (Real.pi * ((5 : ℝ) - 2) / 3) = -1 := by
    have : Real.pi * ((5 : ℝ) - 2) / 3 = Real.pi := by ring
    rw [this, Real.cos_pi]
  rw [h, ← Complex.ofReal_cos, hc]; push_cast; ring

private theorem f_small (r : ℤ) (h0 : 0 ≤ r) (h6 : r < 6) : f (r : ℂ) = ((g r : ℤ) : ℂ) := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [g, f_zero]
  · norm_num [g, f_one]
  · norm_num [g, f_two]
  · norm_num [g, f_three]
  · norm_num [g, f_four]
  · norm_num [g, f_five]

private theorem f_int (n : ℤ) : f (n : ℂ) = ((g n : ℤ) : ℂ) := by
  have hn : n = n % 6 + 6 * (n / 6) := by omega
  have hg : g n = g (n % 6) + 6 * (n / 6) := by
    simp only [g]
    rw [show n % 6 % 6 = n % 6 by omega]
    split_ifs <;> omega
  have hcast : ((n : ℤ) : ℂ) = ((n % 6 : ℤ) : ℂ) + 6 * ((n / 6 : ℤ) : ℂ) := by
    exact_mod_cast hn
  rw [hcast, f_add_int_mul_six, f_small _ (by omega) (by omega), hg]
  push_cast
  ring

private theorem f_nat (n : ℕ) : f (n : ℂ) = ((g (n : ℤ) : ℤ) : ℂ) := by
  simpa using f_int (n : ℤ)

private theorem g_injective : Function.Injective g := by
  intro a b h
  unfold g at h
  split_ifs at h <;> omega

private theorem g_surjective (t : ℤ) : ∃ n : ℤ, g n = t := by
  have hr : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
  rcases hr with h | h | h | h | h | h
  · exact ⟨t - 4, by unfold g; split_ifs <;> omega⟩
  · exact ⟨t + 4, by unfold g; split_ifs <;> omega⟩
  · exact ⟨t + 2, by unfold g; split_ifs <;> omega⟩
  · exact ⟨t - 2, by unfold g; split_ifs <;> omega⟩
  · exact ⟨t + 2, by unfold g; split_ifs <;> omega⟩
  · exact ⟨t - 2, by unfold g; split_ifs <;> omega⟩

private theorem g_pos (n : ℤ) (h : 1 ≤ n) : 1 ≤ g n := by
  unfold g
  split_ifs <;> omega

private theorem g_surjective_pos (t : ℤ) (ht : 1 ≤ t) : ∃ n : ℤ, 1 ≤ n ∧ g n = t := by
  have hr : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
  rcases hr with h | h | h | h | h | h
  · exact ⟨t - 4, by omega, by unfold g; split_ifs <;> omega⟩
  · exact ⟨t + 4, by omega, by unfold g; split_ifs <;> omega⟩
  · exact ⟨t + 2, by omega, by unfold g; split_ifs <;> omega⟩
  · exact ⟨t - 2, by omega, by unfold g; split_ifs <;> omega⟩
  · exact ⟨t + 2, by omega, by unfold g; split_ifs <;> omega⟩
  · exact ⟨t - 2, by omega, by unfold g; split_ifs <;> omega⟩

private theorem transcendental : Complex.IsTranscendental f := by
  rintro ⟨p, hp⟩
  have heval : ∀ w : ℂ, (p - Polynomial.X).eval w = f w - w := by
    intro w
    simp [hp w]
  have hper : ∀ (z : ℂ) (q : ℤ),
      (p - Polynomial.X).eval (z + 6 * q) = (p - Polynomial.X).eval z := by
    intro z q
    rw [heval, heval, f_add_int_mul_six]
    ring
  have hconst : p - Polynomial.X = Polynomial.C ((p - Polynomial.X).eval 2) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (2 : ℂ) + 6 * (k : ℂ)) ?_ ?_
    · intro a b hab
      have : (6 : ℂ) * (a : ℂ) = 6 * (b : ℂ) := by simpa using hab
      have h6 : (a : ℂ) = (b : ℂ) := mul_left_cancel₀ (by norm_num) this
      exact_mod_cast h6
    · intro k
      have := hper 2 (k : ℤ)
      simpa using this
  have h5 := congrArg (Polynomial.eval (5 : ℂ)) hconst
  rw [heval, Polynomial.eval_C, heval, f_five, f_two] at h5
  norm_num at h5

private theorem norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  have h : ∀ u : ℂ, ‖Complex.exp (u * Complex.I)‖ ≤ Real.exp ‖u‖ := by
    intro u
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (u * Complex.I).re = -u.im := by simp
    rw [this]
    exact (neg_le_abs _).trans (Complex.abs_im_le_norm u)
  have h1 := h w
  have h2 := h (-w)
  rw [norm_neg] at h2
  rw [Complex.cos, norm_div]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  have h3 := norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))
  have : 0 ≤ Real.exp ‖w‖ := (Real.exp_pos _).le
  rw [div_le_iff₀ (by norm_num)]
  linarith

private theorem f_bound (z : ℂ) : ‖f z‖ ≤ (1 + 4 * Real.exp 3) * Real.exp (2 * ‖z‖) := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hw : ‖(↑Real.pi * (z - 2) / 3 : ℂ)‖ ≤ 2 * ‖z‖ + 3 := by
    rw [norm_div, norm_mul]
    have h1 : ‖(↑Real.pi : ℂ)‖ = Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have h2 : ‖(z - 2 : ℂ)‖ ≤ ‖z‖ + 2 := by
      have := norm_sub_le z 2
      simpa using this
    have h3 : ‖(3 : ℂ)‖ = 3 := by simp
    rw [h1, h3]
    rw [div_le_iff₀ (by norm_num)]
    have := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left h2 this.le]
  have hexp : Real.exp ‖(↑Real.pi * (z - 2) / 3 : ℂ)‖ ≤ Real.exp 3 * Real.exp (2 * ‖z‖) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hlin : ‖z‖ ≤ Real.exp (2 * ‖z‖) := by
    have := Real.add_one_le_exp (2 * ‖z‖)
    linarith
  unfold f
  calc ‖z + 4 * Complex.cos (↑Real.pi * (z - 2) / 3)‖
      ≤ ‖z‖ + ‖4 * Complex.cos (↑Real.pi * (z - 2) / 3)‖ := norm_add_le _ _
    _ = ‖z‖ + 4 * ‖Complex.cos (↑Real.pi * (z - 2) / 3)‖ := by
        rw [norm_mul]; simp
    _ ≤ Real.exp (2 * ‖z‖) + 4 * (Real.exp 3 * Real.exp (2 * ‖z‖)) := by
        have := norm_cos_le (↑Real.pi * (z - 2) / 3)
        linarith
    _ = (1 + 4 * Real.exp 3) * Real.exp (2 * ‖z‖) := by ring

private theorem not_atLeast : ¬ IsAtLeastOrderOneTypePi f := by
  intro h
  obtain ⟨z, hz⟩ := h 2 (by linarith [Real.pi_gt_three]) (1 + 4 * Real.exp 3)
  exact absurd (f_bound z) (not_le.mpr hz)

private theorem bijOn_int :
    Set.BijOn f (Set.range ((↑) : ℤ → ℂ)) (Set.range ((↑) : ℤ → ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨g n, (f_int n).symm⟩
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ h
    rw [f_int, f_int] at h
    rw [g_injective (Int.cast_injective h)]
  · rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := g_surjective t
    exact ⟨(n : ℂ), ⟨n, rfl⟩, by rw [f_int, hn]⟩

private theorem bijOn_pos :
    Set.BijOn f {z | ∃ n : ℕ, 0 < n ∧ z = n} {z | ∃ n : ℕ, 0 < n ∧ z = n} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    have h1 : 1 ≤ g (n : ℤ) := g_pos _ (by omega)
    refine ⟨(g (n : ℤ)).toNat, by omega, ?_⟩
    have : (((g (n : ℤ)).toNat : ℕ) : ℤ) = g (n : ℤ) := Int.toNat_of_nonneg (by omega)
    rw [f_nat]
    exact_mod_cast this.symm
  · rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩ h
    rw [f_nat, f_nat] at h
    have := g_injective (Int.cast_injective h)
    exact_mod_cast this
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨n, hn, hgn⟩ := g_surjective_pos (t : ℤ) (by omega)
    refine ⟨(n.toNat : ℂ), ⟨n.toNat, by omega, rfl⟩, ?_⟩
    have hnt : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [f_nat, hnt, hgn]
    simp

end Linden

/--
**Linden's entire function permuting the integers.**
Rubel's question in Problem 2.43 has a negative answer for the integers: not every transcendental entire function that maps the integers injectively onto themselves is at least of order $1$, type $\pi$. Linden's function $f(z) = z + 4\cos(\pi(z - 2)/3)$ is transcendental entire, maps the integers injectively onto themselves, and satisfies $|f(z)| \le C e^{2|z|}$ for some constant $C$, with exponent $2 < \pi$. The value $\pi/3$ of its type, which the source states, is not part of this statement.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary Edition (2019), arXiv:1809.07200v2, Update 2.43, p. 39: "There was a mistake in the original statement of this problem, where log was omitted in the final sentence. Linden points out a contradiction with the original statement: that the function $f(z) = z + 4\cos(\pi(z - 2)/3)$ gives $(i)$ an injective mapping of the integers onto themselves, and $(ii)$ an injective mapping of the positive integers onto themselves and has type $\pi/3$. There is no contradiction with the corrected statement."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary Edition (2019), arXiv:1809.07200v2, Problem 2.43 (L. A. Rubel), p. 39, <https://arxiv.org/abs/1809.07200>.
-/
theorem integerPermutationTypePi_refuted : ¬ integerPermutationTypePi := fun h =>
  Linden.not_atLeast (h Linden.f Linden.differentiable Linden.transcendental Linden.bijOn_int)

/--
**Linden's entire function permuting the positive integers.**
Rubel's question in Problem 2.43 has a negative answer for the positive integers: not every transcendental entire function that maps the positive integers injectively onto themselves is at least of order $1$, type $\pi$. Linden's function $f(z) = z + 4\cos(\pi(z - 2)/3)$ is transcendental entire, maps the positive integers injectively onto themselves, and satisfies $|f(z)| \le C e^{2|z|}$ for some constant $C$, with exponent $2 < \pi$. The value $\pi/3$ of its type, which the source states, is not part of this statement.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary Edition (2019), arXiv:1809.07200v2, Update 2.43, p. 39: "There was a mistake in the original statement of this problem, where log was omitted in the final sentence. Linden points out a contradiction with the original statement: that the function $f(z) = z + 4\cos(\pi(z - 2)/3)$ gives $(i)$ an injective mapping of the integers onto themselves, and $(ii)$ an injective mapping of the positive integers onto themselves and has type $\pi/3$. There is no contradiction with the corrected statement."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary Edition (2019), arXiv:1809.07200v2, Problem 2.43 (L. A. Rubel), p. 39, <https://arxiv.org/abs/1809.07200>.
-/
theorem positiveIntegerPermutationTypePi_refuted : ¬ positiveIntegerPermutationTypePi := fun h =>
  Linden.not_atLeast (h Linden.f Linden.differentiable Linden.transcendental Linden.bijOn_pos)

end MathlibExt.Analysis.EntireIntegerPermutationTypeAMR22Problem2043Wanted
