/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Finite recovery of the three frequencies on an eight-point clock -/

namespace MetaMathlibExt
open Real Finset
private noncomputable abbrev s : ℝ :=
  √2

private noncomputable def col : Fin 8 → ℝ :=
  ![1, s / 2, 0, -s / 2, -1, -s / 2, 0, s / 2]

private noncomputable def dbl : Fin 8 → ℝ :=
  ![1, 0, -1, 0, 1, 0, -1, 0]

private noncomputable def ny : Fin 8 → ℝ :=
  ![1, -1, 1, -1, 1, -1, 1, -1]

private noncomputable def samples : Fin 8 → ℝ :=
  ![10, -3 + s, -2, -3 - s, 6, -3 - s, -2, -3 + s]

private def nums : Fin 8 → ℤ :=
  ![10000, -1586, -2000, -4414, 6000, -4414, -2000, -1586]

private noncomputable def phase (j : Fin 8) :=
  (j.val : ℝ) * (π / 4)

private noncomputable def signal (t : ℝ) :=
  5 * cos (-t - 2) + 2 * cos (t / 2 + 1) + 3 * cos (2 * t + 4)

private noncomputable def clock (j : Fin 8) :=
  -2 + π * (j.val : ℝ) / 2

private noncomputable def cs : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 =>
    ((cs n).1 * (s / 2) - (cs n).2 * (s / 2), (cs n).2 * (s / 2) + (cs n).1 * (s / 2))

private theorem trig (n : ℕ) : (cos (n * (π / 4)), sin (n * (π / 4))) = cs n := by
  induction n with
  | zero => simp [cs]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, cos_add, sin_add, cos_pi_div_four, sin_pi_div_four];
    rw [show cos (n * (π / 4)) = (cs n).1 from congrArg Prod.fst ih,
      show sin (n * (π / 4)) = (cs n).2 from congrArg Prod.snd ih];
    rfl

private theorem first (j : Fin 8) : cos (phase j) = col j := by
  have root : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [phase, show cos (j.val * (π / 4)) = (cs j.val).1 from congrArg Prod.fst (trig j.val)]
  fin_cases j <;> norm_num [cs, col] <;> ring_nf <;> norm_num
  · linear_combination (s / 4) * root
  · linear_combination ((s ^ 2 + 2) / 4) * root
  · linear_combination ((s ^ 3 + 2 * s) / 8) * root
  · linear_combination ((s ^ 5 + 2 * s ^ 3 + 4 * s) / 16) * root

private theorem other (j : Fin 8) : cos (2 * phase j) = dbl j ∧ cos (4 * phase j) = ny j := by
  have h : cos (2 * phase j) = dbl j := by
    rw [cos_two_mul, first]
    fin_cases j <;> norm_num [col, dbl] <;> ring_nf <;> norm_num
  refine ⟨h, ?_⟩; rw [show (4 : ℝ) * phase j = 2 * (2 * phase j) by ring, cos_two_mul, h];
  fin_cases j <;> norm_num [dbl, ny]

private theorem eval (j : Fin 8) : signal (clock j) = 2 * col j + 5 * dbl j + 3 * ny j := by
  rw [signal, show -(clock j) - 2 = -(2 * phase j) by unfold clock phase; ring,
    show clock j / 2 + 1 = phase j by unfold clock phase; ring,
    show 2 * clock j + 4 = 4 * phase j by unfold clock phase; ring, cos_neg, (other j).1,
    (other j).2, first];
  ring

private theorem vec (j : Fin 8) : signal (clock j) = samples j := by
  rw [eval]
  fin_cases j <;> norm_num [col, dbl, ny, samples] <;> ring

private noncomputable def dot (a b : Fin 8 → ℝ) :=
  ∑ j, a j * b j

private theorem gram :
    dot col col = 4 ∧
      dot dbl dbl = 4 ∧ dot ny ny = 8 ∧ dot col dbl = 0 ∧ dot col ny = 0 ∧ dot dbl ny = 0 :=
  by norm_num [dot, Fin.sum_univ_succ, col, dbl, ny, ← sq]; ring_nf; norm_num

private theorem amps (u v w : ℝ) :
    let f (j : Fin 8) := u * col j + v * dbl j + w * ny j
    dot f col = 4 * u ∧ dot f dbl = 4 * v ∧ dot f ny = 8 * w := by
  intro f;
  have h (g : Fin 8 → ℝ) : dot f g = u * dot col g + v * dot dbl g + w * dot ny g := by
    unfold dot; simp only [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro i _;
    dsimp [f]; ring
  have comm (x y : Fin 8 → ℝ) : dot x y = dot y x := by
    unfold dot; apply sum_congr rfl
    intro _ _; ring
  obtain ⟨aa, bb, cc, ab, ac, bc⟩ := gram;
  rw [h, h, h, comm dbl col, comm ny col, comm ny dbl, aa, bb, cc, ab, ac, bc];
  exact ⟨by ring, by ring, by ring⟩

private theorem perturb {f g c : Fin 8 → ℝ} {d : ℝ} (hd : 0 ≤ d) (e : ∀ i, |f i - g i| ≤ d)
    (b : ∀ i, |c i| ≤ 1) : |dot f c - dot g c| ≤ 8 * d := by
  rw [dot, dot, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin 8, |f i * c i - g i * c i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 8, d :=
      sum_le_sum
        (fun i _ ↦ by
          rw [← sub_mul, abs_mul]
          exact (mul_le_mul (e i) (b i) (abs_nonneg _) hd).trans_eq (mul_one _))
    _ = _ := by simp

private theorem rounding (i : Fin 8) : |(nums i : ℝ) / 1000 - samples i| ≤ 1 / 2000 := by
  have h : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have a : (14142 / 10000 : ℝ) < s := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have b : s < (14143 / 10000 : ℝ) := by nlinarith
  fin_cases i <;> rw [abs_le] <;> norm_num [nums, samples] <;> constructor <;> linarith

private theorem decode (j : Fin 8) :
    (cos (phase j), cos (2 * phase j), cos (4 * phase j)) = (col j, dbl j, ny j) := by
  rw [first, (other j).1, (other j).2]

private theorem energy : dot samples samples / 8 = 47 / 2 := by
  norm_num [dot, Fin.sum_univ_succ, samples]; ring_nf; norm_num

/-- **Recovering a three-tone spectrum from eight clock samples**

Sample $F(t)=5\cos(-t-2)+2\cos(t/2+1)+3\cos(2t+4)$ at $t_j=-2+\pi j/2$ for
$j=0,\ldots,7$. With $u_j=\pi j/4$, the vectors $c_h=(\cos(hu_j))_{j=0}^{7}$ for $h=1,2,4$ are
orthogonal with squared lengths $4,4,8$. The samples are
$10,-3+\sqrt2,-2,-3-\sqrt2,6,-3-\sqrt2,-2,-3+\sqrt2$, with mean square $47/2$. For arbitrary
amplitudes, divide the three inner products by $4,4,8$ respectively. The last harmonic is its own
negative frequency modulo 8 and must not be doubled. Rounding the samples to thousandths gives
numerators $10000,-1586,-2000,-4414,6000,$ $-4414,-2000,-1586$. If each sample has absolute error at
most $d$, the recovered amplitudes have errors at most $2d,2d,d$; here $d=1/2000$.

Source: Barry Mazur and William Stein, [Prime Numbers and the Riemann Hypothesis](https://github.com/williamstein/rh/blob/6f31aafa5bfb3f52ba1ae4b39c4ba409bdc01a34/rh/rh.tex#L2404-L2438),
“Spectra and trigonometric sums”, the three-tone example. The sampling and error bounds
are finite calculations. -/
public theorem eight_clock_samples_of_the_three_tone_spectrum :
    let U (j : Fin 8) := (j.val : ℝ) * (π / 4)
    let c (h : ℕ) (j : Fin 8) := cos (h * U j)
    let f (j : Fin 8) :=
      let t := -2 + π * (j.val : ℝ) / 2;
      5 * cos (-t - 2) + 2 * cos (t / 2 + 1) + 3 * cos (2 * t + 4)
    let D (x y : Fin 8 → ℝ) := ∑ j, x j * y j
    let N : Fin 8 → ℤ := ![10000, -1586, -2000, -4414, 6000, -4414, -2000, -1586]
    (∀ j, f j = ![10, -3 + √2, -2, -3 - √2, 6, -3 - √2, -2, -3 + √2] j) ∧
      D (c 1) (c 1) = 4 ∧
        D (c 2) (c 2) = 4 ∧
          D (c 4) (c 4) = 8 ∧
            D (c 1) (c 2) = 0 ∧
              D (c 1) (c 4) = 0 ∧
                D (c 2) (c 4) = 0 ∧
                  D f f / 8 = 47 / 2 ∧
                    (∀ j, |(N j : ℝ) / 1000 - f j| ≤ 1 / 2000) ∧
                      ∀ (a b w : ℝ),
                        let v (j : Fin 8) := a * c 1 j + b * c 2 j + w * c 4 j
                        D v (c 1) / 4 = a ∧
                          D v (c 2) / 4 = b ∧
                            D v (c 4) / 8 = w ∧
                              ∀ (g : Fin 8 → ℝ) (d : ℝ),
                                0 ≤ d →
                                  (∀ j, |g j - v j| ≤ d) →
                                    |D g (c 1) / 4 - a| ≤ 2 * d ∧
                                      |D g (c 2) / 4 - b| ≤ 2 * d ∧ |D g (c 4) / 8 - w| ≤ d := by
  intro U c f d n; have c1 : c 1 = col := by funext j; simpa [c, U, phase] using first j
  have c2 : c 2 = dbl := by funext j; exact (other j).1
  have c4 : c 4 = ny := by funext j; exact (other j).2
  have fv : f = samples := funext vec
  rw [c1, c2, c4, fv]; obtain ⟨h1, h2, h4, h12, h14, h24⟩ := gram
  refine ⟨fun _ ↦ rfl, h1, h2, h4, h12, h14, h24, energy, rounding, ?_⟩
  intro a b w v; obtain ⟨a1, a2, a4⟩ := amps a b w; change d v col = 4 * a at a1;
  change d v dbl = 4 * b at a2; change d v ny = 8 * w at a4
  refine ⟨by linarith, by linarith, by linarith, ?_⟩; intro g δ hd he
  have h (k : ℕ) : |d g (c k) - d v (c k)| ≤ 8 * δ :=
    perturb hd he (fun _ ↦ Real.abs_cos_le_one _)
  have x := h 1; have y := h 2; have z := h 4; rw [c1, a1, abs_le] at x;
  rw [c2, a2, abs_le] at y; rw [c4, a4, abs_le] at z
  rw [abs_le, abs_le, abs_le]; constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

end MetaMathlibExt
