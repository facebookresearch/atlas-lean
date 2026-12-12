/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.LandsbergSchaar

/-!
# Gauss's evaluation of the quadratic Gauss sum

For a positive integer $p$, consider the quadratic exponential sum
$\sum_{n=0}^{p-1} e^{2\pi i n^2/p}$. Gauss showed that it equals $\sqrt{p}$ when
$p \equiv 1 \pmod 4$ and $i\sqrt{p}$ when $p \equiv 3 \pmod 4$. For an odd prime $p$ the sum
equals the Gauss sum $\sum_{a \bmod p} \left(\frac{a}{p}\right) e^{2\pi i a/p}$ of the Legendre
symbol, so this Gauss sum is $\sqrt{p}$ or $i\sqrt{p}$ according to $p \bmod 4$.

## Main results

* `MetaMathlibExt.sum_range_cexp_sq_eq_gaussSum`: for an odd prime $p$, the quadratic
  exponential sum equals `gaussSum (quadraticChar (ZMod p)) ZMod.stdAddChar` (with the quadratic
  character viewed in `ℂ`).
* `MetaMathlibExt.sum_range_cexp_sq_of_mod_four_eq_one`,
  `MetaMathlibExt.sum_range_cexp_sq_of_mod_four_eq_three`: the evaluation of the quadratic
  exponential sum for $p \equiv 1$ and $p \equiv 3 \pmod 4$.
* `MetaMathlibExt.gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one`,
  `MetaMathlibExt.gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three`: the same evaluation
  for the Gauss sum of the quadratic character of `ZMod p`, $p$ an odd prime.

## Implementation notes

The evaluation is the case $q = 1$ of the Landsberg–Schaar relation
`MetaMathlibExt.landsberg_schaar`. The comparison with the Gauss sum counts the square roots of
each residue with `quadraticChar_card_sqrts` and uses that the values of a nontrivial additive
character sum to zero.

## References

* A. Medrano Martin del Campo, *A combinatorial proof of the quadratic Gauss sum*,
  arXiv:2610.11075v2 (2026), Theorem 1 (attributed there to Gauss).
* D. Grant, *The quadratic Gauss sum redux*, author's note,
  <https://euclid.colorado.edu/~grant/publications/quadraticgauss.pdf>, p. 2,
  equations (3) and (4).
* K. Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, expository note,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf>, Appendix A,
  pp. 18–19.
-/

public section

namespace MetaMathlibExt

/-- **The quadratic Gauss sum as a sum over squares.** For an odd prime $p$,
$$\sum_{n=0}^{p-1} e^{2\pi i n^2/p} = \sum_{a \bmod p} \left(\frac{a}{p}\right) e^{2\pi i a/p},$$
where $\left(\frac{a}{p}\right)$ is the Legendre symbol, with value $0$ at $a \equiv 0$.

Source: D. Grant, *The quadratic Gauss sum redux*, p. 2, equation (3), stated there for any
primitive $p$-th root of unity in place of $e^{2\pi i/p}$. -/
theorem sum_range_cexp_sq_eq_gaussSum {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∑ n ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * n ^ 2 / p) =
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar := by
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  set ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have h1 : ∑ n ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * n ^ 2 / p) =
      ∑ x : ZMod p, ψ (x ^ 2) := by
    have hterm : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * n ^ 2 / p) =
        ψ ((n : ZMod p) ^ 2) := by
      intro n
      have := ZMod.stdAddChar_coe (N := p) ((n : ℤ) ^ 2)
      push_cast at this
      exact this.symm
    simp_rw [hterm]
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    refine Finset.sum_nbij' (fun n : ℕ => (n : ZMod p)) ZMod.val (by simp)
      (fun a _ => Finset.mem_range.2 (ZMod.val_lt a)) (fun n hn => ?_)
      (fun a _ => ZMod.natCast_zmod_val a) (fun _ _ => rfl)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hn)]
  have h2 : ∑ x : ZMod p, ψ (x ^ 2) =
      ∑ a : ZMod p, (((quadraticChar (ZMod p) a : ℤ) : ℂ) + 1) * ψ a := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x : ZMod p => x ^ 2) (fun x => ψ (x ^ 2))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => ψ a)
      (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hc := congrArg (Int.cast : ℤ → ℂ) (quadraticChar_card_sqrts hF a)
    rw [Set.toFinset_ofPred] at hc
    push_cast at hc
    exact hc
  have hψ : ψ ≠ 1 := by
    intro h
    have h' : ψ 1 = ψ 0 := by rw [h, one_apply, one_apply]
    exact one_ne_zero (ZMod.injective_stdAddChar h')
  rw [h1, h2, gaussSum]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, AddChar.sum_eq_zero_of_ne_one hψ,
    add_zero, MulChar.ringHomComp_apply, eq_intCast]

/-- The Landsberg–Schaar relation at `q = 1`, solved for the quadratic exponential sum. -/
private lemma sum_range_cexp_sq_eq_aux (p : ℕ) (hp : 1 ≤ p) :
    ∑ n ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * n ^ 2 / p) =
      (Real.sqrt p : ℂ) * (Complex.exp (Real.pi * Complex.I / 4) / (Real.sqrt 2 : ℂ) *
        (1 + Complex.exp (-(Real.pi * Complex.I * p / 2)))) := by
  have h := landsberg_schaar p 1 hp le_rfl
  have hsp : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast hp))
  simp only [Nat.cast_one, mul_one, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, CharP.cast_eq_zero] at h
  have hl : ∑ n ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * n ^ 2 / p) =
      ∑ n ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * (n ^ 2 / p)) :=
    Finset.sum_congr rfl fun n _ => by ring_nf
  rw [hl, ← mul_right_inj' (inv_ne_zero hsp), ← mul_assoc, inv_mul_cancel₀ hsp, one_mul,
    ← one_div, h]
  congr 2
  · simp
  · ring_nf

private lemma cexp_pi_div_four_div_sqrt_two :
    Complex.exp (Real.pi * Complex.I / 4) / (Real.sqrt 2 : ℂ) = (1 + Complex.I) / 2 := by
  have he : Complex.exp (Real.pi * Complex.I / 4) = (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I) := by
    rw [show (Real.pi : ℂ) * Complex.I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    push_cast; ring
  rw [he]
  field_simp

/-- **Gauss's evaluation of the quadratic Gauss sum, $p \equiv 1 \pmod 4$.** For every positive
integer $p \equiv 1 \pmod 4$,
$$\sum_{n=0}^{p-1} e^{2\pi i n^2/p} = \sqrt{p}.$$

Source: A. Medrano Martin del Campo, *A combinatorial proof of the quadratic Gauss sum*,
arXiv:2610.11075v2, Theorem 1, attributed there to Gauss; for $p$ an odd prime also D. Grant,
*The quadratic Gauss sum redux*, p. 2, equation (4). Gauss's original proof was not consulted. -/
theorem sum_range_cexp_sq_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) :
    ∑ n ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * n ^ 2 / p) =
      (Real.sqrt p : ℂ) := by
  rw [sum_range_cexp_sq_eq_aux p (by omega), cexp_pi_div_four_div_sqrt_two]
  obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
  have he : Complex.exp (-(Real.pi * Complex.I * p / 2)) = -Complex.I := by
    rw [show -((Real.pi : ℂ) * Complex.I * p / 2) =
        -(Real.pi / 2 * Complex.I) + (-(k : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by
          rw [hk]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [he]
  linear_combination -(Real.sqrt p : ℂ) / 2 * Complex.I_sq

/-- **Gauss's evaluation of the quadratic Gauss sum, $p \equiv 3 \pmod 4$.** For every positive
integer $p \equiv 3 \pmod 4$,
$$\sum_{n=0}^{p-1} e^{2\pi i n^2/p} = i\sqrt{p}.$$

Source: A. Medrano Martin del Campo, *A combinatorial proof of the quadratic Gauss sum*,
arXiv:2610.11075v2, Theorem 1, attributed there to Gauss; for $p$ an odd prime also D. Grant,
*The quadratic Gauss sum redux*, p. 2, equation (4). Gauss's original proof was not consulted. -/
theorem sum_range_cexp_sq_of_mod_four_eq_three {p : ℕ} (hp : p % 4 = 3) :
    ∑ n ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * n ^ 2 / p) =
      Complex.I * (Real.sqrt p : ℂ) := by
  rw [sum_range_cexp_sq_eq_aux p (by omega), cexp_pi_div_four_div_sqrt_two]
  obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
  have he : Complex.exp (-(Real.pi * Complex.I * p / 2)) = Complex.I := by
    rw [show -((Real.pi : ℂ) * Complex.I * p / 2) =
        Real.pi / 2 * Complex.I + (-((k : ℤ) + 1) : ℤ) * (2 * Real.pi * Complex.I) by
          rw [hk]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_div_two_mul_I]
  rw [he]
  linear_combination (Real.sqrt p : ℂ) / 2 * Complex.I_sq

/-- **Sign of the Gauss sum of the Legendre symbol, $p \equiv 1 \pmod 4$.** For a prime
$p \equiv 1 \pmod 4$,
$$\sum_{a \bmod p} \left(\frac{a}{p}\right) e^{2\pi i a/p} = \sqrt{p},$$
where $\left(\frac{a}{p}\right)$ is the Legendre symbol, with value $0$ at $a \equiv 0$.

Source: K. Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, Appendix A, p. 18, which
records this evaluation as Gauss's theorem. -/
theorem gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 1) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar =
      (Real.sqrt p : ℂ) := by
  rw [← sum_range_cexp_sq_eq_gaussSum (by omega), sum_range_cexp_sq_of_mod_four_eq_one hp]

/-- **Sign of the Gauss sum of the Legendre symbol, $p \equiv 3 \pmod 4$.** For a prime
$p \equiv 3 \pmod 4$,
$$\sum_{a \bmod p} \left(\frac{a}{p}\right) e^{2\pi i a/p} = i\sqrt{p},$$
where $\left(\frac{a}{p}\right)$ is the Legendre symbol, with value $0$ at $a \equiv 0$.

Source: K. Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, Appendix A, p. 18, which
records this evaluation as Gauss's theorem. -/
theorem gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar =
      Complex.I * (Real.sqrt p : ℂ) := by
  rw [← sum_range_cexp_sq_eq_gaussSum (by omega), sum_range_cexp_sq_of_mod_four_eq_three hp]

end MetaMathlibExt
