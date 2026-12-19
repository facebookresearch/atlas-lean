/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial

/-!
# A positive integer from the integral of a polynomial power

The possible monomial denominators after integration divide a common least common multiple.
A nonzero even power has positive integral, so clearing these denominators gives not only
an integer but a positive one.

## References

* N. Elkies, Harvard Math 229 (Spring 2021), *Čebyšev (and von Mangoldt and Stirling)*,
  Exercise 7, p. 6, <https://people.math.harvard.edu/~elkies/M229.20/chebi.pdf>.
-/

namespace Polynomial

open Finset Set MeasureTheory

/-- **A positive integer certificate for an even-power polynomial integral.**
Let $P$ be a nonzero polynomial with integer coefficients and degree $d$. For every natural
number $n$, let $L$ be the least common multiple of the integers from $1$ through $2nd+1$.
Then $L\int_0^1 P(x)^{2n}\,dx$ is a positive integer. In particular the integral is at
least $1/L$, including when $P$ is constant.

Sources: posed as an exercise in N. Elkies, *Čebyšev (and von Mangoldt and Stirling)*,
Exercise 7, p. 6, <https://people.math.harvard.edu/~elkies/M229.20/chebi.pdf>. Clearing
denominators with $\operatorname{lcm}(1,\dots,m+1)$ in the integral over $[0,1]$ of an integer
polynomial of degree $m$ is the integrality step of the Gelfond–Schnirelman method; see
I. E. Pritsker, *The Gelfond–Schnirelman method in prime number theory*, Canad. J. Math. 57
(2005), 1080–1101, §1 (not read; unverified). -/
public theorem even_power_integral_certificate (P : ℤ[X]) (hP : P ≠ 0) (n : ℕ) :
    let L := Nat.lcmUpto (2*n*P.natDegree+1)
    let I := ∫ x : ℝ in 0..1, (aeval x P)^(2*n)
    (∃ z : ℤ, 0 < z ∧ (L : ℝ)*I = z) ∧ (1 : ℝ)/L ≤ I := by
  let N := 2*n*P.natDegree+1
  let L := Nat.lcmUpto N
  let Q := P^(2*n)
  let I := ∫ x : ℝ in 0..1, (aeval x P)^(2*n)
  change (∃ z : ℤ, 0 < z ∧ (L : ℝ)*I = z) ∧ (1 : ℝ)/L ≤ I
  have hL : 0 < L := Nat.lcmUpto_pos N
  have hQ : Q.natDegree < N := by dsimp [Q,N]; rw [natDegree_pow]; omega
  have F (x : ℝ) : (aeval x P)^(2*n) = ∑ i ∈ range N, (Q.coeff i : ℝ)*x^i := by
    rw [← map_pow]; simpa only [zsmul_eq_mul] using aeval_eq_sum_range' hQ x
  have hI : I = ∑ i ∈ range N, (Q.coeff i : ℝ) / (i+1) := by
    dsimp only [I]; simp_rw [F]
    rw [intervalIntegral.integral_finsetSum (f := fun i x ↦ (Q.coeff i : ℝ) * x ^ i) (fun i _ ↦
      (continuous_const.mul (continuous_id.pow i)).intervalIntegrable ..)]
    apply sum_congr rfl; intro i _
    rw [intervalIntegral.integral_const_mul, integral_pow]; simp; ring
  let z : ℤ := ∑ i ∈ range N, Q.coeff i * (L/(i+1) : ℕ)
  have hz : (L : ℝ)*I = z := by
    rw [hI,mul_sum]; simp only [z, Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    apply sum_congr rfl; intro i hi
    have hd : i+1 ∣ L := by
      have hi' := Finset.mem_range.mp hi
      change id (i+1) ∣ (Finset.Icc 1 N).lcm id
      exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.cast_div hd (by positivity : ((i+1 : ℕ) : ℝ) ≠ 0)]; push_cast; ring
  have S : (P.map (Int.castRingHom ℝ)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℝ))).2 hP
  have hroot := finite_setOfPred_isRoot S
  have hex : ∃ c ∈ Ioo (0:ℝ) 1, ¬(P.map (Int.castRingHom ℝ)).IsRoot c := by
    by_contra! h; exact (Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).not_finite (hroot.subset h)
  obtain ⟨c,hc,hv⟩ := hex
  have hcv : aeval c P ≠ (0:ℝ) := by simpa [IsRoot,eval_map,aeval_def] using hv
  have hpos : 0 < I := by
    apply intervalIntegral.integral_pos (by norm_num)
      (((Polynomial.continuous_aeval P).pow _).continuousOn)
    · intro x _; exact Even.pow_nonneg (even_two_mul n) _
    · exact ⟨c, Ioo_subset_Icc_self hc, lt_of_le_of_ne ((even_two_mul n).pow_nonneg _)
        (Ne.symm (pow_ne_zero _ hcv))⟩
  have hp : 0 < z := by exact_mod_cast (show (0:ℝ) < z by rw [← hz]; positivity)
  refine ⟨⟨z,hp,hz⟩, (div_le_iff₀ (by exact_mod_cast hL : (0:ℝ)<L)).mpr ?_⟩
  rw [mul_comm,hz]; exact_mod_cast (show 1 ≤ z by omega)

end Polynomial
