/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# The zeta function of projective space over the rationals

## References

* J. S. Milne, *Elliptic Curves*, second edition, IV §10.
-/

namespace Projectivization
open Finset Nat Complex
open scoped LinearAlgebra.Projectivization
local instance projZetaPrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩
private noncomputable abbrev N (p : Nat.Primes) (n m : ℕ) :=
  Nat.card (ℙ (GaloisField p.val m) (Fin (n + 1) → GaloisField p.val m))
private lemma counts (p : Nat.Primes) (n m : ℕ) (hm : 0 < m) :
    N p n m = ∑ j ∈ range (n + 1), (p.val^j)^m := by
  rw [N, card_of_finrank _ _ (Module.finrank_fin_fun ..), GaloisField.card _ _ hm.ne']
  apply sum_congr rfl; intro j _; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
private noncomputable def zeta (p : Nat.Primes) (n : ℕ) (t : ℂ) :=
  Complex.exp (∑' m : ℕ, (N p n (m+1) : ℂ)*t^(m+1)/(m+1))
private lemma bound (p : Nat.Primes) (n : ℕ) {t : ℂ} (ht : ‖t‖ * (p.val : ℝ) ^ n < 1)
    {j : ℕ} (hj : j ∈ range (n + 1)) : ‖(p.val:ℂ)^j*t‖ < 1 := by
  rw [norm_mul, norm_pow, Complex.norm_natCast, mul_comm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg t)) ht
  exact pow_le_pow_right₀ (by exact_mod_cast p.prop.one_le : (1:ℝ)≤p.val) (by simpa using hj)
private lemma local_form (p : Nat.Primes) (n : ℕ) (t : ℂ) (ht : ‖t‖ * (p.val : ℝ) ^ n < 1) :
    zeta p n t = ∏ j ∈ range (n + 1), (1 - (p.val:ℂ)^j*t)⁻¹ := by
  have hs := hasSum_sum (s := range (n + 1)) (fun j hj => Complex.hasSum_taylorSeries_neg_log'
    (bound p n ht hj))
  have terms (m : ℕ) : (N p n (m+1):ℂ)*t^(m+1)/(m+1) =
      ∑ j ∈ range (n + 1), ((p.val:ℂ)^j*t)^(m+1)/(m+1) := by
    rw [counts p n (m+1) (by omega)]; push_cast; rw [sum_mul, sum_div]
    exact sum_congr rfl (fun j _ => by rw [mul_pow])
  have logsum := hs.tsum_eq
  simp_rw [← terms] at logsum
  rw [zeta, logsum, Complex.exp_sum]; apply prod_congr rfl
  intro j hj
  rw [Complex.exp_neg, Complex.exp_log]; exact sub_ne_zero.mpr (fun h => by
    have b := bound p n ht hj; rw [← h, norm_one] at b; exact lt_irrefl _ b)

/-- **The global zeta function of projective space factors into shifted Riemann zeta functions.**
For projective $n$-space over $\mathbb Z$, $\zeta(\mathbb P^n,s)=\zeta(s)\zeta(s-1)\cdots\zeta(s-n)$
for $\operatorname{Re}s>n+1$. The local factors are defined by exponentiating the logarithmic series
of actual projective point counts. Replacing T by p⁻ˢ and taking the prime product is justified for
Re(s)>n+1. The theorem also states two local facts. For each prime $p$ and $m\ge 1$, the number
$N_m$ of points of $\mathbb P^n$ over $\mathbb F_{p^m}$ is $\sum_{j=0}^n p^{jm}$. For complex $T$
with $|T|p^n<1$, the exponential of $\sum_{m\ge1}N_mT^m/m$ equals $\prod_{j=0}^n(1-p^jT)^{-1}$.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, IV §10, p. 163 (the projective-space example), gives the point counts, the exponential
definition and the global product for $\operatorname{Re}s>n+1$. The explicit local identity on
the disk $|T|p^n<1$ is derived here. -/
public theorem projective_space_global_zeta_shifted_riemann_product (n : ℕ) :
    letI : ∀ p : Nat.Primes, Fact p.val.Prime := fun p => ⟨p.prop⟩
    let cardP := fun (p : Nat.Primes) (m : ℕ) =>
      Nat.card (ℙ (GaloisField p.val m) (Fin (n + 1) → GaloisField p.val m))
    let Z := fun (p : Nat.Primes) (t : ℂ) =>
      Complex.exp (∑' m : ℕ, (cardP p (m+1):ℂ)*t^(m+1)/(m+1))
    (∀ p m, 0 < m → cardP p m = ∑ j ∈ range (n + 1), (p.val^j)^m) ∧
      (∀ (p : Nat.Primes) (t : ℂ), ‖t‖ * (p.val : ℝ) ^ n < 1 →
        Z p t = ∏ j ∈ range (n + 1), (1-(p.val:ℂ)^j*t)⁻¹) ∧
      ∀ s : ℂ, (n : ℝ)+1 < s.re →
        HasProd (fun p : Nat.Primes => Z p ((p.val:ℂ)^(-s)))
          (∏ j ∈ range (n + 1), riemannZeta (s-j)) := by
  intro cardP Z; refine ⟨fun p m hm => counts p n m hm, fun p t ht => local_form p n t ht,?_⟩
  intro s hs
  have shifted (j : ℕ) (hj : j∈range (n + 1)) : 1 < (s-j).re := by
    rw [sub_re, natCast_re]; have h : j≤n := by simpa using hj
    exact lt_of_lt_of_le (by linarith : 1<s.re-n) (sub_le_sub_left (by exact_mod_cast h) _)
  have hprod := hasProd_prod (s := range (n + 1))
    (fun j hj => riemannZeta_eulerProduct_hasProd (shifted j hj))
  convert hprod using 1; funext p
  have pp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have ht : ‖(p.val:ℂ)^(-s)‖*(p.val : ℝ) ^ n < 1 := by
    change ‖((p.val : ℝ):ℂ)^(-s)‖*(p.val : ℝ) ^ n < 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, ← Real.rpow_natCast,
      ← Real.rpow_add (by positivity)]; exact Real.rpow_lt_one_of_one_lt_of_neg pp (by linarith)
  change zeta p n ((p.val:ℂ)^(-s)) = _; rw [local_form p n _ ht]
  apply prod_congr rfl; intro j _
  rw [show -(s-(j:ℂ)) = (j:ℂ) + -s by ring, Complex.cpow_add _ _ (by exact_mod_cast p.prop.ne_zero),
    Complex.cpow_natCast]
end Projectivization
