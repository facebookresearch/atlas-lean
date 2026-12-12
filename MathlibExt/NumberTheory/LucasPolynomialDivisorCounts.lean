/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SuperFibocatalan
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

/-!
# Divisor counts for products of Lucas polynomials

We prove the necessary direction of the Sagan–Tirrell criterion. Substituting $s=1+X$ and
$t=-X$ turns the Lucas polynomial $\{n\}$ into the geometric sum with $n$ terms. At a primitive
$d$-th root of unity with $d\ge 2$, this sum has a simple root if $d\mid n$ and is nonzero
otherwise, for $n\ge 1$.

## References

* Bruce E. Sagan and Jordan Tirrell, [*Lucas atoms*](https://doi.org/10.1016/j.aim.2020.107387),
  Advances in Mathematics **374** (2020), 107387, equation (3) and Theorem 1.1.
* Kendra Killpatrick, [*Super FiboCatalan Numbers and Their Lucas Analogues*](https://cs.uwaterloo.ca/journals/JIS/VOL28/Killpatrick/killp6.pdf),
  Journal of Integer Sequences **28** (2025), Article 25.5.8, Theorem 1.
-/

namespace MathlibExt.NumberTheory.SuperFibocatalanWanted

open Polynomial

private noncomputable def specialize : MvPolynomial (Fin 2) ℤ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℂ[X]) (fun i => if i = 0 then 1 + X else -X)

private theorem specialize_lucasPoly_mul (n : ℕ) :
    specialize (lucasPoly n) * (X - 1) = X ^ n - 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasPoly]
  | one => simp [lucasPoly]
  | more n h₀ h₁ =>
    rw [lucasPoly, map_add, map_mul, map_mul]
    have hs : specialize (MvPolynomial.X 0) = 1 + X := by simp [specialize]
    have ht : specialize (MvPolynomial.X 1) = -X := by simp [specialize]
    rw [hs, ht]
    linear_combination (1 + X) * h₁ - X * h₀

private theorem specialize_lucasPoly_mul_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    specialize (lucasPoly n) * (X - 1) ≠ 0 := by
  rw [specialize_lucasPoly_mul]
  simpa using (X_pow_sub_C_ne_zero hn (1 : ℂ))

private theorem rootMultiplicity_specialize_lucasPoly {ζ : ℂ} {d n : ℕ}
    (hζ : IsPrimitiveRoot ζ d) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    rootMultiplicity ζ (specialize (lucasPoly n)) = if d ∣ n then 1 else 0 := by
  classical
  have hlin : rootMultiplicity ζ (X - 1) = 0 := by
    simpa [hζ.ne_one hd] using (rootMultiplicity_X_sub_C (x := ζ) (y := 1))
  calc
    _ = rootMultiplicity ζ (X ^ n - 1) := by
      rw [← specialize_lucasPoly_mul, rootMultiplicity_mul (specialize_lucasPoly_mul_ne_zero hn),
        hlin, add_zero]
    _ = (nthRoots n (1 : ℂ)).count ζ := by simp [nthRoots, count_roots]
    _ = _ := by
      rw [Multiset.count_eq_of_nodup (Complex.isPrimitiveRoot_exp n (by omega)).nthRoots_one_nodup]
      simp only [mem_nthRoots hn, hζ.pow_eq_one_iff_dvd]

private theorem rootMultiplicity_specialize_prod {ζ : ℂ} {d : ℕ} (hζ : IsPrimitiveRoot ζ d)
    (hd : 2 ≤ d) (ns : List ℕ) (hns : ∀ n ∈ ns, 1 ≤ n) :
    specialize (ns.map lucasPoly).prod ≠ 0 ∧
      rootMultiplicity ζ (specialize (ns.map lucasPoly).prod) = ns.countP (fun n => d ∣ n) := by
  induction ns with
  | nil =>
    refine ⟨by simp, ?_⟩
    simpa only [List.map_nil, List.prod_nil, map_one, List.countP_nil] using
      (rootMultiplicity_C (1 : ℂ) ζ)
  | cons n ns ih =>
    have hn := hns n (by simp)
    obtain ⟨ht, hm⟩ := ih (fun i hi => hns i (by simp [hi]))
    have hp := mul_ne_zero (left_ne_zero_of_mul (specialize_lucasPoly_mul_ne_zero hn)) ht
    simp only [List.map_cons, List.prod_cons, map_mul]
    refine ⟨hp, ?_⟩
    rw [rootMultiplicity_mul hp, rootMultiplicity_specialize_lucasPoly hζ hd hn, hm]
    by_cases h : d ∣ n <;> simp [h, Nat.add_comm]

/-- **Divisor counts in a Lucas polynomial quotient.** Let $\{0\}=0$, $\{1\}=1$, and
$\{n+2\}=s\{n+1\}+t\{n\}$. Suppose $n_i$ and $k_j$ are finite lists of positive integers
and some $q\in\mathbb{Z}[s,t]$ satisfies $q\prod_j\{k_j\}=\prod_i\{n_i\}$. Then for every
$d\ge 2$, at most as many $k_j$ as $n_i$ are divisible by $d$, counting repetitions.

Source: Sagan and Tirrell, *Lucas atoms*, Theorem 1.1 (necessity), restated by Killpatrick,
*Super FiboCatalan Numbers and Their Lucas Analogues*, Theorem 1. -/
public theorem countP_dvd_le_of_lucasPoly_prod_quotient
    (ns ks : List ℕ) (hns : ∀ n ∈ ns, 1 ≤ n) (hks : ∀ k ∈ ks, 1 ≤ k)
    (hq : ∃ q : MvPolynomial (Fin 2) ℤ,
      q * (ks.map lucasPoly).prod = (ns.map lucasPoly).prod) :
    ∀ d, 2 ≤ d → ks.countP (fun k => d ∣ k) ≤ ns.countP (fun n => d ∣ n) := by
  obtain ⟨q, hq⟩ := hq
  intro d hd
  have hζ := Complex.isPrimitiveRoot_exp d (by omega)
  obtain ⟨hn, en⟩ := rootMultiplicity_specialize_prod hζ hd ns hns
  obtain ⟨_, ek⟩ := rootMultiplicity_specialize_prod hζ hd ks hks
  rw [← ek, ← en]
  apply rootMultiplicity_le_rootMultiplicity_of_dvd hn
  exact specialize.map_dvd ⟨q, by rw [← hq, mul_comm]⟩

end MathlibExt.NumberTheory.SuperFibocatalanWanted
