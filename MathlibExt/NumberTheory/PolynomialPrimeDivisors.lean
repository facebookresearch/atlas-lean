/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime divisors and composite values of integer polynomials

## References

* P. Pollack, [*Not Always Buried Deep: A Second Course in Elementary Number Theory*](https://www.pollack-math.net/NABDofficial.pdf),
  Chapter 1, §8, Theorem 1.9, p. 15; Exercise 14(b), p. 37.
-/

namespace MetaMathlibExt
open Polynomial Filter

private lemma growth (f : ℤ[X]) (hf : 0 < f.degree) (hl : 0 ≤ f.leadingCoeff) (M : ℤ) :
    ∃ K : ℕ, ∀ n ≥ K, M < f.eval (n : ℤ) := by
  let g := f.map (Int.castRingHom ℚ)
  have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hd : 0 < g.degree := by simpa [g,degree_map_eq_of_injective hi] using hf
  have hL : 0 ≤ g.leadingCoeff := by rw [show g.leadingCoeff = (f.leadingCoeff:ℚ) from
      leadingCoeff_map_of_injective hi f]; exact_mod_cast hl
  have h := (g.tendsto_atTop_of_leadingCoeff_nonneg hd hL).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.eventually_gt_atTop (M:ℚ))
  refine ⟨K,fun n hn ↦ ?_⟩
  have ht := hK n hn
  change (M:ℚ) < g.eval (n:ℚ) at ht
  have he' : g.eval (n:ℚ) = ((f.eval (n:ℤ):ℤ):ℚ) := by
    exact_mod_cast Polynomial.eval_map_apply (f := Int.castRingHom ℚ) (p := f) (x := (n:ℤ))
  rw [he'] at ht; exact_mod_cast ht

/-- **Goldbach's composite polynomial values.** A nonconstant integer polynomial with positive
leading coefficient takes a value that is a product of two integers greater than one at
infinitely many natural arguments.

Source: P. Pollack, [*Not Always Buried Deep*](https://www.pollack-math.net/NABDofficial.pdf),
Chapter 1, §8, Theorem 1.9, p. 15. -/
public theorem goldbach_infinite_composite_values (f : ℤ[X]) (hf : 0 < f.degree)
    (hl : 0 < f.leadingCoeff) :
    {n : ℕ | ∃ a b : ℤ, 1 < a ∧ 1 < b ∧ f.eval (n : ℤ) = a * b}.Infinite := by
  obtain ⟨j,hj⟩ := growth f hf hl.le 1
  let a := f.eval (j:ℤ); have ha : 1 < a := hj j le_rfl
  obtain ⟨k,hk⟩ := growth f hf hl.le a
  apply Set.infinite_of_forall_exists_gt; intro N
  let n := j + a.toNat*(k+N+1)
  have han : 0 < a.toNat := by omega
  have ht := Nat.le_mul_of_pos_left (k+N+1) han
  have hn : k ≤ n := by dsimp [n]; omega
  have he : ((n:ℤ) - j) = a*(k+N+1) := by
    dsimp [n]; rw [Int.toNat_of_nonneg (by omega)]; ring
  have hd := (dvd_mul_right a ((k:ℤ)+N+1)).trans (he ▸ f.sub_dvd_eval_sub (n:ℤ) j)
  have hd' : a ∣ f.eval (n:ℤ) := (dvd_sub_left (dvd_refl a)).mp hd
  obtain ⟨b,hb⟩ := hd'; refine ⟨n,⟨a,b,ha,?_,hb⟩,by dsimp [n]; omega⟩
  by_contra! h; have := mul_le_mul_of_nonneg_left h (by omega : 0 ≤ a)
  have := hk n hn; nlinarith


private lemma prime_outside_one {m v : ℕ} (hv : 0 < v) (h : ¬ v ≡ 1 [MOD m]) :
    ∃ p : ℕ, p.Prime ∧ p ∣ v ∧ ¬ p ≡ 1 [MOD m] := by
  contrapose! h
  induction v using Nat.recOnMul with
  | zero => omega
  | one => rfl
  | prime p hp => exact h p hp (dvd_refl p)
  | mul a b ha hb =>
    have h₁ := ha (Nat.pos_of_mul_pos_right hv)
      (fun p hp hd ↦ h p hp (hd.trans (dvd_mul_right a b)))
    have h₂ := hb (Nat.pos_of_mul_pos_left hv)
      (fun p hp hd ↦ h p hp (hd.trans (dvd_mul_left b a)))
    simpa using h₁.mul h₂

/-- **Bauer's prime-divisor theorem for negative constant term.** Suppose $f$ is an integer
polynomial with positive leading coefficient and $f(0)<0$. For each $m\ge3$, infinitely many
primes not congruent to one modulo $m$ divide a nonzero value of $f$ at a natural argument.

Source: P. Pollack, [*Not Always Buried Deep*](https://www.pollack-math.net/NABDofficial.pdf),
Chapter 1, Exercise 14(b), p. 37, where the negative-constant-term case of Bauer's theorem is posed
as an exercise; the proof is derived here. -/
public theorem bauer_prime_divisors_of_negative_constant (f : ℤ[X]) (hl : 0 < f.leadingCoeff)
    (hzero : f.eval 0 < 0) {m : ℕ} (hm : 3 ≤ m) :
    {p : ℕ | p.Prime ∧ ¬ p ≡ 1 [MOD m] ∧ ∃ n : ℕ, f.eval (n : ℤ) ≠ 0 ∧
      (p : ℤ) ∣ f.eval (n : ℤ)}.Infinite := by
  have hf : 0 < f.degree := by
    by_contra! H; have he := f.eq_C_of_degree_le_zero H
    have he' : f.leadingCoeff = f.eval 0 := by rw [he,leadingCoeff_C,eval_C]
    omega
  let A := -(f.eval 0); have hA : 0 < A := by dsimp [A]; omega
  obtain ⟨K,hK⟩ := growth f hf hl.le A
  apply Set.infinite_of_forall_exists_gt; intro N
  let T := m*N.factorial*(K+1); let n := A.toNat*T
  have h₁ : 0 < m*N.factorial := Nat.mul_pos (by omega) (Nat.factorial_pos _)
  have h₂ := Nat.le_mul_of_pos_left (K+1) h₁
  have ht : T ≤ n := Nat.le_mul_of_pos_left T (by omega)
  have hn : K ≤ n := by dsimp [T] at ht; omega
  have hF := hK n hn
  have he : (n:ℤ) = A*T := by dsimp only [n]; rw [Nat.cast_mul,Int.toNat_of_nonneg hA.le]
  obtain ⟨w,hw⟩ := f.sub_dvd_eval_sub (n:ℤ) 0
  rw [sub_zero,he] at hw
  let v : ℤ := (T:ℤ)*w-1
  have hid : f.eval (n:ℤ) = A*v := by
    rw [← he] at hw; dsimp only [v]; linear_combination hw + w*he
  have hpos : 1 < v := by
    by_contra! H; have := mul_le_mul_of_nonneg_left H hA.le; nlinarith
  have hnv : (v.toNat:ℤ) = v := Int.toNat_of_nonneg (by omega)
  have hTw : (m:ℤ) ∣ (T:ℤ)*w := by
    dsimp only [T]; push_cast; exact ((dvd_mul_right ..).mul_right _).mul_right _
  have hnmod : ¬ v.toNat ≡ 1 [MOD m] := by
    intro H; have hi := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr H)
    rw [hnv] at hi
    have htwo : (m:ℤ) ∣ 2 := by convert dvd_add hi hTw using 1; dsimp [v]; ring
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) htwo; omega
  obtain ⟨p,hp,hd,hne⟩ := prime_outside_one (by omega : 0 < v.toNat) hnmod
  have hpv : (p:ℤ) ∣ v := hnv ▸ Int.natCast_dvd_natCast.mpr hd
  refine ⟨p,⟨hp,hne,n,by omega,hid ▸ dvd_mul_of_dvd_right hpv _⟩,?_⟩
  by_contra! hs
  have hpf : (p:ℤ) ∣ N.factorial := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hs)
  have hpt : (p:ℤ) ∣ (T:ℤ)*w := by
    dsimp only [T]; push_cast; exact ((hpf.mul_left _).mul_right _).mul_right _
  have hx : (p:ℤ) ∣ 1 := by convert dvd_sub hpt hpv using 1; dsimp [v]; ring
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hx)

end MetaMathlibExt
