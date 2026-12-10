/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal adjacent harmonic denominators at twice a prime

At $2p-1$ the only $p$-singular term is $1/p$; at $2p$ the two such terms add to $3/(2p)$.
Both reduced denominators retain $p$ when $p>3$. They also retain two, so adding or subtracting
$1/(2p)$ shows each denominator divides the other.

## References

* P. Shiu, *The denominators of harmonic numbers*, Theorem 1(ii), p. 2 and §2, p. 3,
  [arXiv:1607.02863v2](https://arxiv.org/abs/1607.02863v2).
-/

namespace MathlibExt.NumberTheory

open Finset

private lemma even_den (n : ℕ) (hn : 2 ≤ n) : 2 ∣ (harmonic n).den := by
  have H := padicValRat_two_harmonic n
  rw [padicValRat_def] at H
  have := Nat.log_pos (by decide : 1 < 2) hn
  exact Nat.multiplicity_dvd_of_ne_zero (by omega)

private lemma den_persists {p : ℕ} (hp : p.Prime) {s z : ℚ} (hs : ¬p ∣ s.den) (hz : p ∣ z.den) :
    p ∣ (s + z).den := by
  have hh := Rat.sub_den_dvd (s + z) s
  rw [add_sub_cancel_left] at hh
  exact (hp.dvd_mul.mp (hz.trans hh)).resolve_right hs

/-- **An infinite family of harmonic denominator plateaux.** For every prime $p>3$, the
reduced denominators of $H_{2p-1}$ and $H_{2p}$ are equal.

Source: P. Shiu, *The denominators of harmonic numbers*, Theorem 1(ii), p. 2, proof §2, p. 3,
[arXiv:1607.02863v2](https://arxiv.org/abs/1607.02863v2). -/
public theorem harmonic_den_two_mul_prime {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    (harmonic (2 * p)).den = (harmonic (2 * p - 1)).den := by
  let n := 2 * p - 1
  let S := (Icc 1 n).erase p
  let T := ∑ i ∈ S, (i : ℚ)⁻¹
  have hm : p ∈ Icc 1 n := mem_Icc.mpr ⟨hp.pos, by dsimp [n]; omega⟩
  have hT : ¬p ∣ T.den := by
    have hh (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i ∧ ¬p ∣ i) : ¬p ∣ (∑ i ∈ s, (i : ℚ)⁻¹).den := by
      induction s using Finset.induction_on with
      | empty => simpa using hp.not_dvd_one
      | insert i s hi ih =>
        have hi' := hs i (mem_insert_self ..)
        rw [sum_insert hi]; intro H
        have H' := hp.dvd_mul.mp (H.trans (Rat.add_den_dvd _ _))
        rw [Rat.inv_natCast_den_of_pos hi'.1] at H'
        exact H'.elim hi'.2 (ih (fun j hj ↦ hs j (mem_insert_of_mem hj)))
    apply hh
    intro i hi; obtain ⟨hne, hi⟩ := mem_erase.mp hi
    obtain ⟨hi0, hiN⟩ := mem_Icc.mp hi; dsimp [n] at hiN
    refine ⟨hi0, ?_⟩; rintro ⟨j, rfl⟩
    have h1 : 0 < j := by by_contra! hj; simp [show j = 0 by omega] at hi0
    have h2 : j < 2 := by by_contra! hj; have := Nat.mul_le_mul_left p hj; omega
    simp [show j = 1 by omega] at hne
  have H₁ : harmonic n = T + (p : ℚ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; exact (sum_erase_add _ _ hm).symm
  have he : harmonic (2 * p) = harmonic n + ((2 * p : ℕ) : ℚ)⁻¹ := by
    have hs : n + 1 = 2 * p := by dsimp [n]; omega
    simpa only [hs] using harmonic_succ n
  have H₂ : harmonic (2 * p) = T + (3 : ℚ) / (2 * p : ℕ) := by
    rw [he, H₁, add_assoc]; congr 1
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast; field_simp; ring
  have hpd₁ : p ∣ (harmonic n).den := by
    rw [H₁]; exact den_persists hp hT (by rw [Rat.inv_natCast_den_of_pos hp.pos])
  have hpd₂ : p ∣ (harmonic (2 * p)).den := by
    rw [H₂]; apply den_persists hp hT
    have hc : Nat.Coprime 3 (2 * p) := (show Nat.Coprime 3 2 by decide).mul_right
      ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
    have hden : ((3 : ℚ) / (2 * p : ℕ)).den = 2 * p := by
      let k := 2 * p
      have hk : k ≠ 0 := by dsimp [k]; omega
      let q : ℚ := ⟨3, k, hk, by exact hc⟩
      have hq := q.num_div_den
      change ((3 : ℤ) : ℚ) / (k : ℚ) = q at hq
      change ((3 : ℚ) / k).den = k
      rw [show (3 : ℚ) / k = q by simpa only [Int.cast_ofNat] using hq]
    rw [hden]; exact dvd_mul_left ..
  have hc := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h₁ := hc.mul_dvd_of_dvd_of_dvd (even_den n (by dsimp [n]; omega)) hpd₁
  have h₂ := hc.mul_dvd_of_dvd_of_dvd (even_den (2 * p) (by omega)) hpd₂
  change (harmonic (2 * p)).den = (harmonic n).den
  have hplus := Rat.add_den_dvd_lcm (harmonic n) (((2 * p : ℕ) : ℚ)⁻¹)
  rw [← he, Rat.inv_natCast_den_of_pos (by omega)] at hplus
  have hminus := Rat.sub_den_dvd_lcm (harmonic (2 * p)) (((2 * p : ℕ) : ℚ)⁻¹)
  rw [show harmonic (2 * p) - ((2 * p : ℕ) : ℚ)⁻¹ = harmonic n by rw [he]; ring,
    Rat.inv_natCast_den_of_pos (by omega)] at hminus
  exact Nat.dvd_antisymm (hplus.trans (Nat.lcm_dvd dvd_rfl h₁))
    (hminus.trans (Nat.lcm_dvd dvd_rfl h₂))

/-- **Repeated consecutive harmonic denominators occur arbitrarily late.** For each $N$ there
is $n>N$ with $\operatorname{den}H_n=\operatorname{den}H_{n+1}$.

Source: P. Shiu, *The denominators of harmonic numbers*, Theorem 1(ii), p. 2,
[arXiv:1607.02863v2](https://arxiv.org/abs/1607.02863v2). -/
public theorem exists_harmonic_den_plateau_after (N : ℕ) :
    ∃ n > N, (harmonic n).den = (harmonic (n + 1)).den := by
  obtain ⟨p, hh, hp⟩ := Nat.exists_infinite_primes (N + 4)
  refine ⟨2 * p - 1, by omega, ?_⟩
  rw [show 2 * p - 1 + 1 = 2 * p by omega]
  exact (harmonic_den_two_mul_prime hp (by omega)).symm

end MathlibExt.NumberTheory
