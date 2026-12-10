/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic progressions with odd step or step two

For an odd step, two terms of the same maximal binary order would enclose one of higher
order. For step two and odd starting value, a sufficiently short sum is below one; otherwise
a prime in the upper half of the progression's span occurs in exactly one denominator.

## References

* P. Erdős, [*Egy Kürschák-féle elemi számelméleti tétel általánosítása*](https://users.renyi.hu/~p_erdos/1932-02.pdf),
  1932, scan pp. 6–7, cases of odd step and step two.
* V. Pambuccian, [arXiv:0801.3639v1](https://arxiv.org/abs/0801.3639v1), p. 4, for the
  attribution of the general progression theorem to Nagell.
-/

namespace MathlibExt.NumberTheory

open Finset

private lemma isolated {p n : ℕ} (hp : p.Prime) (T : ℕ → ℕ) (ht : ∀ i, 0 < T i)
    {j : ℕ} (hj : j < n) (hpj : p ∣ T j)
    (hu : ∀ i < n, i ≠ j → multiplicity p (T i) < multiplicity p (T j)) :
    ¬ ∃ z : ℤ, (∑ i ∈ range n, (1 : ℚ) / T i) = z := by
  have : Fact p.Prime := ⟨hp⟩
  let f (i : ℕ) : ℚ := (1 : ℚ) / T i
  have hp' (i : ℕ) : 0 < f i := one_div_pos.mpr (by exact_mod_cast ht i)
  have hv (i : ℕ) : padicValRat p (f i) = -(multiplicity p (T i) : ℤ) := by
    simp [f, one_div, padicValRat.inv]
  have he : padicValRat p (∑ i ∈ range n, f i) = padicValRat p (f j) := by
    rw [← sum_erase_add _ _ (mem_range.mpr hj), add_comm]
    by_cases h : ((range n).erase j).Nonempty
    · have hlt := padicValRat.lt_sum_of_lt (p := p) (F := f) (j := j) h (fun i hi ↦ by
        obtain ⟨hi', hi⟩ := mem_erase.mp hi; have hh := hu i (mem_range.mp hi) hi'
        rw [hv, hv]; omega) hp'
      have hz := sum_pos (fun i _ ↦ hp' i) h
      exact padicValRat.add_eq_of_lt (add_pos (hp' j) hz).ne' (hp' j).ne' hz.ne' hlt
    · simp [not_nonempty_iff_eq_empty.mp h]
  rintro ⟨z, hz⟩; change (∑ i ∈ range n, f i) = z at hz
  rw [hz, padicValRat.of_int, hv] at he
  have := one_le_multiplicity_of_dvd (ht j).ne' hpj; omega

private lemma between {a d i j : ℕ} (ha : 0 < a) (hd : Odd d) (hij : i < j)
    (he : multiplicity 2 (a + d * i) = multiplicity 2 (a + d * j)) :
    ∃ k < j, multiplicity 2 (a + d * i) < multiplicity 2 (a + d * k) := by
  let e := multiplicity 2 (a + d * i)
  let q := 2 ^ e
  have hq : 0 < q := pow_pos (by decide) _
  have decomp (t : ℕ) (h : multiplicity 2 (a + d * t) = e) :
      ∃ u : ℕ, a + d * t = q * (2 * u + 1) := by
    obtain ⟨U, hU⟩ := pow_multiplicity_dvd 2 (a + d * t)
    rw [h] at hU
    have ho : ¬ 2 ∣ U := by
      rintro ⟨s, rfl⟩
      apply pow_succ_multiplicity_not_dvd (p := 2) (by omega : a + d * t ≠ 0)
      rw [h, pow_succ]; exact ⟨s, by rw [hU]; ring⟩
    exact ⟨U / 2, by change a + d * t = 2 ^ e * _; rwa [show 2 * (U / 2) + 1 = U by omega]⟩
  obtain ⟨u, hu⟩ := decomp i rfl
  obtain ⟨v, hv⟩ := decomp j he.symm
  have hdiff : q * 2 ∣ d * (j - i) := by
    refine ⟨v - u, ?_⟩
    have h₁ := Nat.sub_add_cancel hij.le
    have h₂ : u ≤ v := by
      by_contra! h; nlinarith [Nat.mul_le_mul_left d hij.le,
        Nat.mul_le_mul_left q (by omega : 2 * v + 3 ≤ 2 * u + 1)]
    have h₃ := Nat.sub_add_cancel h₂
    nlinarith [congrArg (d*·) h₁, congrArg (q*·) h₃]
  have hc : (q * 2).Coprime d := (hd.coprime_two_left.pow_left e).mul_left hd.coprime_two_left
  have hbound := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) (hc.dvd_of_dvd_mul_left hdiff)
  refine ⟨i + q, by omega, ?_⟩
  apply (multiplicity_dvd_iff_le (by omega : a + d * (i + q) ≠ 0)).mp
  change q * 2 ∣ a + d * (i + q)
  obtain ⟨s, hs⟩ := hd; refine ⟨u + s + 1, ?_⟩; nlinarith only [hu, congrArg (q*·) hs]

private lemma odd_step {a d n : ℕ} (ha : 0 < a) (hd : Odd d) (hn : 2 ≤ n) :
    ¬ ∃ z : ℤ, (∑ i ∈ range n, (1 : ℚ) / (a + d * i : ℕ)) = z := by
  let T (i : ℕ) := a + d * i
  obtain ⟨j, hj, hm⟩ := exists_max_image (range n) (fun i ↦ multiplicity 2 (T i))
    (nonempty_range_iff.mpr (by omega))
  apply isolated Nat.prime_two T (by intro i; dsimp [T]; omega) (mem_range.mp hj) ?_ ?_
  · have hex : ∃ i < n, 2 ∣ T i := by
      obtain ⟨d', hd'⟩ := hd; by_cases H : 2 ∣ a
      · exact ⟨0, by omega, by simpa [T] using H⟩
      · exact ⟨1, by omega, by dsimp [T]; rw [Nat.mul_one, hd']; omega⟩
    obtain ⟨i, hi, h⟩ := hex
    have hl := one_le_multiplicity_of_dvd (by dsimp [T]; omega : T i ≠ 0) h
    have := hm i (mem_range.mpr hi); exact Nat.multiplicity_dvd_of_ne_zero (by omega)
  · intro i hi hne
    refine lt_of_le_of_ne (hm i (mem_range.mpr hi)) ?_; intro H
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨k, hk, hlt⟩ := between ha hd h H
      exact (not_lt_of_ge (hm k (mem_range.mpr (hk.trans (mem_range.mp hj))))) (H ▸ hlt)
    · obtain ⟨k, hk, hlt⟩ := between ha hd h H.symm
      exact (not_lt_of_ge (hm k (mem_range.mpr (hk.trans hi)))) hlt

private lemma two_step {a n : ℕ} (ha : 0 < a) (hn : 2 ≤ n) :
    ¬ ∃ z : ℤ, (∑ i ∈ range n, (1 : ℚ) / (a + 2 * i : ℕ)) = z := by
  by_cases H : 2 ∣ a
  · obtain ⟨b, rfl⟩ := H
    rintro ⟨z, hz⟩; apply odd_step (a := b) (d := 1) (by omega) (by decide) hn
    refine ⟨2 * z, ?_⟩; push_cast; rw [← hz, mul_sum]; apply sum_congr rfl; intro i _
    push_cast; have h : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
    field_simp
  by_cases small : n < a
  · rintro ⟨z, hz⟩
    have h₁ : (0 : ℚ) < z := hz ▸
      sum_pos (fun i _ ↦ by positivity) (nonempty_range_iff.mpr (by omega))
    have h₂ : (z : ℚ) ≤ (n : ℚ) / a := by
      rw [← hz]
      calc _ ≤ ∑ _i ∈ range n, (1 : ℚ) / a := sum_le_sum fun i _ ↦
                  one_div_le_one_div_of_le (by exact_mod_cast ha)
                    (by exact_mod_cast Nat.le_add_right a (2 * i))
           _ = _ := by simp [div_eq_mul_inv]
    have h₃ : (n : ℚ) / a < 1 := (div_lt_one (by exact_mod_cast ha)).mpr (by exact_mod_cast small)
    have h₄ : (z : ℚ) < 1 := h₂.trans_lt h₃; have hz₁ : 0 < z := by exact_mod_cast h₁
    have hz₂ : z < 1 := by exact_mod_cast h₄
    omega
  let L := a + 2 * (n - 1)
  have haL : a ≤ L / 2 + 1 := by dsimp [L]; omega
  have hex : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ L / 2 < p ∧ p ≤ L := by
    by_cases h : L / 2 < 2
    · exact ⟨3, by decide, by decide, by omega, by dsimp [L] at *; omega⟩
    · obtain ⟨p, hp, h₁, h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (L / 2) (by omega)
      exact ⟨p, hp, by omega, h₁, by omega⟩
  obtain ⟨p, hp, hp2, h₁, h₂⟩ := hex
  have hodd := hp.odd_of_ne_two (by omega); obtain ⟨u, hu⟩ := hodd
  let j := (p - a) / 2
  have hj : a + 2 * j = p := by dsimp [j]; omega
  have hjn : j<n := by dsimp [L] at h₂; omega
  have : Fact p.Prime := ⟨hp⟩
  apply isolated hp (fun i ↦ a + 2 * i) (by intro; omega) hjn (hj ▸ dvd_rfl) ?_
  intro i hi hne; rw [hj, Nat.Prime.multiplicity_self]
  have hnd : ¬p ∣ a + 2 * i := by
    rintro ⟨k, hk⟩
    have hl : a + 2 * i ≤ L := by dsimp [L]; omega
    have hkpos : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hk; omega
    have hk1 : k<2 := by by_contra! h; have := Nat.mul_le_mul_left p h; omega
    simp [show k = 1 by omega] at hk; omega
  rw [multiplicity_eq_zero_of_not_dvd hnd]; decide

/-- **Nonintegrality for odd step or step two.** For $a,d>0$ and $n\ge2$, the sum of the $n$
reciprocals $1/(a+di)$, $0\le i<n$, is not an integer if $d$ is odd or $d=2$.

Source: P. Erdős, [1932 paper on Kürschák's theorem](https://users.renyi.hu/~p_erdos/1932-02.pdf),
scan pp. 6–7; these are the odd-step and step-two cases, not the general Nagell theorem. -/
public theorem harmonic_progression_nonintegral {a d n : ℕ} (ha : 0 < a) (hn : 2 ≤ n)
    (hd : Odd d ∨ d = 2) : ¬ ∃ z : ℤ, (∑ i ∈ range n, (1 : ℚ) / (a + d * i : ℕ)) = z := by
  obtain h | rfl := hd
  · exact odd_step ha h hn
  · exact two_step ha hn

end MathlibExt.NumberTheory
