/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Exhibit two conics soluble over every p-adic integer ring but not over the integers

## References

* K. Conrad, [*The local-global principle*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/localglobal.pdf), §3, Examples 3.1–3.2, p. 4.
-/

namespace Rat

private theorem local_of_point {p : ℕ} [Fact p.Prime] {a b c : ℤ} {u v : ℚ}
    (hu : ¬ p ∣ u.den) (hv : ¬ p ∣ v.den) (h : a * u ^ 2 + b * v ^ 2 = c) :
    ∃ x y : ℤ_[p], a*x^2 + b*y^2 = c := by
  refine ⟨⟨u, Padic.norm_rat_le_one hu⟩, ⟨v, Padic.norm_rat_le_one hv⟩, ?_⟩
  apply Subtype.ext
  change (a : ℚ_[p]) * (u : ℚ_[p])^2 + (b : ℚ_[p]) * (v : ℚ_[p])^2 = c
  exact_mod_cast h

/-- **Integral points need not satisfy the local–global principle.** The equations
$x^2+11y^2=3$ and $2x^2+7y^2=1$ have rational points and points over $\mathbb Z_p$ for
every prime $p$, but neither has an integral point.

Source: K. Conrad, [*The local-global
principle*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/localglobal.pdf), §3, Examples 3.1–3.2,
p. 4. The rational points, and the local solubility via two rational points with coprime
denominators, are derived here. -/
public theorem integral_local_global_counterexamples :
    (¬∃ x y : ℤ, x^2 + 11*y^2 = 3) ∧ (¬∃ x y : ℤ, 2*x^2 + 7*y^2 = 1) ∧
    (∃ x y : ℚ, x^2 + 11*y^2 = 3) ∧ (∃ x y : ℚ, 2*x^2 + 7*y^2 = 1) ∧
    ∀ (p : ℕ) [Fact p.Prime], (∃ x y : ℤ_[p], x^2 + 11*y^2 = 3) ∧
      (∃ x y : ℤ_[p], 2*x^2 + 7*y^2 = 1) := by
  refine ⟨?_, ?_, ⟨1/2,1/2,by norm_num⟩, ⟨1/3,1/3,by norm_num⟩, ?_⟩
  · rintro ⟨x,y,h⟩
    have hy : y = 0 := by
      by_contra! hn
      have hypos := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg x]
    rw [hy] at h
    have hx : -2 ≤ x ∧ x ≤ 2 := by constructor <;> nlinarith [sq_nonneg (x+2), sq_nonneg (x-2)]
    obtain ⟨_,_⟩ := hx; interval_cases x <;> norm_num at h
  · rintro ⟨x,y,h⟩
    have hy : y = 0 := by
      by_contra! hn
      have hypos := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg x]
    rw [hy] at h; omega
  · intro p hp
    have nd (q : ℕ) (hq : q.Prime) (h : p ≠ q) : ¬p ∣ q := fun hd ↦
      h ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp hd)
    constructor
    · by_cases h : p = 2
      · subst p
        simpa using local_of_point (p := 2) (a := 1) (b := 11) (c := 3)
          (u := 4/3) (v := 1/3) (by decide +kernel) (by decide +kernel) (by norm_num)
      · have hu : ¬ p ∣ (1/2 : ℚ).den := by
          rw [show (1/2 : ℚ).den = 2 by decide +kernel]; exact nd 2 Nat.prime_two h
        simpa using local_of_point (p := p) (a := 1) (b := 11) (c := 3)
          (u := 1/2) (v := 1/2) hu hu (by norm_num)
    · by_cases h : p = 3
      · subst p
        simpa using local_of_point (p := 3) (a := 2) (b := 7) (c := 1)
          (u := 3/5) (v := 1/5) (by decide +kernel) (by decide +kernel) (by norm_num)
      · have hu : ¬ p ∣ (1/3 : ℚ).den := by
          rw [show (1/3 : ℚ).den = 3 by decide +kernel]; exact nd 3 Nat.prime_three h
        simpa using local_of_point (p := p) (a := 2) (b := 7) (c := 1)
          (u := 1/3) (v := 1/3) hu hu (by norm_num)

end Rat
