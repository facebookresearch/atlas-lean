/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.NonsplitPlaces
import MathlibExt.NumberTheory.Padics.HilbertSymbol.KoenigsmannOneModEight

/-!
# Determine all nonsplit places of the rational quaternion algebra (−1,b)

## References

* J. Voight, [*Quaternion algebras*](https://quatalg.org/), v1.0.7u, §12.4, equations (12.4.10), (12.4.14)–(12.4.16), pp. 189–190; K. Conrad, [*The local-global principle*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/localglobal.pdf), Theorems 2.3–2.5, pp. 2–3.
-/

namespace Rat

private theorem dyadic {b : ℚ} (hb : b ≠ 0) : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈
    quaternionRamifiedPrimes (-1) b ↔ (residueUnitPartModEight b).val % 4 = 3 := by
  have h := mem_quaternionRamifiedPrimes_iff (Units.mk0 (-1) (by decide)) (Units.mk0 b hb)
    ⟨2, Nat.prime_two⟩
  change _ ↔ padicHilbertSymbol 2 _ _ = -1 at h
  refine h.trans ?_
  rw [padicHilbertSymbol_two_eq (by decide) hb]
  have h₁ : residueUnitPartModEight (-1) = -1 := by
    simpa using residueUnitPartModEight_two_pow_mul_intCast (k := 0) (c := -1) (by decide)
  have h₂ : padicValRat 2 (-1) = 0 := by simp
  obtain ⟨u,hu⟩ := exists_cast_eq_zpow_mul_unit 2 hb
  have hunit : IsUnit (residueUnitPartModEight b) := by
    rw [residueUnitPartModEight_eq_toZModPow hb (by simpa only [Nat.cast_ofNat] using hu)]
    exact u.isUnit.map _
  have hodd : (residueUnitPartModEight b).val % 2 = 1 := by
    obtain ⟨v,hv⟩ := hunit
    rw [← hv]; exact (by decide +kernel : ∀ t : (ZMod 8)ˣ, t.val.val % 2 = 1) v
  rw [h₁, h₂, show (-1 : ZMod 8).val = 7 by decide, neg_one_pow_eq_neg_one_iff_odd (by decide)]
  simp only [Int.natAbs_zero, zero_mul, add_zero, Nat.reduceSub, Nat.reduceDiv, Nat.reducePow]
  rw [Nat.odd_iff]; have := (residueUnitPartModEight b).val_lt; omega

/-- **Ramification of $(-1,b)$ over the rationals.** Let $b$ be a nonzero rational number.
An odd prime $p$ ramifies exactly when $p\equiv3\pmod4$ and $v_p(b)$ is odd.
Write $u=b/2^{v_2(b)}$ for the $2$-adic unit part of $b$. The prime $2$ ramifies exactly when
$u\equiv3\pmod4$, and the real place ramifies exactly when $b<0$.

Source: J. Voight, [*Quaternion algebras*](https://quatalg.org/), v1.0.7u, §12.4,
equations (12.4.10), (12.4.14)–(12.4.16), pp. 189–190; K. Conrad,
[*The local-global principle*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/localglobal.pdf),
Theorems 2.3–2.5, pp. 2–3, for sums of two squares. -/
public theorem quaternion_minus_one_ramification {b : ℚ} (hb : b ≠ 0) :
    quaternionRamifiedPrimes (-1) b = {p : Nat.Primes |
      if (p : ℕ) = 2 then (residueUnitPartModEight b).val % 4 = 3
      else (p : ℕ) % 4 = 3 ∧ Odd (padicValRat (p : ℕ) b)} ∧
    (⊤ ∈ quaternionNonsplitPlaces (-1) b ↔ b < 0) := by
  refine ⟨?_, by simpa using top_mem_quaternionNonsplitPlaces_iff (a := -1) (by decide) hb⟩
  ext p; change _ ↔ ite _ _ _
  by_cases h₂ : (p : ℕ) = 2
  · rw [ite_eq_left h₂]; obtain rfl : p = ⟨2, Nat.prime_two⟩ := Subtype.ext h₂
    exact dyadic hb
  rw [ite_eq_right h₂]
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  let v := Units.map (Rat.castHom ℚ_[p]).toMonoidHom (Units.mk0 b hb)
  have hm : p ∈ quaternionRamifiedPrimes (-1) b ↔ padicHilbertSymbol p (-1) v = -1 := by
    have hm₀ := mem_quaternionRamifiedPrimes_iff (-1 : ℚˣ) (Units.mk0 b hb) p
    have hn : Units.map (Rat.castHom ℚ_[p]).toMonoidHom (-1 : ℚˣ) = -1 :=
      Units.ext (by simp)
    rw [hn] at hm₀
    exact hm₀
  rw [hm]
  have hs := padicHilbertSymbol.neg_one_left_eq_one_iff h₂ v
  have hv : (v : ℚ_[p]) = b := rfl
  rw [hv, Padic.valuation_ratCast] at hs
  have ho := Nat.odd_iff.mp (p.prop.odd_of_ne_two h₂)
  have ha := padicHilbertSymbol.eq_one_or_neg_one (-1 : ℚ_[p]ˣ) v
  have hmod : (p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3 := by omega
  have hsign : padicHilbertSymbol p (-1) v = -1 ↔ ¬padicHilbertSymbol p (-1) v = 1 := by
    omega
  rw [hsign, hs, not_or, ← Int.not_even_iff_odd]
  exact and_congr_left (fun _ ↦ by omega)

end Rat
