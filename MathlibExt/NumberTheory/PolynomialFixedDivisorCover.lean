/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# A fixed divisor among pairwise coprime moduli

## References

* K. Conrad, *The Chinese remainder theorem*, §4, Theorem 4.14 and Remark 4.15.
-/

namespace Polynomial

/-- **Fixed-divisor alternative.** Given finitely many pairwise coprime positive moduli, if
every integer value of $f\in\mathbb Z[X]$ is divisible by at least one of the moduli, then
one fixed modulus divides every integer value of $f$.

Source: K. Conrad, [*The Chinese remainder theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf), §4, Theorem 4.14 and Remark 4.15, p. 8. -/
public theorem exists_fixed_divisor_of_cover {ι : Type*} [Finite ι] (d : ι → ℕ)
    (hd : ∀ i, d i ≠ 0) (hc : Pairwise fun i j => (d i).Coprime (d j)) (f : ℤ[X])
    (h : ∀ x : ℤ, ∃ i, (d i : ℤ) ∣ f.eval x) : ∃ i, ∀ x : ℤ, (d i : ℤ) ∣ f.eval x := by
  classical
  let := Fintype.ofFinite ι
  by_contra! hbad
  choose a ha using hbad
  let e := ZMod.prodEquivPi d hc
  let y := e.symm (fun i => (a i : ZMod (d i)))
  have : NeZero (∏ i, d i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => hd i⟩
  obtain ⟨i, hi⟩ := h (y.val : ℤ)
  apply ha i
  have red (n : ℕ) (b : ℤ) : f.aeval (b : ZMod n) = ((f.eval b : ℤ) : ZMod n) := by
    exact eval₂_at_apply (p := f) (Int.castRingHom (ZMod n)) b
  have hcoord : ((y.val : ℕ) : ZMod (d i)) = a i := by
    have H := congrArg (fun v => e v i) (ZMod.natCast_zmod_val y)
    simpa only [map_natCast, Pi.natCast_apply, y, RingEquiv.apply_symm_apply] using H
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hi ⊢
  rw [← red, Int.cast_natCast, hcoord, red] at hi
  exact hi

end Polynomial
