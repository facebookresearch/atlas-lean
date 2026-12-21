/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # Finite coprime covers of the values of an integer polynomial -/

namespace MetaMathlibExt

/-- **A finite coprime divisor cover of polynomial values has a universal member.**
Let $f$ be a polynomial with integer coefficients and let $S$ be a finite set of nonzero integers
whose distinct members have coprime absolute values; negative members and the units $\pm 1$ are
allowed. If for every integer $n$ some member of $S$ divides $f(n)$, then a single member of $S$
divides $f(n)$ for every integer $n$.

Source: K. Conrad, [*The Chinese remainder theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf),
Remark 4.15, p. 8, for pairwise coprime moduli; Theorem 4.14 there is the case of primes. -/
public theorem pairwise_coprime_divisor_cover_of_polynomial_values (f : Polynomial ℤ) (S : Finset ℤ)
    (hn : ∀ m ∈ S, m ≠ 0) (hc : (S : Set ℤ).Pairwise (fun a b ↦ a.natAbs.Coprime b.natAbs))
    (h : ∀ n : ℤ, ∃ m ∈ S, m ∣ f.eval n) : ∃ m ∈ S, ∀ n : ℤ, m ∣ f.eval n := by
  classical
  by_contra! bad
  choose v hv using bad
  let a (m : ℤ) := if H : m∈S then ((v m H : ℤ) : ZMod m.natAbs).val else 0
  obtain ⟨z,Z⟩ := Nat.chineseRemainderOfFinset a Int.natAbs S
    (fun m hm ↦ Int.natAbs_ne_zero.mpr (hn m hm)) hc
  obtain ⟨m,M,H⟩ := h z
  let _ : NeZero m.natAbs := ⟨Int.natAbs_ne_zero.mpr (hn m M)⟩
  have A := (ZMod.natCast_eq_natCast_iff ..).mpr (Z m M)
  simp only [a,dite_eq_left M,ZMod.natCast_zmod_val] at A
  have E := congrArg (fun t : ZMod m.natAbs ↦ f.eval₂ (Int.castRingHom _) t) A
  have ev (b : ℤ) : f.eval₂ (Int.castRingHom (ZMod m.natAbs)) (b:ZMod m.natAbs)=
      ((f.eval b:ℤ):ZMod m.natAbs) :=
    Polynomial.eval₂_at_apply ..
  have cast : ((z:ℤ):ZMod m.natAbs)=(z:ZMod m.natAbs) := by push_cast; rfl
  rw [← cast] at E
  rw [ev,ev] at E
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval z) m.natAbs).mpr (Int.natAbs_dvd.mpr H)
  exact hv m M (Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (E ▸ zero)))

end MetaMathlibExt
