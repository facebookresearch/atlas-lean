/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime
public import MathlibExt.NumberTheory.SolovayStrassenBound
import Mathlib.Data.Nat.Totient

/-!
# Euler witnesses for odd composite numbers

This file states the Solovay–Strassen theorem for integer bases: every odd composite $n>1$ has
a coprime Euler witness $a$ with $1\le a<n$ (`exists_coprime_eulerWitness`), and fewer than half
of the bases $1\le a<n$ are Euler nonwitnesses (`two_mul_card_eulerNonwitnesses_lt`). Both are
the integer-representative forms of `MathlibExt.NumberTheory.solovay_strassen_bound`.

## References

* Keith Conrad, [*The Solovay–Strassen test*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/solovaystrassen.pdf),
  October 6, 2026, §3, Theorem 3.1 (pp. 2–3) and Corollary 3.2 (pp. 3–4).
* R. M. Solovay and V. Strassen, *A fast Monte-Carlo test for primality*, SIAM J. Comput. 6
  (1977), 84–85, and *Erratum*, SIAM J. Comput. 7 (1978), 118; this attribution follows
  Conrad's §3.
-/

namespace MetaMathlibExt

open MathlibExt.NumberTheory

-- Membership of a unit in the Euler–Jacobi subgroup, read through an integer representative.
private theorem mem_eulerJacobiSubgroup_iff_int {n : ℕ} [NeZero n] {u : (ZMod n)ˣ} {a : ℤ}
    (hu : (u : ZMod n) = a) :
    u ∈ eulerJacobiSubgroup n ↔ a ^ ((n - 1) / 2) ≡ jacobiSym a n [ZMOD n] := by
  rw [mem_eulerJacobiSubgroup]
  change (u : ZMod n) ^ _ = ((jacobiSym ((u : ZMod n).val : ℤ) n : ℤ) : ZMod n) ↔ _
  rw [hu, ZMod.val_intCast, ← jacobiSym.mod_left, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow]

/-- **Solovay–Strassen theorem: a coprime Euler witness exists.** For every odd composite
integer $n>1$, some integer $a$ with $1\le a<n$ and $\gcd(a,n)=1$ satisfies
$a^{(n-1)/2}\not\equiv (a/n)\pmod n$, where $(a/n)$ is the Jacobi symbol. This is the
integer-representative form of `MathlibExt.NumberTheory.solovay_strassen_bound`.

Source: Keith Conrad, *The Solovay–Strassen test*, §3, Theorem 3.1, pp. 2–3. The theorem is due
to R. M. Solovay and V. Strassen, *A fast Monte-Carlo test for primality*, SIAM J. Comput. 6
(1977), 84–85, and *Erratum*, SIAM J. Comput. 7 (1978), 118; this attribution follows
Conrad's §3. -/
public theorem exists_coprime_eulerWitness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime) :
    ∃ a : ℤ, 1 ≤ a ∧ a < n ∧ a.gcd n = 1 ∧ ¬ a ^ ((n - 1) / 2) ≡ jacobiSym a n [ZMOD n] := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hne : eulerJacobiSubgroup n ≠ ⊤ := fun h ↦ hc ((solovay_strassen_bound hn ho).1.mp h)
  obtain ⟨u, hu⟩ := SetLike.exists_notMem_of_ne_top _ hne
  have hval : (u : ZMod n) = (((u : ZMod n).val : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h0 : (u : ZMod n).val ≠ 0 := fun h ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h)
  refine ⟨(u : ZMod n).val, by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0,
    by exact_mod_cast ZMod.val_lt _, ?_, fun h ↦ hu ((mem_eulerJacobiSubgroup_iff_int hval).mpr h)⟩
  simpa only [Int.gcd_natCast_natCast] using ZMod.val_coe_unit_coprime u

open scoped Classical in
/-- **Solovay–Strassen bound: fewer than half the bases are Euler nonwitnesses.** For an odd
composite integer $n>1$, let $A$ be the integers $1\le a<n$ with $\gcd(a,n)=1$ and
$a^{(n-1)/2}\equiv (a/n)\pmod n$, where $(a/n)$ is the Jacobi symbol. Then $2|A|<n-1$. This is
the integer-representative form of the bound in `MathlibExt.NumberTheory.solovay_strassen_bound`.

Source: Keith Conrad, *The Solovay–Strassen test*, §3, Corollary 3.2, pp. 3–4. The bound is due
to R. M. Solovay and V. Strassen, *A fast Monte-Carlo test for primality*, SIAM J. Comput. 6
(1977), 84–85, and *Erratum*, SIAM J. Comput. 7 (1978), 118; this attribution follows
Conrad's §3. -/
public theorem two_mul_card_eulerNonwitnesses_lt {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) :
    2 * ((Finset.Ico (1 : ℤ) n).filter (fun a ↦ IsEulerPseudoprime a n)).card < n - 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  let H := eulerJacobiSubgroup n
  -- Map the nonwitness representatives injectively into the Euler–Jacobi subgroup.
  let S := (Finset.Ico (1 : ℤ) n).filter (fun a ↦ IsEulerPseudoprime a n)
  have hS (a : S) : a.val ∈ Finset.Ico (1 : ℤ) n ∧ a.val.gcd n = 1 ∧
      a.val ^ ((n - 1) / 2) ≡ jacobiSym a.val n [ZMOD n] := by
    obtain ⟨hi, _, _, _, hg, he⟩ := Finset.mem_filter.mp a.prop
    exact ⟨hi, hg, he⟩
  let f (a : S) : H :=
    let u := ZMod.unitOfIsCoprime a.val (Int.isCoprime_iff_gcd_eq_one.mpr (hS a).2.1)
    ⟨u, (mem_eulerJacobiSubgroup_iff_int (u := u) (a := a.val) rfl).mpr (hS a).2.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    have he : (a.val : ZMod n) = b.val := congrArg (fun v : H ↦ ((v.val : (ZMod n)ˣ) : ZMod n)) hab
    have ha := Finset.mem_Ico.mp (hS a).1
    have hb := Finset.mem_Ico.mp (hS b).1
    apply Subtype.ext
    simpa only [Int.emod_eq_of_lt (by omega : 0 ≤ a.val) ha.2,
      Int.emod_eq_of_lt (by omega : 0 ≤ b.val) hb.2] using
        (ZMod.intCast_eq_intCast_iff' _ _ _).mp he
  have hle : S.card ≤ Nat.card H := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f hf
  have hφ : n.totient < n - 1 :=
    lt_of_le_of_ne (Nat.le_sub_one_of_lt (Nat.totient_lt n hn))
      (mt (Nat.totient_eq_iff_prime (by omega)).mp hc)
  calc
    2 * S.card ≤ 2 * Nat.card H := Nat.mul_le_mul_left 2 hle
    _ ≤ n.totient := (solovay_strassen_bound hn ho).2 hc
    _ < n - 1 := hφ

end MetaMathlibExt
