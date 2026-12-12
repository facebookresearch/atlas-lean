/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# The Euler–Jacobi primality test

On units, the Euler–Jacobi equality compares two multiplicative functions. The agreeing units
form a subgroup. To see it is proper for an odd composite, split off a prime factor. A repeated
factor gives a square-zero increment; a coprime complementary factor allows different residues
to be prescribed on the two factors.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, joint author draft,
8 January 2007, §7.2.1, printed p. 118, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This proves the finite one-sided test and its half-unit bound, not its bit complexity.
-/

public section

namespace NumberTheory.EulerJacobi

open Finset

/-- **One Euler–Jacobi trial at a specified base.**
For an odd modulus $n>1$ and a base $a$, reject if $a$ is not coprime to $n$. Otherwise compare
$a^{\lfloor n/2\rfloor}$ modulo $n$ with the Jacobi symbol of $a$ at $n$. Returning true means
that the trial did not find compositeness; the exponent equals $(n-1)/2$ for the intended inputs.

Source: Arora and Barak, 8 January 2007 draft, §7.2.1, p. 118,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The base convention for random trials is
$1\le a<n$; the deterministic test below can also be evaluated at other natural representatives. -/
@[expose] def accepts (n a : ℕ) : Bool := decide (a.Coprime n ∧
  (a : ZMod n) ^ (n / 2) = (jacobiSym (a : ℤ) n : ZMod n))

/-- **Every nonzero base passes at an odd prime.**
For a prime $p$ and $0<a<p$, the trial accepts. At an odd prime this is perfect completeness
for the Euler–Jacobi test; the same formula also accepts the sole base at two.

Source: Arora and Barak, 8 January 2007 draft, §7.2.1, p. 118,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The displayed prime congruence is Euler's
criterion; the prime-two case is included by the chosen floor exponent. -/
theorem accepts_prime {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hlt : a < p) : accepts p a := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply decide_eq_true
  refine ⟨(hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hlt)).symm, ?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]; exact_mod_cast (legendreSym.eq_pow p (a : ℤ)).symm

private theorem sym_congr {n a b : ℕ} (h : a ≡ b [MOD n]) : jacobiSym a n = jacobiSym b n :=
  jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)

private def agrees (n : ℕ) (u : (ZMod n)ˣ) :=
  (u : ZMod n) ^ (n / 2) = (jacobiSym (u : ZMod n).val n : ZMod n)

private def monoid (n : ℕ) [NeZero n] : Submonoid (ZMod n)ˣ where
  carrier := {u | agrees n u}
  one_mem' := by
    change (1 : ZMod n) ^ _ = (jacobiSym (1 : ZMod n).val n : ZMod n)
    rw [ZMod.val_one_eq_one_mod, sym_congr (Nat.mod_modEq 1 n)]; simp
  mul_mem' := by
    intro a b ha hb
    change agrees n a at ha; change agrees n b at hb
    change agrees n (a * b)
    unfold agrees at *
    rw [Units.val_mul, mul_pow, ha, hb, ← Int.cast_mul, ← jacobiSym.mul_left, ← Nat.cast_mul]
    congr 1; apply sym_congr; rw [← ZMod.natCast_eq_natCast_iff]; simp

private def group (n : ℕ) [NeZero n] : Subgroup (ZMod n)ˣ where
  __ := monoid n
  inv_mem' := by
    intro a ha
    have h := (monoid n).pow_mem ha (orderOf a - 1)
    have he : a ^ (orderOf a - 1) = a⁻¹ := by
      apply mul_right_cancel (b := a)
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one, inv_mul_cancel]
    rwa [he] at h

private theorem power_linear {R : Type*} [CommRing R] (x : R) (hx : x ^ 2 = 0) (k : ℕ) :
    (1 + x) ^ k = 1 + k * x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ]; linear_combination (k : R) * hx

private theorem proper {n : ℕ} [NeZero n] (hn : 1 < n) (odd : Odd n) (composite : ¬n.Prime) :
    group n ≠ ⊤ := by
  intro hall
  have allAgree (u : (ZMod n)ˣ) : agrees n u :=
    show u ∈ group n from hall ▸ Subgroup.mem_top u
  obtain ⟨p, hp, m, hm⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hn)
  have hm1 : 1 < m := by
    by_contra! h; interval_cases m <;> simp_all
  have hn0 : m ≠ 0 := by omega
  have hn2 : m ≠ 2 := by rintro rfl; obtain ⟨t, ht⟩ := odd; omega
  have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨t, ht⟩ := odd; omega
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hdiv : p ∣ m
  · let x : ZMod n := m
    have hx : x ^ 2 = 0 := by
      change (m : ZMod n) ^ 2 = 0; rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, hm, sq]
      exact Nat.mul_dvd_mul_right hdiv m
    have hinv : (1 + x) * (1 - x) = 1 := by linear_combination -hx
    let u : (ZMod n)ˣ := ⟨1 + x, 1 - x, hinv, (mul_comm _ _).trans hinv⟩
    have hc := ZMod.val_coe_unit_coprime u
    have hj := jacobiSym.sq_one (a := (u : ZMod n).val) (b := n) (by
      simpa only [Int.gcd_natCast_natCast] using hc)
    have h := congrArg (fun z : ZMod n ↦ z ^ 2) (allAgree u)
    change ((1 + x) ^ (n / 2)) ^ 2 = ((jacobiSym (u : ZMod n).val n : ℤ) : ZMod n) ^ 2 at h
    rw [← pow_mul, ← Int.cast_pow, hj, Int.cast_one] at h
    have hhalf : n / 2 * 2 = n - 1 := by obtain ⟨t, ht⟩ := odd; omega
    rw [hhalf, power_linear x hx, Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self] at h
    have hzero : x = 0 := by simpa using h
    have hd := (ZMod.natCast_eq_zero_iff m n).mp hzero
    have := Nat.le_of_dvd (by omega : 0 < m) hd
    nlinarith [hp.two_le]
  · have hcop := hp.coprime_iff_not_dvd.mpr hdiv
    obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
      simpa only [ZMod.ringChar_zmod_n] using hp2)
    let a := (Nat.chineseRemainder hcop b.val 1).val
    have hap : a ≡ b.val [MOD p] := (Nat.chineseRemainder hcop b.val 1).property.1
    have ham : a ≡ 1 [MOD m] := (Nat.chineseRemainder hcop b.val 1).property.2
    have hjp : jacobiSym a p = -1 := by
      rw [sym_congr hap, ← jacobiSym.legendreSym.to_jacobiSym]
      apply (legendreSym.eq_neg_one_iff' p).mpr
      simpa using hb
    have hjm : jacobiSym a m = 1 := by rw [sym_congr ham]; simp
    have hj : jacobiSym a n = -1 := by
      rw [hm, jacobiSym.mul_right' _ hp.ne_zero hn0, hjp, hjm]; simp
    have hc : a.Coprime n := by
      have hnz : jacobiSym a n ≠ 0 := by rw [hj]; decide
      have cg := not_not.mp (mt jacobiSym.eq_zero_iff_not_coprime.mpr hnz)
      simpa [Int.gcd, Nat.Coprime] using cg
    have h := allAgree (ZMod.unitOfCoprime a hc)
    unfold agrees at h; simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast] at h
    rw [sym_congr (Nat.mod_modEq a n), hj, Int.cast_neg, Int.cast_one] at h
    let proj := ZMod.castHom (show m ∣ n from hm ▸ dvd_mul_left _ _) (ZMod m)
    have h' := congrArg proj h
    simp only [map_pow, map_natCast, map_neg, map_one] at h'
    rw [(ZMod.natCast_eq_natCast_iff a 1 m).mpr ham, Nat.cast_one, one_pow] at h'
    exact (ZMod.neg_one_eq_one_iff.mp h'.symm).elim (by omega) hn2

/-- **At most half the units pass the Euler–Jacobi test at an odd composite.**
Let $n>1$ be odd and composite. Twice the number of invertible residue classes passing the
trial is at most the number of units. Thus a uniform unit detects compositeness with probability
at least one half; nonunit bases are rejected by the initial gcd check.

Source: Arora and Barak, 8 January 2007 draft, §7.2.1, p. 118,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the source's half-unit bound. The
proper-subgroup proof treats both a repeated prime factor and a coprime complementary factor. -/
theorem twice_passing_le {n : ℕ} [NeZero n] (hn : 1 < n) (odd : Odd n) (hnp : ¬n.Prime) :
    2 * (univ.filter (fun u : (ZMod n)ˣ ↦ accepts n (u : ZMod n).val)).card ≤
      Fintype.card (ZMod n)ˣ := by
  classical
  let S := univ.filter (fun u : (ZMod n)ˣ ↦ accepts n (u : ZMod n).val)
  have mem (u : (ZMod n)ˣ) : u ∈ S ↔ u ∈ group n := by
    change u ∈ S ↔ agrees n u
    simp only [S, mem_filter, mem_univ, true_and, accepts, decide_eq_true_eq,
      ZMod.natCast_zmod_val, agrees]
    exact and_iff_right (ZMod.val_coe_unit_coprime u)
  let e : ↥S ≃ group n := Equiv.subtypeEquivRight mem
  have hcard : S.card = Nat.card (group n) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_congr e
  change 2 * S.card ≤ _
  rw [hcard, ← Nat.card_eq_fintype_card, ← (group n).index_mul_card]
  exact Nat.mul_le_mul_right _ ((group n).one_lt_index_of_ne_top (proper hn odd hnp))

/-- **Independent uniform bases miss an odd composite with probability at most two to minus k.**
For odd composite $n>1$, draw $k$ bases uniformly and independently from the full interval
$1,\ldots,n-1$, not just from the units. The number of ordered sequences on which every base
passes, multiplied by $2^k$, is at most $(n-1)^k$. With zero trials there is one empty sequence.

Source: Arora and Barak, 8 January 2007 draft, §7.2.1, p. 118,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source samples from the full interval
and notes that repetition amplifies detection. This counts sequences, including nonunits. -/
theorem repeated_bound {n : ℕ} (hn : 1 < n) (odd : Odd n) (hnp : ¬n.Prime) (k : ℕ) :
    let passing := (Ico 1 n).filter (fun a ↦ accepts n a)
    2 ^ k * Fintype.card (Fin k → ↥passing) ≤ (n - 1) ^ k := by
  let _ : NeZero n := ⟨by omega⟩
  intro passing
  let units := univ.filter (fun u : (ZMod n)ˣ ↦ accepts n (u : ZMod n).val)
  let u (a : ↥passing) := ZMod.unitOfCoprime a.val (of_decide_eq_true (mem_filter.mp a.prop).2).1
  have val (a : ↥passing) : ((u a : (ZMod n)ˣ) : ZMod n).val = a.val := by
    rw [show ((u a : (ZMod n)ˣ) : ZMod n) = a.val from rfl,
      ZMod.val_natCast_of_lt (mem_Ico.mp (mem_filter.mp a.prop).1).2]
  let pack (a : ↥passing) : ↥units := ⟨u a, mem_filter.mpr ⟨mem_univ _, by
    rw [val]; exact (mem_filter.mp a.prop).2⟩⟩
  have inj : Function.Injective pack := by
    intro a b h; apply Subtype.ext
    simpa only [pack, val] using congrArg (fun z : ↥units ↦ (z.val : ZMod n).val) h
  have bound : passing.card ≤ units.card := by simpa using Fintype.card_le_of_injective pack inj
  have half : 2 * units.card ≤ n.totient := by
    rw [← ZMod.card_units_eq_totient]; exact twice_passing_le hn odd hnp
  have htot := Nat.totient_lt n hn
  simpa [Fintype.card_pi_const, mul_pow] using Nat.pow_le_pow_left
    (show 2 * passing.card ≤ n - 1 by omega) k

end NumberTheory.EulerJacobi
