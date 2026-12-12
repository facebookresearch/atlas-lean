/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime
import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.GroupTheory.Index
import MathlibExt.NumberTheory.DirichletCharacter.JacobiCharacter

/-!
# Euler witnesses for odd composite numbers

## References

* Keith Conrad, [*The Solovay–Strassen test*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/solovaystrassen.pdf),
  October 6, 2026, §3, Theorem 3.1 (pp. 2–3) and Corollary 3.2 (pp. 3–4).
-/

namespace MetaMathlibExt

private theorem exists_eulerWitness_of_squarefree {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hs : Squarefree n) :
    ∃ a : ℤ, 1 ≤ a ∧ a < n ∧ a.gcd n = 1 ∧ ¬ a ^ ((n - 1) / 2) ≡ jacobiSym a n [ZMOD n] := by
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hpm := Nat.coprime_of_squarefree_mul hs
  have hm : 1 < m := by
    by_contra! h
    interval_cases m <;> simp_all
  have hmodd := ho.of_dvd_nat (dvd_mul_left m p)
  have hp₂ := ho.ne_two_of_dvd_nat (dvd_mul_right p m)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare ((ZMod.ringChar_zmod_n p).trans_ne hp₂)
  -- Prescribe a nonsquare at p and 1 at its entire complementary factor.
  let a := Nat.chineseRemainder hpm b.val 1
  have hap : (a.val : ℤ) ≡ (b.val : ℤ) [ZMOD p] := Int.natCast_modEq_iff.mpr a.prop.1
  have ham : (a.val : ℤ) ≡ 1 [ZMOD m] := by exact_mod_cast Int.natCast_modEq_iff.mpr a.prop.2
  have hJ : jacobiSym a.val (p * m) = -1 := by
    rw [jacobiSym.mul_right' _ hp.ne_zero (by omega), jacobiSym.mod_left' hap,
      jacobiSym.mod_left' ham, jacobiSym.one_left, mul_one]
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa using hb
  have hcop : (a.val : ℤ).gcd (p * m : ℕ) = 1 := by
    have : NeZero (p * m) := ⟨by positivity⟩
    by_contra h
    have := jacobiSym.eq_zero_iff_not_coprime.mpr h
    omega
  have hpos : a.val ≠ 0 := by
    intro h
    simp [h] at hcop
    omega
  refine ⟨a.val, by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hpos, ?_, hcop, ?_⟩
  · exact_mod_cast Nat.chineseRemainder_lt_mul hpm b.val 1 hp.ne_zero (by omega)
  · intro he
    -- Reduction modulo m would identify 1 and -1; m is odd and greater than 1.
    rw [hJ] at he
    have he' := he.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left m p))
    have hh : (1 : ℤ) ≡ -1 [ZMOD m] := by
      simpa using (ham.pow ((p * m - 1) / 2)).symm.trans he'
    have h := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hh.symm
    simp only [Int.cast_neg, Int.cast_one, ZMod.neg_one_eq_one_iff] at h
    exact h.elim (by omega) (by have := Nat.odd_iff.mp hmodd; omega)

/-- **Coprime Euler witness.** For every odd composite integer $n>1$, some integer $a$ with
$1\le a<n$ and $\gcd(a,n)=1$ satisfies $a^{(n-1)/2}\not\equiv (a/n)\pmod n$, where
$(a/n)$ is the Jacobi symbol.

Source: Keith Conrad, *The Solovay–Strassen test*, §3, Theorem 3.1, pp. 2–3. -/
public theorem exists_coprime_eulerWitness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime) :
    ∃ a : ℤ, 1 ≤ a ∧ a < n ∧ a.gcd n = 1 ∧ ¬ a ^ ((n - 1) / 2) ≡ jacobiSym a n [ZMOD n] := by
  by_contra! hall
  -- If every reduced base passes, squaring its congruence gives the Fermat test.
  have hC : n.IsCarmichael := by
    refine ⟨by have := Nat.odd_iff.mp ho; omega, hc, fun b hb ↦ ?_⟩
    have hr : (b % n).Coprime n := (ZMod.coprime_mod_iff_coprime ..).mpr hb
    have hr₀ : b % n ≠ 0 := by
      intro h
      simp [h, Nat.Coprime] at hr
      omega
    have hg : ((b % n : ℕ) : ℤ).gcd n = 1 := by simpa only [Int.gcd_natCast_natCast] using hr
    have he := hall (b % n : ℕ) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr₀)
      (by exact_mod_cast Nat.mod_lt b (by omega : 0 < n)) hg
    have hs := he.pow 2
    rw [← pow_mul, show (n - 1) / 2 * 2 = n - 1 by have := Nat.odd_iff.mp ho; omega,
      jacobiSym.sq_one hg] at hs
    apply (Nat.probablePrime_iff_zmod_one n (by rintro rfl; simp at hr₀)).mpr
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hs
  obtain ⟨a, ha, han, hcop, hbad⟩ := exists_eulerWitness_of_squarefree hn ho hc hC.squarefree
  exact hbad (hall a ha han hcop)

-- Reduce the integral values of the Jacobi character modulo n.
private def jacobiMod (n : ℕ) [NeZero n] : (ZMod n)ˣ →* ZMod n where
  toFun u := (jacobiSym (u : ZMod n).val n : ZMod n)
  map_one' := by
    have h : (jacobiSym (1 : ZMod n).val n : ℂ) = 1 :=
      (DirichletCharacter.jacobiCharacter n).map_one
    have h' : jacobiSym (1 : ZMod n).val n = 1 := by exact_mod_cast h
    simp only [Units.val_one, h', Int.cast_one]
  map_mul' u v := by
    have h : (jacobiSym ((u : ZMod n) * v).val n : ℂ) =
        (jacobiSym (u : ZMod n).val n : ℂ) * (jacobiSym (v : ZMod n).val n : ℂ) :=
      (DirichletCharacter.jacobiCharacter n).map_mul _ _
    have h' : jacobiSym ((u : ZMod n) * v).val n =
        jacobiSym (u : ZMod n).val n * jacobiSym (v : ZMod n).val n := by exact_mod_cast h
    simp only [Units.val_mul, h', Int.cast_mul]

private def eulerSubgroup (n : ℕ) [NeZero n] : Subgroup (ZMod n)ˣ :=
  ((powMonoidHom ((n - 1) / 2)).comp (Units.coeHom (ZMod n))).eqLocus (jacobiMod n)

private theorem mem_eulerSubgroup_iff {n : ℕ} [NeZero n] {u : (ZMod n)ˣ} {a : ℤ}
    (hu : (u : ZMod n) = a) :
    u ∈ eulerSubgroup n ↔ a ^ ((n - 1) / 2) ≡ jacobiSym a n [ZMOD n] := by
  change (u : ZMod n) ^ _ = (jacobiSym (u : ZMod n).val n : ZMod n) ↔ _
  rw [hu, ZMod.val_intCast, ← jacobiSym.mod_left, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow]

open scoped Classical in
/-- **Strict half bound for Euler nonwitnesses.** For an odd composite integer $n>1$, let $A$
be the integers $1\le a<n$ with $\gcd(a,n)=1$ and $a^{(n-1)/2}\equiv (a/n)\pmod n$,
where $(a/n)$ is the Jacobi symbol. Then $2|A|<n-1$.

Source: Keith Conrad, *The Solovay–Strassen test*, §3, Corollary 3.2, pp. 3–4. -/
public theorem two_mul_card_eulerNonwitnesses_lt {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) :
    2 * ((Finset.Ico (1 : ℤ) n).filter (fun a ↦ IsEulerPseudoprime a n)).card < n - 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  let H := eulerSubgroup n
  have hproper : H ≠ ⊤ := by
    obtain ⟨a, -, -, hg, ha⟩ := exists_coprime_eulerWitness hn ho hc
    let u := ZMod.unitOfIsCoprime a (Int.isCoprime_iff_gcd_eq_one.mpr hg)
    intro h
    have hu : u ∈ H := h.symm ▸ Subgroup.mem_top u
    exact ha ((mem_eulerSubgroup_iff (u := u) (a := a) rfl).mp hu)
  -- Map the nonwitness representatives injectively to the equalizer of the power and character.
  let S := (Finset.Ico (1 : ℤ) n).filter (fun a ↦ IsEulerPseudoprime a n)
  have hS (a : S) : a.val ∈ Finset.Ico (1 : ℤ) n ∧ a.val.gcd n = 1 ∧
      a.val ^ ((n - 1) / 2) ≡ jacobiSym a.val n [ZMOD n] := by
    obtain ⟨hi, _, _, _, hg, he⟩ := Finset.mem_filter.mp a.prop
    exact ⟨hi, hg, he⟩
  let f (a : S) : H :=
    let u := ZMod.unitOfIsCoprime a.val (Int.isCoprime_iff_gcd_eq_one.mpr (hS a).2.1)
    ⟨u, (mem_eulerSubgroup_iff (u := u) (a := a.val) rfl).mpr (hS a).2.2⟩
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
  calc
    2 * S.card ≤ H.index * Nat.card H := Nat.mul_le_mul (H.one_lt_index_of_ne_top hproper) hle
    _ = Nat.card (ZMod n)ˣ := H.index_mul_card
    _ < n - 1 := by
      rw [Nat.card_eq_fintype_card]
      exact lt_of_le_of_ne (Nat.card_units_zmod_lt_sub_one hn)
        (mt (Nat.prime_iff_card_units n).mpr hc)

end MetaMathlibExt
