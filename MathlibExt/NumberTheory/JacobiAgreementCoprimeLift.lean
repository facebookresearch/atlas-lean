/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Lifting the Jacobi kernel into the Jacobi agreement set

For odd `n` and prime divisors `p` and `p'` of `n` with `p` coprime to `n / p`, every unit
of Jacobi symbol one modulo `n / p` lifts to a unit modulo `n` whose Jacobi symbol agrees
with its Legendre symbol modulo `p'`. When `p = p'` we lift with residue one modulo `p`;
otherwise we prescribe the sign modulo `p` to match the sign already fixed modulo `p'`.

## References

* Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to the
  Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, pp. 1–17,
  Lemma 28 (statement on p. 10, proof on pp. 10–11).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Paul/paul4.pdf
-/

namespace MetaMathlibExt

/-- **Jacobi kernel set.** `S(n)` consists of the units `x` of `ZMod n` for which the Jacobi
symbol of `x.val` modulo `n` is one. For positive `n`, `x.val` is the least nonnegative
representative. -/
@[expose] public def jacobiOneSet (n : ℕ) : Set (ZMod n) :=
  {x : ZMod n | IsUnit x ∧ jacobiSym ((x.val : ℕ) : ℤ) n = 1}

/-- **Jacobi agreement set.** `L(n;p)` consists of the units `x` of `ZMod n` for which the Jacobi
symbols of `x.val` modulo `n` and modulo `p` agree. -/
@[expose] public def jacobiEqSet (n p : ℕ) : Set (ZMod n) :=
  {x : ZMod n | IsUnit x ∧ jacobiSym ((x.val : ℕ) : ℤ) n = jacobiSym ((x.val : ℕ) : ℤ) p}

/-- **Membership in the Jacobi kernel set.** A residue `x` modulo `n` belongs precisely when
it is a unit and `x.val` has Jacobi symbol one modulo `n`. -/
public theorem mem_jacobiOneSet_iff {n : ℕ} {x : ZMod n} :
    x ∈ jacobiOneSet n ↔ IsUnit x ∧ jacobiSym x.val n = 1 := Iff.rfl

/-- **Membership in the Jacobi agreement set.** A residue `x` modulo `n` belongs precisely when
it is a unit and the Jacobi symbols of `x.val` modulo `n` and modulo `p` agree. -/
public theorem mem_jacobiEqSet_iff {n p : ℕ} {x : ZMod n} :
    x ∈ jacobiEqSet n p ↔ IsUnit x ∧ jacobiSym x.val n = jacobiSym x.val p := Iff.rfl

/-- **Lifting the Jacobi kernel into the Jacobi agreement set.** Let $n$ be an odd natural number
and let $p$, $p'$ be prime divisors of $n$ with $p$ coprime to $n' = n/p$. For a residue $x$ modulo
$N$ and an odd $m$, write $(x/m)$ for the Jacobi symbol $(a/m)$ of the representative
$0 \le a < N$ of $x$. Let $U(m)$ be the group of units of $\mathbb{Z}_m = \mathbb{Z}/m\mathbb{Z}$,
let $S(n') = \{y \in U(n') : (y/n') = 1\}$ and $L(n;p') = \{x \in U(n) : (x/n) = (x/p')\}$, and
let $f_{n,n'} : \mathbb{Z}_n \to \mathbb{Z}_{n'}$ be reduction modulo $n'$. Then
$S(n') \subseteq f_{n,n'}(L(n;p'))$: every $y \in S(n')$ equals $f_{n,n'}(x)$ for some
$x \in L(n;p')$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Lemma 28
(`jis-2024-24.1.7-lem-28`). -/
public theorem jacobi_kernel_subset_image_jacobi_eq_legendre (n p p' : ℕ) (hn : Odd n)
    (hp : p.Prime) (hp' : p'.Prime) (hpn : p ∣ n) (hp'n : p' ∣ n)
    (hcop : Nat.Coprime p (n / p)) (y : ZMod (n / p)) (hy : y ∈ jacobiOneSet (n / p)) :
    ∃ x ∈ jacobiEqSet n p', ZMod.castHom (Nat.div_dvd_of_dvd hpn) (ZMod (n / p)) x = y := by
  obtain ⟨hyu, hyJ⟩ := mem_jacobiOneSet_iff.mp hy
  have hm : n / p * p = n := Nat.div_mul_cancel hpn
  have : NeZero n := ⟨hn.pos.ne'⟩
  have : NeZero (n / p) := ⟨(Nat.div_ne_zero_iff_of_dvd hpn).mpr ⟨hn.pos.ne', hp.ne_zero⟩⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (n / p * p) := ⟨hm.trans_ne hn.pos.ne'⟩
  -- Choose the residue modulo `p` before applying CRT.
  obtain ⟨z, hz, hsign⟩ : ∃ z : ZMod p, IsUnit z ∧
      ∀ a : ℕ, a ≡ z.val [MOD p] → a ≡ y.val [MOD n / p] →
        jacobiSym z.val p = jacobiSym a p' := by
    by_cases h : p = p'
    · subst p'
      exact ⟨1, isUnit_one, fun _ ha _ ↦ (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr ha)).symm⟩
    · have hp'm : p' ∣ n / p := ((hp'.dvd_mul).mp (hm.symm ▸ hp'n)).resolve_right
        (fun hdiv ↦ h ((Nat.prime_dvd_prime_iff_eq hp' hp).mp hdiv).symm)
      have hycop : Nat.Coprime y.val (n / p) := by
        simpa only [IsUnit.unit_spec] using ZMod.val_coe_unit_coprime hyu.unit
      have hycop' : (y.val : ℤ).gcd p' = 1 := by
        simpa only [Int.gcd_natCast_natCast] using hycop.coprime_dvd_right hp'm
      obtain ⟨z, hz, hJ⟩ : ∃ z : ZMod p, IsUnit z ∧ jacobiSym z.val p = jacobiSym y.val p' := by
        rcases jacobiSym.eq_one_or_neg_one hycop' with hJ | hJ
        · refine ⟨1, isUnit_one, ?_⟩
          rw [hJ, ZMod.val_one'' hp.ne_one, Nat.cast_one, jacobiSym.one_left]
        · have : Fact p.Prime := ⟨hp⟩
          obtain ⟨z, hnonsq⟩ := FiniteField.exists_nonsquare
            ((ZMod.ringChar_zmod_n p).trans_ne (hn.ne_two_of_dvd_nat hpn))
          have hneg : jacobiSym z.val p = -1 := by
            apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
            simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hnonsq
          refine ⟨z, isUnit_iff_ne_zero.mpr ?_, hneg.trans hJ.symm⟩
          rintro rfl
          exact hnonsq ⟨0, by simp⟩
      exact ⟨z, hz, fun _ _ ha ↦ hJ.trans
        (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (ha.of_dvd hp'm))).symm⟩
  let e := ZMod.chineseRemainder hcop.symm
  let w := e.symm (y, z)
  have hw : ((w.val : ZMod (n / p)), (w.val : ZMod p)) = (y, z) := by
    calc
      _ = e (w.val : ZMod (n / p * p)) := (map_natCast e w.val).symm
      _ = (y, z) := by rw [ZMod.natCast_zmod_val, e.apply_symm_apply]
  let x := ZMod.ringEquivCongr hm w
  have hxval : x.val = w.val := ZMod.ringEquivCongr_val hm w
  have hxy : x.val ≡ y.val [MOD n / p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [hxval, ZMod.natCast_zmod_val]
    exact congrArg Prod.fst hw
  have hxz : x.val ≡ z.val [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [hxval, ZMod.natCast_zmod_val]
    exact congrArg Prod.snd hw
  refine ⟨x, mem_jacobiEqSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · have hyz : IsUnit (y, z) := Prod.isUnit_iff.mpr ⟨hyu, hz⟩
    exact (hyz.map e.symm.toRingHom).map (ZMod.ringEquivCongr hm).toRingHom
  · have hmul := jacobiSym.mul_right (x.val : ℤ) (n / p) p
    rw [hm] at hmul
    rw [hmul, jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hxy), hyJ, one_mul,
      jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hxz)]
    exact hsign _ hxz hxy
  · rw [ZMod.castHom_apply, ZMod.cast_eq_val, (ZMod.natCast_eq_natCast_iff ..).mpr hxy,
      ZMod.natCast_zmod_val]

end MetaMathlibExt
