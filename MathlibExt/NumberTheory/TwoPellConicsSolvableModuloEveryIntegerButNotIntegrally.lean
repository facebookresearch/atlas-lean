/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Int.Order.Lemmas
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Two Pell obstructions invisible to every integer modulus -/

namespace MetaMathlibExt

private lemma minimal {D N : ℤ} (H : ∃ x y : ℤ, x ^ 2 - D * y ^ 2 = N) :
    ∃ X Y : ℤ, 0≤X ∧ 0≤Y ∧ X^2-D*Y^2=N ∧ ∀ x y : ℤ, x^2-D*y^2=N → Y≤|y| := by
  classical
  let P (n : ℕ) := ∃ x y : ℤ, x^2-D*y^2=N ∧ y.natAbs=n
  have h : ∃ n, P n := by obtain ⟨x,y,e⟩ := H; exact ⟨_,x,y,e,rfl⟩
  obtain ⟨x,y,e,hY⟩ := Nat.find_spec h
  refine ⟨|x|,|y|,abs_nonneg _,abs_nonneg _,by simpa only [sq_abs] using e,?_⟩
  intro a b eq; rw [← Int.natCast_natAbs,← Int.natCast_natAbs,hY]
  exact_mod_cast Nat.find_min' h (show P b.natAbs from ⟨a,b,eq,rfl⟩)

private lemma no37 : ¬∃ x y : ℤ, x^2-37*y^2=11 := by
  intro H; obtain ⟨x,y,X,Y,E,M⟩ := minimal H
  have bound : y≤3 := by
    by_contra! L; have Y1 : 4≤y := by omega
    have Y2 : (4:ℤ)^2≤y^2 := (sq_le_sq₀ (by decide) Y).mpr Y1
    have lo : 72*y<12*x := (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
      nlinarith only [E,Y2])
    have hi : 12*x<74*y := (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
      nlinarith only [E,Y2])
    have e : (73*x-444*y)^2-37*(73*y-12*x)^2=11 := by linear_combination E
    have m := M _ _ e; have lt : |73*y-12*x|<y := abs_lt.mpr ⟨by omega,by omega⟩
    omega
  have cert : ∀ j : Fin 4, let t := 37*j.val^2+11; t.sqrt^2≠t := by decide +kernel
  let j : Fin 4 := ⟨y.toNat,by omega⟩
  have eq : 37*j.val^2+11=x.toNat^2 := by
    change 37*y.toNat^2+11=x.toNat^2; zify; simp only [Int.toNat_of_nonneg X,Int.toNat_of_nonneg Y]
    linarith
  have h := cert j; dsimp only at h; rw [eq,Nat.sqrt_eq'] at h; exact h rfl

private lemma no194 : ¬∃ x y : ℤ, x^2-194*y^2=-1 := by
  intro H; obtain ⟨x,y,X,Y,E,M⟩ := minimal H
  have bound : y≤0 := by
    by_contra! L; have Y1 : 1≤y := by omega
    have Y2 : (1:ℤ)^2≤y^2 := (sq_le_sq₀ (by decide) Y).mpr Y1
    have lo : 194*y<14*x := (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
      nlinarith only [E,Y2])
    have hi : 14*x<196*y := (sq_lt_sq₀ (by positivity) (by positivity)).mp (by
      nlinarith only [E,Y2])
    have e : (195*x-2716*y)^2-194*(195*y-14*x)^2=-1 := by linear_combination E
    have m := M _ _ e; have lt : |195*y-14*x|<y := abs_lt.mpr ⟨by omega,by omega⟩
    omega
  have : y=0 := by omega
  subst y; nlinarith [sq_nonneg x]

private lemma patch (m : ℕ) (hm : m ≠ 0) (D N : ℤ)
    (h : ∀ p e : ℕ, p.Prime → 0<e → ∃ x y : ZMod (p^e), x^2-D*y^2=N) :
    ∃ x y : ZMod m, x^2-D*y^2=N := by
  classical
  let E := ZMod.equivPi m hm
  have H (p : ↥m.primeFactors) := h p.val (m.factorization p) (Nat.prime_of_mem_primeFactors p.2)
    ((Nat.prime_of_mem_primeFactors p.2).factorization_pos_of_dvd hm
      (Nat.dvd_of_mem_primeFactors p.2))
  choose x y eq using H; refine ⟨E.symm x,E.symm y,E.injective ?_⟩
  simp only [map_sub,map_pow,map_mul,map_intCast,E.apply_symm_apply]
  funext p; exact eq p
private lemma rationalWitness {n q : ℕ} {D N a b : ℤ} (h : IsUnit (q : ZMod n))
    (eq : a ^ 2 - D * b ^ 2 = N * (q : ℤ) ^ 2) : ∃ x y : ZMod n, x^2-D*y^2=N := by
  let v : ZMod n := (q:ZMod n)⁻¹
  have V : (q:ZMod n)*v=1 := ZMod.mul_inv_of_unit _ h
  refine ⟨a*v,b*v,?_⟩
  have E := congrArg (Int.castRingHom (ZMod n)) eq
  simp only [map_sub,map_pow,map_mul,Int.coe_castRingHom,Int.cast_natCast] at E; calc
    _ = ((a:ZMod n)^2-D*(b:ZMod n)^2)*v^2 := by ring
    _ = (N:ZMod n)*((q:ZMod n)*v)^2 := by rw [E]; ring
    _ = _ := by rw [V]; ring

/-- **Two integral Pell obstructions persist despite solvability at every modulus.**
The equation $x^2-37y^2=11$ has no integer solution, and neither has $x^2-194y^2=-1$. The
rational points $(9/2,1/2)$ and $(32/3,5/3)$ satisfy $x^2-37y^2=11$, and $(13/5,1/5)$ and
$(5/13,1/13)$ satisfy $x^2-194y^2=-1$. For every natural number $m\ge 2$, each of the
congruences $x^2-37y^2\equiv 11$ and $x^2-194y^2\equiv -1 \pmod m$ has a solution.

Source: K. Conrad, [*Pell’s equation, II*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf),
Examples 4.5–4.6 and the discussion after Example 4.8, pp. 9–10. The prime-power assembly
of the modular witnesses is derived here. -/
public theorem two_pell_conics_solvable_modulo_every_integer_but_not_integrally :
    (¬∃ x y : ℤ, x^2-37*y^2=11) ∧ (¬∃ x y : ℤ, x^2-194*y^2= -1) ∧
    ((9/2:ℚ)^2-37*(1/2)^2=11 ∧ (32/3:ℚ)^2-37*(5/3)^2=11) ∧
    ((13/5:ℚ)^2-194*(1/5)^2= -1 ∧ (5/13:ℚ)^2-194*(1/13)^2= -1) ∧
    ∀ m : ℕ, 2≤m → (∃ x y : ZMod m, x^2-37*y^2=11) ∧ ∃ x y : ZMod m, x^2-194*y^2= -1 := by
  refine ⟨no37,no194,by norm_num,by norm_num,?_⟩; intro m hm; constructor
  · suffices H : ∃ x y : ZMod m, x^2-(37:ℤ)*y^2=(11:ℤ) by simpa using H
    apply patch m (by omega); intro p e hp he
    by_cases h : p∣2
    · have E := (Nat.dvd_prime Nat.prime_two).mp h; have : p=2 := E.resolve_left hp.ne_one
      subst p; exact rationalWitness ((ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two he).mpr
        (by decide : ¬2∣3)) (by decide : 32^2-37*5^2=(11:ℤ)*3^2)
    · exact rationalWitness ((ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr h)
        (by decide : 9^2-37*1^2=(11:ℤ)*2^2)
  · suffices H : ∃ x y : ZMod m, x^2-(194:ℤ)*y^2=(-1:ℤ) by simpa using H
    apply patch m (by omega); intro p e hp he
    by_cases h : p∣5
    · have E := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h
      have : p=5 := E.resolve_left hp.ne_one; subst p
      exact rationalWitness ((ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 5) he).mpr
        (by decide : ¬5∣13)) (by decide : 5^2-194*1^2=(-1:ℤ)*13^2)
    · exact rationalWitness ((ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr h)
        (by decide : 13^2-194*1^2=(-1:ℤ)*5^2)

end MetaMathlibExt
