/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.ThueLemma
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Split primes represented by the ordinary integer norm form of five

## References

* F. Lemmermeyer, [*Algebraic Number Theory*, Midterm 2 solutions](http://www.fen.bilkent.edu.tr/~franz/ant/m2a.pdf),
  Fall 2005, problem 3, p. 2.
-/

namespace MetaMathlibExt
private lemma integral_coords (a b : ℤ) : ∃ x y : ℤ, x^2-5*y^2=a^2+a*b-b^2 := by
  have aux (u v : ℤ) (hv : Even v) : ∃ x y : ℤ, x^2-5*y^2=u^2+u*v-v^2 := by
    obtain ⟨y,rfl⟩ := hv; exact ⟨u+y,y,by ring⟩
  by_cases hb : Even b; · exact aux a b hb
  by_cases ha : Even a
  · obtain ⟨x,y,he⟩ := aux (a+b) (a+2*b) (by rw [Int.even_iff] at *; omega)
    exact ⟨x,y,by linear_combination he⟩
  · obtain ⟨x,y,he⟩ := aux (2*a-b) (b-a) (by rw [Int.even_iff] at *; omega)
    exact ⟨x,y,by linear_combination he⟩

/-- **Every prime congruent to one or minus one modulo five is an integral norm.**
For any rational prime $p$ with $p\equiv1$ or $4\pmod5$, there exist ordinary integers
$x,y$ such that $p=x^2-5y^2$. The representation has positive signed norm; it does not
merely represent $\pm p$ or allow half-integral coordinates.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, Midterm 2 solutions](http://www.fen.bilkent.edu.tr/~franz/ant/m2a.pdf),
problem 3(a–c), p. 2, proves this representation for primes congruent to $\pm1$ modulo five. -/
public theorem split_primes_integer_norm_sqrt_five {p : ℕ} (hp : p.Prime)
    (hm : p % 5 = 1 ∨ p % 5 = 4) : ∃ x y : ℤ, (p:ℤ)=x^2-5*y^2 := by
  let : Fact p.Prime := ⟨hp⟩; let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp₂ : p ≠ 2 := by rintro rfl; omega
  have hsq : IsSquare ((p:ℕ):ZMod 5) := by
    have hv := ZMod.val_natCast 5 p
    rcases hm with h|h
    · exact ⟨1,ZMod.val_injective _ (by rw [hv,h]; decide)⟩
    · exact ⟨2,ZMod.val_injective _ (by rw [hv,h]; decide)⟩
  obtain ⟨s,hs⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=p)
    (by decide) hp₂).mp hsq
  have h2 : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0; rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  let r := (s-1)/2
  have hroot : r^2+r-1=0 := by
    dsimp [r]; field_simp; norm_num at hs; linear_combination -hs
  have hr : r≠0 := by intro hh; simp [hh] at hroot
  have hcop : Nat.Coprime r.val p := (hp.coprime_iff_not_dvd.mpr (fun h ↦
    hr (by simpa using (ZMod.natCast_eq_zero_iff r.val p).mpr h))).symm
  obtain ⟨a,b,ha0,ha,hb0,hb,hcon⟩ := thue_lemma_general r.val p
    (by exact_mod_cast hp.one_lt) (by change r.val.gcd p=1; exact hcop.gcd_eq_one)
  let Q := a^2+a*b-b^2
  have hr' : (a:ZMod p)=r*b := by
    have H := (ZMod.intCast_eq_intCast_iff a ((r.val:ℤ)*b) p).mpr hcon
    simpa using H
  have hd : (p:ℤ) ∣ Q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd Q p).mp; dsimp [Q]; push_cast; rw [hr']
    linear_combination (b:ZMod p)^2*hroot
  have bounds (x : ℤ) (hx : |(x:ℝ)|<Real.sqrt ((p:ℤ):ℝ)) : x^2<(p:ℤ) := by
    have h : (|x|:ℝ)^2 < (Real.sqrt p)^2 := by
      apply sq_lt_sq' <;> push_cast at hx <;> first | exact hx | linarith [abs_nonneg (x:ℝ)]
    rw [sq_abs,Real.sq_sqrt (by positivity)] at h; exact_mod_cast h
  have hA := bounds a ha; have hB := bounds b hb
  have hq : Q ≠ 0 := by
    intro h; have he : (2*a+b)^2=5*b^2 := by dsimp [Q] at h; linear_combination 4*h
    have hn : (b:ℚ)≠0 := by exact_mod_cast (abs_pos.mp hb0)
    have hs' : IsSquare (5:ℚ) := ⟨(2*a+b)/b,by field_simp; exact_mod_cast he.symm⟩
    exact (by norm_num : ¬IsSquare (5:ℚ)) hs'
  obtain ⟨k,hk⟩ := hd
  have hl : -(2*(p:ℤ))<Q ∧ Q<2*(p:ℤ) := by
    dsimp [Q]; constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]
  have hK : k=1 ∨ k= -1 := by
    by_contra! H; have hp0 : (0:ℤ)<p := by exact_mod_cast hp.pos
    by_cases h : k=0; · simp [h] at hk; contradiction
    rcases (show k≤ -2 ∨ 2≤k by omega) with he|he
    · nlinarith [mul_nonneg hp0.le (show 0≤ -2-k by omega)]
    · nlinarith [mul_nonneg hp0.le (show 0≤k-2 by omega)]
  rcases hK with rfl|rfl
  · obtain ⟨x,y,h⟩ := integral_coords a b
    exact ⟨x,y,by dsimp [Q] at hk; linear_combination h.symm-hk⟩
  · obtain ⟨x,y,h⟩ := integral_coords b (a+b); refine ⟨x,y,?_⟩
    dsimp [Q] at hk; linear_combination hk-h

end MetaMathlibExt
