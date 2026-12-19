/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

/-!
# A fourth-power obstruction to rational points on a quartic twist

## References

* J. S. Milne, *Elliptic Curves*, second edition, Chapter IV, §8.
-/

namespace Rat
private lemma primitive_obstruction (p : ℕ) [hp : Fact p.Prime] (h8 : p % 8 = 1)
    (r t s : ℤ) (cop : Nat.Coprime r.natAbs t.natAbs) (eqn : t ^ 4 - p * r ^ 4 = 2 * s ^ 2) :
    ∃ u : ZMod p, u^4=2 := by
  have po : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have cop' (q : ℕ) (hq : q.Prime) (hr : (q:ℤ) ∣ r) (ht : (q:ℤ) ∣ t) : False :=
    Nat.not_coprime_of_dvd_of_dvd hq.one_lt (Int.natCast_dvd.mp hr) (Int.natCast_dvd.mp ht) cop
  have sp : ¬(p:ℤ) ∣ s := by
    rintro ⟨a,ha⟩; have H : (p:ℤ) ∣ t^4 := ⟨r^4+2*p*a^2,by rw [ha] at eqn; linear_combination eqn⟩
    have pp := Nat.prime_iff_prime_int.mp hp.out
    obtain ⟨b,hb⟩ := pp.dvd_of_dvd_pow H
    have eq2 : r^4=p*(p^2*b^4-2*a^2) := by
      apply mul_left_cancel₀ po; rw [hb,ha] at eqn; linear_combination -eqn
    exact cop' p hp.out (pp.dvd_of_dvd_pow ⟨_,eq2⟩) ⟨b,hb⟩
  have nzs : s.natAbs ≠ 0 := by intro e; apply sp; exact Int.natCast_dvd.mpr (e ▸ dvd_zero p)
  have factors (q : ℕ) (hq : q.Prime) (hs : q ∣ s.natAbs) : IsSquare (q : ZMod p) := by
    by_cases h2 : q=2
    · subst q; exact (ZMod.exists_sq_eq_two_iff (by omega : p≠2)).mpr (Or.inl h8)
    let : Fact q.Prime := ⟨hq⟩
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p%4=1) h2).mpr
    have H := congrArg (fun z : ℤ => (z : ZMod q)) eqn
    have z : (s:ZMod q)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.natCast_dvd.mpr hs)
    push_cast at H; rw [z] at H
    have nr : (r:ZMod q) ≠ 0 := by
      intro e; rw [e] at H
      have zt : (t:ZMod q)=0 := by simpa using H
      exact cop' q hq ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zt)
    refine ⟨((t:ZMod q)/r)^2,?_⟩; field_simp [nr]; linear_combination -H
  have sqprod (l : List ℕ) (h : ∀ q ∈ l, IsSquare (q:ZMod p)) : IsSquare (l.prod:ZMod p) := by
    induction l with
    | nil => simp
    | cons a l ih => simpa only [List.prod_cons,Nat.cast_mul] using
        (h a (List.mem_cons_self ..)).mul (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
  have hsquare := sqprod s.natAbs.primeFactorsList (fun q hq =>
    factors q (Nat.prime_of_mem_primeFactorsList hq)
      ((Nat.mem_primeFactorsList_iff_dvd nzs (Nat.prime_of_mem_primeFactorsList hq)).mp hq))
  rw [Nat.prod_primeFactorsList nzs] at hsquare
  obtain ⟨u,hu⟩ := hsquare
  have nc : (s:ZMod p)≠0 := fun e => sp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
  have Hs : (s:ZMod p)^2=u^4 := by
    have HH : ((s.natAbs:ℕ):ℤ)^2=s^2 := by rw [Int.natCast_natAbs]; exact sq_abs _
    have HH' := congrArg (fun z : ℤ => (z:ZMod p)) HH
    simp only [Int.cast_pow,Int.cast_natCast] at HH'; rw [←HH',hu]; ring
  have nu : u≠0 := by intro e; rw [e,zero_pow (by decide : 4≠0)] at Hs; exact pow_ne_zero 2 nc Hs
  have modp := congrArg (fun z : ℤ => (z:ZMod p)) eqn
  push_cast at modp; simp only [ZMod.natCast_self,zero_mul,sub_zero,Hs] at modp
  refine ⟨(t:ZMod p)/u,?_⟩; rw [div_pow,div_eq_iff (pow_ne_zero _ nu)]; exact modp

/-- **A quartic twist with no rational affine point.**
Let $p$ be a prime that is $1$ modulo $8$, and suppose that $2$ is not a fourth power
modulo $p$. Then the affine equation $y^2=2-2px^4$ has no solution in rational numbers.
This assertion is about affine points, not points on the singular plane model at infinity.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), 2021, Chapter IV, §8, pp. 144–146; the rational obstruction is proved on p. 146. -/
public theorem quartic_nonresidue_twist_no_rational_point (p : ℕ) [Fact p.Prime] (hp : p % 8 = 1)
    (h4 : ¬ ∃ u : ZMod p, u ^ 4 = 2) : ¬ ∃ x y : ℚ, y ^ 2 = 2 - 2 * p * x ^ 4 := by
  rintro ⟨x,y,eqn⟩
  let r := x.num; let t : ℤ := x.den
  have tn : (t:ℚ)≠0 := by dsimp [t]; exact_mod_cast x.den_nz
  have H : IsSquare ((2*(t^4-p*r^4):ℤ):ℚ) := by
    refine ⟨y*t^2,?_⟩
    have E : (r:ℚ)/(t:ℚ)=x := x.num_div_den
    rw [←E] at eqn; push_cast; field_simp [tn] at eqn; linear_combination -eqn
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp H
  have div : (2:ℤ) ∣ w*w := by rw [←hw]; exact dvd_mul_right ..
  have even : (2:ℤ) ∣ w := (Int.prime_two.dvd_mul.mp div).elim id id
  obtain ⟨s,hs⟩ := even
  have z : t^4-p*r^4 = 2*s^2 := by rw [hs] at hw; linarith only [hw,show (2*s)*(2*s)=4*s^2 by ring]
  exact h4 (primitive_obstruction p hp r t s (by simpa [r,t] using x.reduced) z)

end Rat
