/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaussianResidueCardinality
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open scoped NumberTheorySymbols
noncomputable section

private lemma coord_lt {a b p : ℕ} (_ha : 0 < a) (hb : 0 < b) (h : a ^ 2 + b ^ 2 = p) : a < p := by
  nlinarith [Nat.le_self_pow (by decide : 2≠0) a,sq_pos_of_pos hb]

private lemma mod4 {a b p : ℕ} (ha : Odd a) (hb : Even b) (h : a ^ 2 + b ^ 2 = p) : p%4 = 1 := by
  rcases ha with ⟨x,rfl⟩; rcases hb with ⟨y,rfl⟩; subst p
  rw [show (2*x+1)^2+(y+y)^2 = 4*(x^2+x+y^2)+1 by ring]; omega

private lemma smallSymbol {a b p : ℕ} [Fact p.Prime] (ha : Odd a) (hb : Even b)
    (bp : 0 < b) (h : a ^ 2 + b ^ 2 = p) : legendreSym p a = 1 := by
  have ap := ha.pos
  have cop := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt ap (coord_lt ap bp h))
  have d := Nat.gcd_dvd_left b a
  have d' := Nat.gcd_dvd_right b a
  have dp : b.gcd a ∣ p := h ▸ dvd_add (d'.trans (dvd_pow_self a (by decide)))
    (d.trans (dvd_pow_self b (by decide)))
  have g : b.gcd a=1 := Nat.eq_one_of_dvd_one (cop ▸ Nat.dvd_gcd dp d')
  rw [jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.quadratic_reciprocity_one_mod_four' ha (mod4 ha hb h)]
  calc jacobiSym p a = jacobiSym ((b:ℤ)^2) a := by
        apply jacobiSym.mod_left'; rw [← h]; push_cast; simp [pow_two,Int.add_emod]
       _ = 1 := jacobiSym.sq_one' (by simpa using g)

private lemma dotRec {a b c d p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hne : p ≠ l)
    (oa : Odd a) (eb : Even b) (oc : Odd c) (ed : Even d)
    (hp : a ^ 2 + b ^ 2 = p) (hl : c ^ 2 + d ^ 2 = l) :
    legendreSym p (a * c + b * d) = legendreSym l (a * c + b * d) := by
  let t := a*c+b*d; let s : ℤ := (a:ℤ)*d-(b:ℤ)*c
  have ot : Odd t := (oa.mul oc).add_even (eb.mul_right _)
  have id : (p:ℤ)*l = (t:ℤ)^2+s^2 := by dsimp [t,s]; rw [← hp,← hl]; push_cast; ring
  have cop : s.gcd t=1 := by
    by_contra bad
    obtain ⟨q,hq,hdv⟩ := Nat.exists_prime_and_dvd bad
    have ds := hdv.trans (Nat.gcd_dvd_left s.natAbs t)
    have dt := hdv.trans (Nat.gcd_dvd_right s.natAbs t)
    have qs : (q:ℤ) ∣ s := Int.natCast_dvd.mpr ds
    have qt : (q:ℤ) ∣ t := by exact_mod_cast dt
    have qq : q^2 ∣ p*l := by
      exact_mod_cast (id ▸ dvd_add (pow_dvd_pow_of_dvd qt 2) (pow_dvd_pow_of_dvd qs 2) :
        (q:ℤ)^2 ∣ (p:ℤ)*l)
    rcases hq.dvd_mul.mp ((dvd_pow_self q (by decide : 2≠0)).trans qq) with e|e
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (Fact.out : p.Prime)).mp e; subst q
      rw [sq,Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos] at qq
      exact hne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp qq)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (Fact.out : l.Prime)).mp e; subst q
      rw [sq,mul_comm p l,Nat.mul_dvd_mul_iff_left (Fact.out : l.Prime).pos] at qq
      exact hne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp qq).symm
  have prod : jacobiSym p t * jacobiSym l t = 1 := by
    rw [← jacobiSym.mul_left,jacobiSym.mod_left' (a₂ := s^2)
      (by rw [id]; simp [pow_two,Int.add_emod])]
    exact jacobiSym.sq_one' cop
  change legendreSym p (t:ℤ) = legendreSym l (t:ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.quadratic_reciprocity_one_mod_four' ot (mod4 oa eb hp),
    jacobiSym.quadratic_reciprocity_one_mod_four' ot (mod4 oc ed hl)]
  rcases jacobiSym.trichotomy (p:ℤ) t with e|e|e <;> rw [e] at prod ⊢ <;> omega

/-- In the quotient by a split Gaussian prime the image of i is the ratio of its coordinates. -/
private lemma reduction (c d l : ℕ) [Fact l.Prime] (cp : 0 < c) (dp : 0 < d)
    (hl : c ^ 2 + d ^ 2 = l) :
    ∃ e : (GaussianInt ⧸ Ideal.span {(⟨c,d⟩ : GaussianInt)}) ≃+* ZMod l,
      ∀ z : GaussianInt, e (Ideal.Quotient.mk _ z) = z.re + z.im * ((d : ZMod l)/c) := by
  let t : ZMod l := d/c
  have nc : (c : ZMod l)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt cp (coord_lt cp dp hl)
  have eq : (c:ZMod l)^2+(d:ZMod l)^2=0 := by
    exact_mod_cast (hl ▸ ZMod.natCast_self l : ((c^2+d^2:ℕ):ZMod l)=0)
  let f : GaussianInt →+* ZMod l := Zsqrtd.lift ⟨t,by
    dsimp [t]; push_cast; field_simp; linear_combination eq⟩
  have zero : f (⟨c,d⟩ : GaussianInt)=0 := by
    change ((c:ℤ):ZMod l)+((d:ℤ):ZMod l)*t=0
    dsimp [t]; push_cast; field_simp; linear_combination eq
  let g := Ideal.Quotient.lift (Ideal.span {(⟨c,d⟩ : GaussianInt)}) f
    (fun _ hx ↦ (show Ideal.span {(⟨c,d⟩ : GaussianInt)} ≤ RingHom.ker f from
      (Ideal.span_singleton_le_iff_mem _).mpr zero) hx)
  have sur : Function.Surjective g := fun z ↦
    ⟨(z.val:GaussianInt ⧸ _),by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  have card := GaussianInt.card_quotient_span (⟨c,d⟩ : GaussianInt)
  simp only [Int.natAbs_natCast,hl] at card
  have : Finite (GaussianInt ⧸ Ideal.span {(⟨c,d⟩ : GaussianInt)}) :=
    Nat.finite_of_card_ne_zero (card ▸ (Fact.out : l.Prime).ne_zero)
  exact ⟨RingEquiv.ofBijective g ((Nat.bijective_iff_surjective_and_card g).mpr
    ⟨sur,card.trans (Nat.card_zmod l).symm⟩),fun _ ↦ rfl⟩

private lemma character {c d l : ℕ} [Fact l.Prime] (oc : Odd c) (ed : Even d) (dp : 0 < d)
    (hl : c ^ 2 + d ^ 2 = l) (a b : ℕ) :
    quadraticChar (ZMod l) ((a : ZMod l) + b * ((d : ZMod l) / c)) =
      legendreSym l (a * c + b * d) := by
  have nc : (c : ZMod l)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt oc.pos (coord_lt oc.pos dp hl)
  have ch : quadraticChar (ZMod l) (c:ZMod l)=1 := by
    simpa [legendreSym] using smallSymbol oc ed dp hl
  change _ = quadraticChar (ZMod l) _; push_cast
  rw [show (a:ZMod l)*c+b*d=((a:ZMod l)+b*(d/c))*c by field_simp,map_mul,ch,mul_one]

/-- **Reciprocal quadratic characters at split Gaussian primes use the same dot product.**
Let $p=a^2+b^2$ and $\ell=c^2+d^2$ be distinct primes with $a,c$ odd and $b,d$ even and positive,
and put $\pi=a+bi$, $\rho=c+di$. Identifying $\mathbb Z[i]/(\pi)$ with $\mathbb F_p$ by $i\mapsto
b/a$, and $\mathbb Z[i]/(\rho)$ with $\mathbb F_\ell$ by $i\mapsto d/c$, the quadratic characters of
$\pi$ modulo $\rho$ and of $\rho$ modulo $\pi$ are $\left(\frac{ac+bd}{\ell}\right)$ and
$\left(\frac{ac+bd}{p}\right)$, and these are equal.

Source: Franz Lemmermeyer, Bilkent *Algebraic Number Theory*, Fall 2005, §2.4, eq. (2.1),
printed p. 24 (PDF p. 20), <http://www.fen.bilkent.edu.tr/~franz/ant/ant1-6.pdf#page=20>.
The identification of the residue fields is taken as known; the equality uses Jacobi reciprocity. -/
public theorem gaussian_prime_pair_dot_product (a b c d p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (pl : p ≠ l) (oa : Odd a) (eb : Even b) (pb : 0 < b) (oc : Odd c) (ed : Even d) (pd : 0 < d)
    (hp : a ^ 2 + b ^ 2 = p) (hl : c ^ 2 + d ^ 2 = l) :
    let π : GaussianInt := ⟨a,b⟩; let ρ : GaussianInt := ⟨c,d⟩
    ∃ (e : (GaussianInt ⧸ Ideal.span {π}) ≃+* ZMod p)
      (f : (GaussianInt ⧸ Ideal.span {ρ}) ≃+* ZMod l),
      (∀ z : GaussianInt, e (Ideal.Quotient.mk _ z) = z.re + z.im * ((b : ZMod p)/a)) ∧
      (∀ z : GaussianInt, f (Ideal.Quotient.mk _ z) = z.re + z.im * ((d : ZMod l)/c)) ∧
      quadraticChar (ZMod l) (f (Ideal.Quotient.mk _ π)) = legendreSym l (a * c + b * d) ∧
      quadraticChar (ZMod p) (e (Ideal.Quotient.mk _ ρ)) = legendreSym p (a * c + b * d) ∧
      legendreSym p (a * c + b * d) = legendreSym l (a * c + b * d) := by
  obtain ⟨e,he⟩ := reduction a b p oa.pos pb hp
  obtain ⟨f,hf⟩ := reduction c d l oc.pos pd hl
  refine ⟨e,f,he,hf,?_,?_,dotRec pl oa eb oc ed hp hl⟩
  · rw [hf]; simpa using character oc ed pd hl a b
  · rw [he]; simpa only [Int.cast_natCast,
      mul_comm (c:ℤ) (a:ℤ),mul_comm (d:ℤ) (b:ℤ)] using character oa eb pb hp c d

/-- **Two dot-product tests of opposite Gaussian quadratic character.**
For $(1+2i,3+2i)$, $(7/5)=(7/13)=-1$; for $(1+4i,5+2i)$, $(13/17)=(13/29)=1$.

Source: The pairs are derived illustrations of Lemmermeyer, Bilkent *Algebraic Number Theory*,
Fall 2005, §2.4, formula (2.1), <http://www.fen.bilkent.edu.tr/~franz/ant/ant1-6.pdf#page=20>. -/
public theorem gaussian_pair_dot_product_examples :
    jacobiSym (1 * 3 + 2 * 2) 5 = -1 ∧ jacobiSym (1 * 3 + 2 * 2) 13 = -1 ∧
    jacobiSym (1 * 5 + 4 * 2) 17 = 1 ∧ jacobiSym (1 * 5 + 4 * 2) 29 = 1 := by norm_num

end
end MetaMathlibExt
