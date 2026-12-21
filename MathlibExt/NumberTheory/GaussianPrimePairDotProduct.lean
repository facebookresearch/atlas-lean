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

private lemma mod4Z {a b : ℤ} {p : ℕ} (ha : Odd a) (hb : Even b) (h : (p : ℤ) = a ^ 2 + b ^ 2) :
    p % 4 = 1 := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (p : ℤ) = 4 * k + 1 := ⟨x ^ 2 + x + y ^ 2, by rw [h]; ring⟩
  omega

private lemma symbol_natAbs {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) (x : ℤ) :
    legendreSym p x = legendreSym p (x.natAbs : ℤ) := by
  have two : p ≠ 2 := by omega
  rcases Int.natAbs_eq x with h | h
  · conv_lhs => rw [h]
  · conv_lhs => rw [h, show -(x.natAbs : ℤ) = (-1) * x.natAbs by ring, legendreSym.mul,
      legendreSym.at_neg_one two, ZMod.χ₄_nat_one_mod_four h4, one_mul]

private lemma natAbs_sum {a b : ℤ} {p : ℕ} (h : (p : ℤ) = a ^ 2 + b ^ 2) :
    a.natAbs ^ 2 + b.natAbs ^ 2 = p := by
  have : ((a.natAbs ^ 2 + b.natAbs ^ 2 : ℕ) : ℤ) = p := by
    push_cast [Int.natCast_natAbs, sq_abs]; exact h.symm
  exact_mod_cast this

private lemma smallSymbolZ {a b : ℤ} {p : ℕ} [Fact p.Prime] (ha : Odd a) (hb : Even b)
    (h : (p : ℤ) = a ^ 2 + b ^ 2) : legendreSym p a = 1 := by
  have hn := natAbs_sum h
  have bp : 0 < b.natAbs := by
    rcases Nat.eq_zero_or_pos b.natAbs with z | z
    · exfalso
      have pr := (Fact.out : p.Prime)
      rw [z, zero_pow (by decide), add_zero] at hn
      rcases pr.eq_one_or_self_of_dvd a.natAbs (hn ▸ dvd_pow_self _ (by decide)) with e | e
      · rw [e] at hn; simp at hn; exact pr.one_lt.ne' hn.symm
      · rw [e] at hn; nlinarith [pr.two_le]
    · exact z
  rw [symbol_natAbs (mod4Z ha hb h)]
  exact smallSymbol (Int.natAbs_odd.mpr ha) (Int.natAbs_even.mpr hb) bp hn

private lemma coord_ne_zero {c d : ℤ} {l : ℕ} [Fact l.Prime] (oc : Odd c)
    (hl : (l : ℤ) = c ^ 2 + d ^ 2) : (c : ZMod l) ≠ 0 := by
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rintro ⟨k, hk⟩
  have k0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; subst hk; simp at oc
  have two := (Fact.out : l.Prime).two_le
  have l2 : (2 : ℤ) ≤ l := by exact_mod_cast two
  have kk : 1 ≤ k ^ 2 := by nlinarith [sq_pos_of_ne_zero k0, Int.one_le_abs k0, sq_abs k]
  have big : (l : ℤ) ^ 2 ≤ c ^ 2 := by
    rw [hk, mul_pow]; nlinarith [sq_nonneg (l : ℤ)]
  nlinarith [sq_nonneg d]

private lemma characterZ {c d : ℤ} {l : ℕ} [Fact l.Prime] (nc : (c : ZMod l) ≠ 0)
    (ch : legendreSym l c = 1) (a b : ℤ) :
    quadraticChar (ZMod l) ((a : ZMod l) + b * ((d : ZMod l) / c)) =
      legendreSym l (a * c + b * d) := by
  have chq : quadraticChar (ZMod l) (c : ZMod l) = 1 := by simpa [legendreSym] using ch
  change _ = quadraticChar (ZMod l) _; push_cast
  rw [show (a : ZMod l) * c + b * d = ((a : ZMod l) + b * (d / c)) * c by field_simp, map_mul,
    chq, mul_one]

private lemma dotCore {T : ℕ} {s : ℤ} {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hne : p ≠ l)
    (ot : Odd T) (p4 : p % 4 = 1) (l4 : l % 4 = 1) (id : (p : ℤ) * l = (T : ℤ) ^ 2 + s ^ 2) :
    legendreSym p T = legendreSym l T := by
  have cop : s.gcd T = 1 := by
    by_contra bad
    obtain ⟨q, hq, hdv⟩ := Nat.exists_prime_and_dvd bad
    have ds := hdv.trans (Nat.gcd_dvd_left s.natAbs T)
    have dt := hdv.trans (Nat.gcd_dvd_right s.natAbs T)
    have qs : (q : ℤ) ∣ s := Int.natCast_dvd.mpr ds
    have qt : (q : ℤ) ∣ T := by exact_mod_cast dt
    have qq : q ^ 2 ∣ p * l := by
      exact_mod_cast (id ▸ dvd_add (pow_dvd_pow_of_dvd qt 2) (pow_dvd_pow_of_dvd qs 2) :
        (q : ℤ) ^ 2 ∣ (p : ℤ) * l)
    rcases hq.dvd_mul.mp ((dvd_pow_self q (by decide : 2 ≠ 0)).trans qq) with e | e
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (Fact.out : p.Prime)).mp e; subst q
      rw [sq, Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos] at qq
      exact hne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp qq)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (Fact.out : l.Prime)).mp e; subst q
      rw [sq, mul_comm p l, Nat.mul_dvd_mul_iff_left (Fact.out : l.Prime).pos] at qq
      exact hne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp qq).symm
  have prod : jacobiSym p T * jacobiSym l T = 1 := by
    rw [← jacobiSym.mul_left, jacobiSym.mod_left' (a₂ := s ^ 2)
      (by rw [id]; simp [pow_two, Int.add_emod])]
    exact jacobiSym.sq_one' cop
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.quadratic_reciprocity_one_mod_four' ot p4,
    jacobiSym.quadratic_reciprocity_one_mod_four' ot l4]
  rcases jacobiSym.trichotomy (p : ℤ) T with e | e | e <;> rw [e] at prod ⊢ <;> omega

private lemma dotZ {a b c d : ℤ} {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (hne : p ≠ l)
    (oa : Odd a) (eb : Even b) (oc : Odd c) (ed : Even d)
    (hp : (p : ℤ) = a ^ 2 + b ^ 2) (hl : (l : ℤ) = c ^ 2 + d ^ 2) :
    legendreSym p (a * c + b * d) = legendreSym l (a * c + b * d) := by
  have p4 := mod4Z oa eb hp; have l4 := mod4Z oc ed hl
  have ot : Odd (a * c + b * d) := (oa.mul oc).add_even (eb.mul_right _)
  rw [symbol_natAbs p4, symbol_natAbs l4]
  refine dotCore (s := a * d - b * c) hne (Int.natAbs_odd.mpr ot) p4 l4 ?_
  rw [Int.natCast_natAbs, sq_abs, hp, hl]; ring

/-- In the quotient by a split Gaussian prime the image of i is the ratio of its coordinates. -/
private lemma reductionZ (c d : ℤ) (l : ℕ) [Fact l.Prime] (nc : (c : ZMod l) ≠ 0)
    (hl : (l : ℤ) = c ^ 2 + d ^ 2) :
    ∃ e : (GaussianInt ⧸ Ideal.span {(⟨c, d⟩ : GaussianInt)}) ≃+* ZMod l,
      ∀ z : GaussianInt, e (Ideal.Quotient.mk _ z) = z.re + z.im * ((d : ZMod l) / c) := by
  let t : ZMod l := d / c
  have eq : (c : ZMod l) ^ 2 + (d : ZMod l) ^ 2 = 0 := by
    have h : (((c ^ 2 + d ^ 2 : ℤ)) : ZMod l) = 0 := by rw [← hl]; simp
    push_cast at h; exact h
  let f : GaussianInt →+* ZMod l := Zsqrtd.lift ⟨t, by
    dsimp [t]; push_cast; field_simp; linear_combination eq⟩
  have zero : f (⟨c, d⟩ : GaussianInt) = 0 := by
    change (c : ZMod l) + (d : ZMod l) * t = 0
    dsimp [t]; field_simp; linear_combination eq
  let g := Ideal.Quotient.lift (Ideal.span {(⟨c, d⟩ : GaussianInt)}) f
    (fun _ hx ↦ (show Ideal.span {(⟨c, d⟩ : GaussianInt)} ≤ RingHom.ker f from
      (Ideal.span_singleton_le_iff_mem _).mpr zero) hx)
  have sur : Function.Surjective g := fun z ↦
    ⟨(z.val : GaussianInt ⧸ _), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have card := GaussianInt.card_quotient_span (⟨c, d⟩ : GaussianInt)
  rw [show (⟨c, d⟩ : GaussianInt).re = c from rfl, show (⟨c, d⟩ : GaussianInt).im = d from rfl,
    natAbs_sum hl] at card
  have : Finite (GaussianInt ⧸ Ideal.span {(⟨c, d⟩ : GaussianInt)}) :=
    Nat.finite_of_card_ne_zero (card ▸ (Fact.out : l.Prime).ne_zero)
  exact ⟨RingEquiv.ofBijective g ((Nat.bijective_iff_surjective_and_card g).mpr
    ⟨sur, card.trans (Nat.card_zmod l).symm⟩), fun _ ↦ rfl⟩

/-- **Reciprocal quadratic characters at split Gaussian primes use the same dot product.**
Let $p=a^2+b^2$ and $\ell=c^2+d^2$ be distinct primes with integers $a,c$ odd and $b,d$ even,
and put $\pi=a+bi$, $\rho=c+di$. Identifying $\mathbb Z[i]/(\pi)$ with $\mathbb F_p$ by $i\mapsto
b/a$, and $\mathbb Z[i]/(\rho)$ with $\mathbb F_\ell$ by $i\mapsto d/c$, the quadratic characters of
$\pi$ modulo $\rho$ and of $\rho$ modulo $\pi$ are $\left(\frac{ac+bd}{\ell}\right)$ and
$\left(\frac{ac+bd}{p}\right)$, and these are equal.

Source: Franz Lemmermeyer, Bilkent *Algebraic Number Theory*, Fall 2005, §2.4, eq. (2.1),
printed p. 24 (PDF p. 20), <http://www.fen.bilkent.edu.tr/~franz/ant/ant1-6.pdf#page=20>.
The identification of the residue fields is taken as known; the equality uses Jacobi reciprocity. -/
public theorem gaussian_prime_pair_dot_product (a b c d : ℤ) (p l : ℕ) [Fact p.Prime]
    [Fact l.Prime] (pl : p ≠ l) (oa : Odd a) (eb : Even b) (oc : Odd c) (ed : Even d)
    (hp : (p : ℤ) = a ^ 2 + b ^ 2) (hl : (l : ℤ) = c ^ 2 + d ^ 2) :
    let π : GaussianInt := ⟨a, b⟩; let ρ : GaussianInt := ⟨c, d⟩
    ∃ (e : (GaussianInt ⧸ Ideal.span {π}) ≃+* ZMod p)
      (f : (GaussianInt ⧸ Ideal.span {ρ}) ≃+* ZMod l),
      (∀ z : GaussianInt, e (Ideal.Quotient.mk _ z) = z.re + z.im * ((b : ZMod p) / a)) ∧
      (∀ z : GaussianInt, f (Ideal.Quotient.mk _ z) = z.re + z.im * ((d : ZMod l) / c)) ∧
      quadraticChar (ZMod l) (f (Ideal.Quotient.mk _ π)) = legendreSym l (a * c + b * d) ∧
      quadraticChar (ZMod p) (e (Ideal.Quotient.mk _ ρ)) = legendreSym p (a * c + b * d) ∧
      legendreSym p (a * c + b * d) = legendreSym l (a * c + b * d) := by
  have na := coord_ne_zero oa hp; have nc := coord_ne_zero oc hl
  obtain ⟨e, he⟩ := reductionZ a b p na hp
  obtain ⟨f, hf⟩ := reductionZ c d l nc hl
  refine ⟨e, f, he, hf, ?_, ?_, dotZ pl oa eb oc ed hp hl⟩
  · rw [hf]; exact characterZ nc (smallSymbolZ oc ed hl) a b
  · rw [he]; rw [mul_comm a c, mul_comm b d]; exact characterZ na (smallSymbolZ oa eb hp) c d

/-- **Two dot-product tests of opposite Gaussian quadratic character.**
For $(1+2i,3+2i)$, $(7/5)=(7/13)=-1$; for $(1+4i,5+2i)$, $(13/17)=(13/29)=1$.

Source: The pairs are derived illustrations of Lemmermeyer, Bilkent *Algebraic Number Theory*,
Fall 2005, §2.4, formula (2.1), <http://www.fen.bilkent.edu.tr/~franz/ant/ant1-6.pdf#page=20>. -/
public theorem gaussian_pair_dot_product_examples :
    jacobiSym (1 * 3 + 2 * 2) 5 = -1 ∧ jacobiSym (1 * 3 + 2 * 2) 13 = -1 ∧
    jacobiSym (1 * 5 + 4 * 2) 17 = 1 ∧ jacobiSym (1 * 5 + 4 * 2) 29 = 1 := by norm_num

end
end MetaMathlibExt
