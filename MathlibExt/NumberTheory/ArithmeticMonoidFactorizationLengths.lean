/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Factorization lengths in arithmetic monoids

## References

* P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
  author's draft, Chapter 10, Exercises 3–4, p. 101.
-/

namespace MetaMathlibExt
open Finset

/-- **The noncoprime arithmetic monoid.**
For a natural modulus $m$, this multiplicative monoid consists of one and the positive
integers having a common prime factor with $m$.

Source: posed as an exercise in P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
author's draft, Chapter 10, Exercise 3, p. 101. -/
@[expose] public def noncoprimeMonoid (m : ℕ) : Submonoid ℕ where
  carrier := {n | n = 1 ∨ 0 < n ∧ ¬n.Coprime m}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl|⟨ha,ha'⟩) (rfl|⟨hb,hb'⟩) <;> simp_all [Nat.coprime_mul_iff_left]

/-- **The multiples arithmetic monoid.**
For a natural modulus $m$, this multiplicative monoid consists of one and the positive
multiples of $m$.

Source: posed as an exercise in P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
author's draft, Chapter 10, Exercise 4, p. 101. -/
@[expose] public def multiplesMonoid (m : ℕ) : Submonoid ℕ where
  carrier := {n | n = 1 ∨ 0 < n ∧ m ∣ n}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl|⟨ha,ha'⟩) (rfl|⟨hb,hb'⟩)
    · exact Or.inl rfl
    · exact Or.inr (by simpa using And.intro hb hb')
    · exact Or.inr (by simpa using And.intro ha ha')
    · exact Or.inr ⟨Nat.mul_pos ha hb,ha'.mul_right b⟩

private lemma unit_iff {S : Submonoid ℕ} (a : S) : IsUnit a ↔ a.val = 1 := by
  constructor
  · intro h; exact Nat.isUnit_iff.mp (h.map S.subtype)
  · intro h; exact (show a = 1 from Subtype.ext h) ▸ isUnit_one

private abbrev weight (m n : ℕ) := ∑ p ∈ m.primeFactors, n.factorization p
private lemma wmul (m : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    weight m (a * b) = weight m a + weight m b := by
  simp [weight,Nat.factorization_mul ha.ne' hb.ne',sum_add_distrib]
private lemma wp {m p : ℕ} (hm : 1 < m) (hp : p.Prime) :
    weight m p = if p ∣ m then 1 else 0 := by
  simp [weight,Finsupp.single_apply,Nat.mem_primeFactors,hp,show m≠0 by omega]
private lemma wpos {m n : ℕ} (hm : 1 < m) (hn : 0 < n) : 0 < weight m n ↔ ¬n.Coprime m := by
  rw [Nat.Prime.not_coprime_iff_dvd]; constructor
  · contrapose!; intro h
    apply le_of_eq; apply sum_eq_zero; intro p hpm
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hpm
    exact Nat.factorization_eq_zero_of_not_dvd (fun hpn ↦ h p hp hpn hd)
  · rintro ⟨p,hp,hpn,hpm⟩
    exact (hp.factorization_pos_of_dvd hn.ne' hpn).trans_le
      (single_le_sum_of_canonicallyOrdered (Nat.mem_primeFactors.mpr ⟨hp,hpm,by omega⟩))
private lemma npos {m : ℕ} (a : noncoprimeMonoid m) : 0 < a.val :=
  a.property.elim (fun h ↦ h ▸ Nat.zero_lt_one) And.left
private lemma nweight {m : ℕ} (hm : 1 < m) (a : noncoprimeMonoid m) (h : ¬IsUnit a) :
    0 < weight m a.val :=
  (wpos hm (npos a)).2 ((a.property.resolve_left (fun hh ↦ h ((unit_iff a).2 hh))).2)
private lemma atom_one {m : ℕ} (hm : 1 < m) (a : noncoprimeMonoid m) (h : weight m a.val = 1) :
    Irreducible a := by
  refine ⟨fun hu ↦ ?_,?_⟩
  · rw [unit_iff] at hu; simp [hu,weight] at h
  · intro b c he; by_contra! H
    have hb := nweight hm b H.1; have hc := nweight hm c H.2
    have he' : a.val = b.val * c.val := congrArg Subtype.val he
    rw [he',wmul _ (npos b) (npos c)] at h; omega
private lemma split_prime {m : ℕ} (hm : 1 < m) (a : noncoprimeMonoid m) (ha : 1 < weight m a.val) :
    ∃ b c : noncoprimeMonoid m, a = b * c ∧ weight m b.val = 1 ∧ 0 < weight m c.val := by
  obtain ⟨p,hp,hpa,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp ((wpos hm (npos a)).1 (by omega))
  obtain ⟨k,hk⟩ := hpa
  have hkp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ npos a)
  have hwp : weight m p = 1 := by rw [wp hm hp,ite_eq_left hpm]
  have hwk : 0 < weight m k := by rw [hk,wmul m hp.pos hkp,hwp] at ha; omega
  exact ⟨⟨p,Or.inr ⟨hp.pos,(wpos hm hp.pos).1 (by omega)⟩⟩,
    ⟨k,Or.inr ⟨hkp,(wpos hm hkp).1 hwk⟩⟩,Subtype.ext hk,hwp,hwk⟩
private lemma w_atom {m : ℕ} (hm : 1 < m) {a : noncoprimeMonoid m} (h : Irreducible a) :
    weight m a.val = 1 := by
  have hp := nweight hm a h.not_isUnit
  by_contra! H; obtain ⟨b,c,he,hb,hc⟩ := split_prime hm a (by omega)
  rcases h.isUnit_or_isUnit he with h|h
  · rw [unit_iff] at h; simp [weight,h] at hb
  · rw [unit_iff] at h; simp [weight,h] at hc

/-- **Common factorization length in the noncoprime monoid.**
Let $m>1$ be a natural modulus. Each element $a$ of the noncoprime monoid is a product of
irreducibles, with the empty product allowed. Every list of irreducibles with product $a$ has
length $\sum_{p\mid m}v_p(a)$, over distinct prime divisors $p$ of $m$, where $v_p(a)$ is the
exponent of $p$ in $a$.

Source: posed as an exercise in P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
author's draft, Chapter 10, Exercise 3 (Banister, Chaika, Chapman and Meyerson), p. 101.
The explicit length formula is derived here by counting these prime factors with multiplicity. -/
public theorem noncoprime_monoid_factorization_length {m : ℕ} (hm : 1 < m)
    (a : noncoprimeMonoid m) :
    (∃ L : List (noncoprimeMonoid m), L.prod = a ∧ ∀ x ∈ L, Irreducible x) ∧
      ∀ L : List (noncoprimeMonoid m), L.prod = a → (∀ x ∈ L, Irreducible x) →
        L.length = ∑ p ∈ m.primeFactors, a.val.factorization p := by
  constructor
  · suffices ∀ k (b : noncoprimeMonoid m), weight m b.val = k →
        ∃ L : List (noncoprimeMonoid m), L.prod = b ∧ ∀ x ∈ L, Irreducible x by exact this _ a rfl
    intro k; induction k with
    | zero =>
      intro b hb
      rcases b.property with h|h
      · exact ⟨[],Subtype.ext h.symm,by simp⟩
      · have := (wpos hm h.1).2 h.2; omega
    | succ k ih =>
      intro b hb; by_cases hk : k = 0
      · exact ⟨[b],by simp,by simpa using atom_one hm b (by omega)⟩
      obtain ⟨p,c,he,hp,hc⟩ := split_prime hm b (by omega)
      have H : b.val = p.val * c.val := congrArg Subtype.val he
      rw [H,wmul _ (npos p) (npos c),hp] at hb
      obtain ⟨L,hL,hA⟩ := ih c (by omega)
      exact ⟨p::L,by rw [List.prod_cons,hL,he],by simpa using And.intro (atom_one hm p hp) hA⟩
  · rintro L rfl hL; induction L with
    | nil => simp
    | cons x L ih =>
      have h₁ := w_atom hm (hL x (by simp))
      have h₂ := ih (fun y hy ↦ hL y (by simp [hy]))
      change L.length = weight m L.prod.val at h₂
      change L.length + 1 = weight m (x.val * L.prod.val)
      rw [wmul _ (npos x) (npos L.prod),h₁,← h₂]; omega

/-- **Distinct irreducible factorizations in the noncoprime monoid.**
For every natural modulus $m>1$, two lists of irreducibles in the noncoprime monoid have the
same product without being permutations of one another. This is not a difference of lengths.

Source: posed as an exercise in P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
author's draft, Chapter 10, Exercise 3, p. 101. -/
public theorem noncoprime_monoid_nonunique {m : ℕ} (hm : 1 < m) :
    ∃ L M : List (noncoprimeMonoid m), L.prod = M.prod ∧ ¬L.Perm M ∧
      (∀ a ∈ L, Irreducible a) ∧ ∀ a ∈ M, Irreducible a := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨q,hq,hQ⟩ := Nat.exists_infinite_primes (m + 1)
  have hP : weight m p = 1 := by rw [wp hm hp,ite_eq_left hd]
  have hnq : ¬ q ∣ m := fun h ↦ by have := Nat.le_of_dvd (by omega : 0 < m) h; omega
  have hQ₀ : weight m q = 0 := by rw [wp hm hQ,ite_eq_right hnq]
  have hpos := hp.pos; have hpos' := hQ.pos
  let b : ℕ := p * q; let c : ℕ := b * q
  have hb : weight m b = 1 := by rw [show b = p * q from rfl,wmul m hpos hpos',hP,hQ₀]
  have hc : weight m c = 1 := by
    rw [show c = b * q from rfl,wmul m (Nat.mul_pos hpos hpos') hpos',hb,hQ₀]
  let mk (v : ℕ) (hv : 0 < v) (h : weight m v = 1) : noncoprimeMonoid m :=
    ⟨v,Or.inr ⟨hv,(wpos hm hv).1 (by omega)⟩⟩
  let P := mk p hpos hP; let B := mk b (Nat.mul_pos hpos hpos') hb
  let C := mk c (Nat.mul_pos (Nat.mul_pos hpos hpos') hpos') hc
  have neq : P ≠ B := by
    intro hh; have h : p = p * q := congrArg Subtype.val hh
    have := Nat.mul_lt_mul_of_pos_left hQ.one_lt hpos; omega
  have he : [P,C].prod = [B,B].prod := Subtype.ext (by
    change p * (p * q * q * 1) = p * q * (p * q * 1); ring)
  refine ⟨[P,C],[B,B],he,?_,?_,?_⟩
  · intro H; have h := H.mem_iff.mp (show P ∈ [P,C] by simp); simp [neq] at h
  · simpa using And.intro (atom_one hm P hP) (atom_one hm C hc)
  · simpa using atom_one hm B hb

private lemma mpos {m : ℕ} (a : multiplesMonoid m) : 0 < a.val :=
  a.property.elim (fun h ↦ h ▸ Nat.zero_lt_one) And.left

private lemma mult_atom {m : ℕ} (a : multiplesMonoid m) (ha : 1 < a.val)
    (hn : ¬ m * m ∣ a.val) : Irreducible a := by
  refine ⟨fun h ↦ (by have := (unit_iff a).1 h; omega),?_⟩
  intro b c H; by_contra! he
  have hb := (b.property.resolve_left (fun h ↦ he.1 ((unit_iff b).2 h))).2
  have hc := (c.property.resolve_left (fun h ↦ he.2 ((unit_iff c).2 h))).2
  have hval : a.val = b.val * c.val := congrArg Subtype.val H
  apply hn; rw [hval]; exact Nat.mul_dvd_mul hb hc

private def mult_elt (m k : ℕ) (hm : 0 < m) (hk : 0 < k) : multiplesMonoid m :=
  ⟨m * k,Or.inr ⟨Nat.mul_pos hm hk,dvd_mul_right ..⟩⟩
private lemma mult_irr {m k : ℕ} (hm : 1 < m) (hk : 0 < k) (hn : ¬m ∣ k) :
    Irreducible (mult_elt m k (by omega) hk) := by
  apply mult_atom
  · change 1 < m * k; have := Nat.le_mul_of_pos_right m hk; omega
  · exact fun h ↦ hn (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < m) h)

/-- **A short factorization for every positive multiple.**
Let $m$ be a positive integer divisible by two distinct primes. In the monoid consisting of
one and the positive multiples of $m$, every element has a factorization into at most two
irreducibles. The empty list is a factorization of one.

Source: posed as an exercise in P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
author's draft, Chapter 10, Exercise 4, p. 101. The explicit bound of two is derived here. -/
public theorem multiples_monoid_short_factorization {m p q : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) (a : multiplesMonoid m) :
    ∃ L : List (multiplesMonoid m), L.prod = a ∧ L.length ≤ 2 ∧ ∀ x ∈ L, Irreducible x := by
  have hm' : 1 < m := hp.one_lt.trans_le (Nat.le_of_dvd hm hpm)
  by_cases h1 : a.val = 1
  · exact ⟨[],Subtype.ext h1.symm,by simp,by simp⟩
  have hap := mpos a
  by_cases h : m * m ∣ a.val
  · obtain ⟨k,hk⟩ := h
    have hkp : k ≠ 0 := by intro H; simp [H] at hk; omega
    obtain ⟨e,t,hpt,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hkp p hp.ne_one
    have ht : 0 < t := by by_contra! H; exact hpt (by simp [show t = 0 by omega])
    have hn : ¬ m ∣ p ^ e := fun hh ↦ hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (hqm.trans hh)))
    let b := mult_elt m (p ^ e) hm (pow_pos hp.pos _)
    let c := mult_elt m t hm ht
    refine ⟨[b,c],Subtype.ext ?_,by simp,?_⟩
    · change (m * p ^ e) * (m * t * 1) = a.val; rw [hk,he]; ring
    · simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
        And.intro (mult_irr hm' (pow_pos hp.pos e) hn) (mult_irr hm' ht (fun h ↦ hpt (hpm.trans h)))
  · exact ⟨[a],by simp,by simp,by simpa using mult_atom a (by omega) h⟩

/-- **Infinite elasticity of the multiples monoid.**
Suppose the positive integer $m$ has two distinct prime divisors. For every natural bound
$N$, there are nonempty lists of irreducibles in the monoid of one and the positive multiples
of $m$ with equal products, the longer list having length greater than $N$ times the shorter.

Source: posed as an exercise in P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
author's draft, Chapter 10, Exercise 4, p. 101. -/
public theorem multiples_monoid_unbounded_elasticity {m p q : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) (N : ℕ) :
    ∃ L M : List (multiplesMonoid m), L ≠ [] ∧ M ≠ [] ∧ L.prod = M.prod ∧ N * M.length < L.length ∧
      (∀ x ∈ L, Irreducible x) ∧ ∀ x ∈ M, Irreducible x := by
  have hm' := hp.one_lt.trans_le (Nat.le_of_dvd hm hpm)
  let b := mult_elt m 1 hm (by decide)
  let L := List.replicate (2 * N + 1) b
  have hL : L.length = 2 * N + 1 := List.length_replicate
  have hirr : Irreducible b :=
    mult_irr hm' (by decide) (by intro h; have := Nat.dvd_one.mp h; omega)
  obtain ⟨M,hprod,hlen,hAtoms⟩ := multiples_monoid_short_factorization hm hp hq hpq hpm hqm L.prod
  refine ⟨L,M,fun H ↦ by simp [H] at hL,?_,hprod.symm,?_,?_,hAtoms⟩
  · rintro rfl; have hval : (1:ℕ) = (L.prod:ℕ) := congrArg Subtype.val hprod
    have he : (L.prod:ℕ) = m ^ (2 * N + 1) := by simp [L,b,mult_elt,List.prod_replicate]
    rw [he] at hval
    exact ((one_lt_pow₀ hm' (by omega : 2 * N + 1 ≠ 0)).ne hval)
  · have := Nat.mul_le_mul_left N hlen; omega
  · intro x hx; have he := List.eq_of_mem_replicate hx; simpa [he] using hirr

end MetaMathlibExt
