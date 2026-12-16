/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Count consecutive telescoping expansions of a unit fraction

## References

* L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Miscellaneous Problems 89–90, p. 80.
-/

namespace Nat

open Finset

private def term (j : ℕ) : ℚ := 1 / ((j : ℚ) * (j + 1))

private lemma telescopes {a b : ℕ} (ha : 0 < a) (h : a ≤ b) :
    ∑ j ∈ Ico a b, term j = 1/(a : ℚ) - 1/(b : ℚ) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h, ih]; dsimp [term]; push_cast
    have ha' : (a : ℚ) ≠ 0 := by positivity
    have hb : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    field_simp; ring

private abbrev Intervals (n : ℕ) := {p : ℕ × ℕ // 0 < p.1 ∧ p.1 < p.2 ∧
  ∑ j ∈ Ico p.1 p.2, term j = 1/(n : ℚ)}

private lemma ends {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hn : 0 < n) :
    (∑ j ∈ Ico a b, term j = 1/(n : ℚ)) ↔ a*b + n*a = n*b := by
  rw [telescopes ha hab.le]
  have hb : 0 < b := by omega
  have ha' : (a:ℚ) ≠ 0 := by positivity
  have hb' : (b:ℚ) ≠ 0 := by positivity
  have hn' : (n:ℚ) ≠ 0 := by positivity
  constructor
  · intro h; field_simp at h
    exact_mod_cast (by linarith only [h] : (a:ℚ)*b+n*a=n*b)
  · intro h; have h' : (a:ℚ)*b+n*a=n*b := by exact_mod_cast h
    field_simp; linarith only [h']

private abbrev small (n : ℕ) := (n^2).divisors.filter (· < n)

private lemma forward {n : ℕ} (hn : 0 < n) (p : Intervals n) :
    n-p.val.1 ∈ small n ∧ (n-p.val.1)*(p.val.2+n)=n^2 := by
  rcases p with ⟨⟨a,b⟩,ha,hab,h⟩
  have e := (ends ha hab hn).mp h
  have han : a < n := by
    by_contra! hle; have H := Nat.mul_le_mul_right b hle; nlinarith [Nat.mul_pos hn ha]
  have He : n-a+a=n := Nat.sub_add_cancel han.le
  have HH : (n-a)*(b+n)=n^2 := by nlinarith [congrArg (· * (b+n)) He]
  exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b+n,HH.symm⟩,by positivity⟩,by dsimp; omega⟩,HH⟩

private def code {n : ℕ} (hn : 0 < n) (p : Intervals n) : ↥(small n) :=
  ⟨n-p.val.1,(forward hn p).1⟩

private theorem code_bijective {n : ℕ} (hn : 0 < n) : Function.Bijective (code hn) := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩ ⟨⟨c,e⟩,h'⟩ eq
    have hc := congrArg Subtype.val eq; change n-a=n-c at hc
    have ha := (forward hn ⟨(a,b),h⟩).2; change (n-a)*(b+n)=n^2 at ha
    have he := (forward hn ⟨(c,e),h'⟩).2; change (n-c)*(e+n)=n^2 at he
    have hn₀ : n^2 ≠ 0 := by positivity
    have hd : n-a ≠ 0 := by intro H; rw [H,zero_mul] at ha; exact hn₀ ha.symm
    have h₁ : a=c := by omega
    have h₂ : b+n=e+n := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (by rw [ha,hc,he])
    apply Subtype.ext; dsimp; congr 1; omega
  · rintro ⟨d,h⟩; obtain ⟨hm,hdn⟩ := mem_filter.mp h
    have hd := Nat.pos_of_mem_divisors hm
    obtain ⟨e,he⟩ := Nat.dvd_of_mem_divisors hm
    have hen : n < e := by
      by_contra! H; have K := Nat.mul_le_mul_left d H
      have K' := Nat.mul_lt_mul_of_pos_right hdn hn; nlinarith
    let a := n-d; let b := e-n
    have ha : 0 < a := by dsimp [a]; omega
    have ha' : d+a=n := by dsimp [a]; omega
    have hb' : b+n=e := by dsimp [b]; omega
    have H : d*b=n*a := by nlinarith [congrArg (d * ·) hb', congrArg (n * ·) ha']
    have hab : a < b := by
      by_contra! H'
      have := Nat.mul_le_mul_left d H'; nlinarith [Nat.mul_lt_mul_of_pos_right hdn ha]
    have eq : a*b+n*a=n*b := by nlinarith [congrArg (· * b) ha']
    refine ⟨⟨(a,b),ha,hab,(ends ha hab hn).mpr eq⟩,Subtype.ext ?_⟩
    change n-a=d; omega

private lemma halves {n : ℕ} (hn : 0 < n) : (n^2).divisors.card = 2*(small n).card+1 := by
  classical
  let D := (n^2).divisors
  let q (d : ℕ) := n^2/d
  have pair {d} (h : d ∈ D) : q d ∈ D ∧ d*q d=n^2 ∧ q (q d)=d := by
    obtain ⟨e,he⟩ := Nat.dvd_of_mem_divisors h
    have hd := Nat.pos_of_mem_divisors h
    have he₀ : e ≠ 0 := by intro H; rw [H,mul_zero] at he; exact (by positivity : n^2 ≠ 0) he
    have hq : q d=e := by simp [q,he,hd]
    rw [hq]
    refine ⟨Nat.mem_divisors.mpr ⟨⟨d, by simpa [mul_comm] using he⟩,by positivity⟩,he.symm,?_⟩
    simp [q,he,he₀]
  have eqc : (small n).card = (D.filter (n < ·)).card := by
    refine card_nbij' q q ?_ ?_ ?_ ?_
    · intro d h; obtain ⟨h,hd⟩ := mem_filter.mp h; obtain ⟨hq,he,_⟩ := pair h
      refine mem_filter.mpr ⟨hq,?_⟩; by_contra! H
      nlinarith [Nat.mul_le_mul_left d H,Nat.mul_lt_mul_of_pos_right hd hn]
    · intro d h; obtain ⟨h,hd⟩ := mem_filter.mp h; obtain ⟨hq,he,_⟩ := pair h
      refine mem_filter.mpr ⟨hq,?_⟩; by_contra! H
      nlinarith [Nat.mul_le_mul_left d H,Nat.mul_lt_mul_of_pos_right hd hn]
    · exact fun d h ↦ (pair (mem_filter.mp h).1).2.2
    · exact fun d h ↦ (pair (mem_filter.mp h).1).2.2
  have hsingleton : (D.filter (fun d ↦ ¬d<n)).filter (fun d ↦ ¬n<d) = {n} := by
    ext d; simp only [mem_filter, mem_singleton]; constructor
    · rintro ⟨⟨_,hh⟩,hh'⟩; omega
    · rintro rfl
      exact ⟨⟨Nat.mem_divisors.mpr ⟨dvd_pow_self _ (by decide),by positivity⟩,lt_irrefl _⟩,
        lt_irrefl _⟩
  have hlarge : (D.filter (fun d ↦ ¬d<n)).filter (n < ·) = D.filter (n < ·) := by
    ext d; simp only [mem_filter]; constructor
    · rintro ⟨⟨hd,_⟩,h⟩; exact ⟨hd,h⟩
    · rintro ⟨hd,h⟩; exact ⟨⟨hd,by omega⟩,h⟩
  have h₁ := D.card_filter_add_card_filter_not (fun d ↦ d<n)
  have h₂ := (D.filter (fun d ↦ ¬d<n)).card_filter_add_card_filter_not (n < ·)
  rw [hsingleton,hlarge,card_singleton] at h₂; change D.card = 2*(D.filter (· < n)).card+1
  change (D.filter (· < n)).card = _ at eqc; omega

/-- **Consecutive telescoping expansions.** For $n>1$, exactly $(\tau(n^2)-1)/2$ positive
intervals $[a,b)$ have $\sum_{a\le j<b}1/(j(j+1))=1/n$. At least one exists.

Source: posed as an exercise in L. Moser, [*An Introduction to the Theory of Numbers*](http://www.trillia.com/moser-number.html), The Trillia Group, 2011, Miscellaneous Problems 89–90, p. 80; the endpoint-to-divisor bijection is derived here. -/
public theorem card_consecutive_reciprocal_intervals {n : ℕ} (hn : 1 < n) :
    let S := {p : ℕ × ℕ // 0 < p.1 ∧ p.1 < p.2 ∧
      ∑ j ∈ Ico p.1 p.2, (1 : ℚ)/((j : ℚ)*(j+1)) = 1/(n : ℚ)}
    Nonempty S ∧ Nat.card S = ((n^2).divisors.card-1)/2 := by
  change Nonempty (Intervals n) ∧ _
  have E := Equiv.ofBijective _ (code_bijective (by omega : 0 < n))
  have h := halves (by omega : 0 < n)
  have hone : 1 ∈ small n := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by positivity⟩,hn⟩
  refine ⟨⟨E.symm ⟨1,hone⟩⟩,?_⟩
  change Nat.card (Intervals n) = _
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]; omega

end Nat
