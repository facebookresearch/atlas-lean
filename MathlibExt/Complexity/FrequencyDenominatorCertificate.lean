/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Tactic

/-! # A finite rational-frequency recovery certificate -/

@[expose] public section
namespace FrequencyDenominator

/-- **Integer check for one candidate numerator and denominator.**
For measured ratio $x/M$ and proposed $a/b$, require positive $M,b$, denominator at most
$N$, and $2N^2|xb-Ma|<Mb$. The comparison uses integers only; endpoint ties do not pass.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.7, recovery argument on p. 427, and Chapter 20 exercises, Exercise 7, p. 431,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This clears denominators in the
source's frequency-accuracy condition. -/
def check (x M N a b : Nat) : Bool := decide (0 < M ∧ 0 < b ∧ b ≤ N ∧
  2*(N:ℤ)^2 * |(x:ℤ)*b-(M:ℤ)*a| < (M:ℤ)*b)

/-- **The integer test is the strict rational-frequency window.**
For positive measurement and candidate denominators and a candidate denominator at most
$N$, the check is equivalent to the rational distance between the two ratios being less
than $1/(2N^2)$. A bound $N=0$ is ruled out by these hypotheses.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.7, recovery argument on p. 427, and Chapter 20 exercises, Exercise 7, p. 431,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the denominator-clearing
step for the stated window. -/
theorem window {x M N a b : Nat} (hm : 0 < M) (hb : 0 < b) (hN : b ≤ N) :
    check x M N a b = true ↔ |(x : ℚ)/M - (a : ℚ)/b| < 1/(2*(N : ℚ)^2) := by
  have mp : (0 : ℚ) < M := by exact_mod_cast hm
  have bp : (0 : ℚ) < b := by exact_mod_cast hb
  have np : (0 : ℚ) < N := by exact_mod_cast (lt_of_lt_of_le hb hN)
  have same : (x : ℚ)/M - (a : ℚ)/b = ((x : ℚ)*b-M*a)/(M*b) := by field_simp
  rw [same,abs_div,abs_of_pos (mul_pos mp bp),div_lt_div_iff₀ (mul_pos mp bp) (by positivity)]
  simp only [check,decide_eq_true_eq,hm,hb,hN,true_and,one_mul]
  rw [mul_comm]; norm_cast

private theorem unique_cross {x M N a b c d : Nat} (p : check x M N a b = true)
    (q : check x M N c d = true) : a*d = c*b := by
  obtain ⟨hm,hb,bN,h⟩ := of_decide_eq_true p
  obtain ⟨_,hd,dN,j⟩ := of_decide_eq_true q
  have bpos : (0:ℤ) < b := by exact_mod_cast hb
  have dpos : (0:ℤ) < d := by exact_mod_cast hd
  have mpos : (0:ℤ) < M := by exact_mod_cast hm
  have prod : (b:ℤ)*d ≤ (N:ℤ)^2 := by
    exact_mod_cast (show b*d ≤ N^2 by simpa [pow_two] using Nat.mul_le_mul bN dN)
  let B : ℤ := (x:ℤ)*b-(M:ℤ)*a
  let D : ℤ := (x:ℤ)*d-(M:ℤ)*c
  have one : (M:ℤ)*((a:ℤ)*d-(c:ℤ)*b) = D*b-B*d := by dsimp [D,B]; ring
  have triangle : |D*b-B*d| ≤ |D| * b + |B| * d := by
    simpa [abs_mul,abs_of_pos dpos,abs_of_pos bpos] using abs_sub (D*b) (B*d)
  have v := mul_lt_mul_of_pos_right h dpos; have u := mul_lt_mul_of_pos_right j bpos
  have bd : 0 ≤ 2*(N:ℤ)^2 := by positivity
  have key : 2*(N:ℤ)^2 * |(M:ℤ)*((a:ℤ)*d-(c:ℤ)*b)| < 2*(M:ℤ)*b*d := by
    rw [one]; have le := mul_le_mul_of_nonneg_left triangle bd; dsimp [D,B] at le
    dsimp [D,B]; nlinarith only [le,v,u]
  rw [abs_mul,abs_of_pos mpos] at key
  by_contra ne
  have nz : (a:ℤ)*d-(c:ℤ)*b ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast ne)
  have pos : 1 ≤ |(a:ℤ)*d-(c:ℤ)*b| := by have := abs_pos.mpr nz; omega
  have lower := mul_le_mul_of_nonneg_left pos (show 0 ≤ 2*(N:ℤ)^2*M by positivity)
  have upper := mul_le_mul_of_nonneg_left prod (show 0 ≤ 2*(M:ℤ) by positivity)
  nlinarith only [lower,upper,key]

/-- **Enumerate reduced candidates in the unit interval.**
Test all numerator and denominator pairs from zero through $N$, retaining reduced fractions
at most one passing the integer check. This is an exhaustive certificate decoder, not a
continued-fraction implementation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.7, recovery argument on p. 427, and Chapter 20 exercises, Exercise 7, p. 431,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Exhaustive recovery here makes the
uniqueness claim executable for bounded inputs. -/
def candidates (x M N : Nat) : List (Nat × Nat) :=
  ((List.range (N+1)).flatMap fun b => (List.range (b+1)).map fun a => (a,b)).filter
    (fun p => check x M N p.1 p.2 && decide (p.1.Coprime p.2))

/-- **Uniqueness and recovery of a reduced candidate.**
For any measured nonnegative ratio and bound $N$, two pairs passing the check represent the
same rational number. For a reduced $a/b$ in the unit interval passing the check, the
candidate list contains $(a,b)$ and contains no other pair. No existence is asserted for
an arbitrary measurement, and no condition on $x/M$ coming from a quantum run is assumed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §20.7, recovery argument on p. 427, and Chapter 20 exercises, Exercise 7, p. 431,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This establishes the
bounded-denominator uniqueness step used by the source. -/
theorem recovery (x M N : Nat) :
    (∀ a b c d, check x M N a b = true → check x M N c d = true → a*d = c*b) ∧
    ∀ a b, a ≤ b → a.Coprime b → check x M N a b = true →
      ∀ p : Nat × Nat, p ∈ candidates x M N ↔ p = (a,b) := by
  refine ⟨fun _ _ _ _ => unique_cross,?_⟩
  intro a b hab red ok p; obtain ⟨c,d⟩ := p
  have mem : (c,d) ∈ candidates x M N ↔ d ≤ N ∧ c ≤ d ∧ check x M N c d = true ∧ c.Coprime d := by
    simp [candidates,and_assoc]
  rw [mem]; constructor
  · rintro ⟨_,_,q,hcd⟩; have eq := unique_cross ok q
    have bd := red.symm.dvd_of_dvd_mul_left (show b ∣ a*d by rw [eq]; exact dvd_mul_left _ _)
    have db := hcd.symm.dvd_of_dvd_mul_left (show d ∣ c*b by rw [←eq]; exact dvd_mul_left _ _)
    have ed := Nat.dvd_antisymm bd db; subst d
    have bp := (of_decide_eq_true ok).2.1
    have ea : a=c := Nat.eq_of_mul_eq_mul_right bp eq
    simp [ea]
  · rintro e; obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨(of_decide_eq_true ok).2.2.1,hab,ok,red⟩

end FrequencyDenominator
