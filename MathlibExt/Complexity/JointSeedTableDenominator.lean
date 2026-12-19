/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Exact denominator of a finite random-tape signature distribution -/

@[expose] public section
namespace SeedUnit
open Finset

/-- **A uniform replacement pool preserves a histogram when all probabilities agree exactly.**
The input count at each signature is its number of original tapes. The replacement has
positive size $m$. Its nonnegative integer counts sum to $m$, and equality of the two
laws is stated without division by cross-multiplication.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, Definition 7.4, p. 117, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The book models a randomized computation by deterministic responses on each tape. Defined
here. -/
def Preserves {X : Type*} [Fintype X] (f : X → Nat) (m : Nat) :=
  0<m ∧ ∃ g : X → Nat,(∑ x,g x)=m ∧ ∀ x,(∑ y,f y)*g x=m*f x

/-- **All exact replacement sizes are the positive multiples of one primitive denominator.**
For a positive-total histogram on a finite signature type, that denominator is total
mass divided by the gcd of all counts, including zeros. The primitive pool has count
$f(x)/g$ at signature $x$, where $g$ is the gcd. Its integer multiples preserve the law.
The alphabet can encode a whole deterministic response table, not just a single verdict.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, Definition 7.4, p. 117, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text defines the finite random-tape interpretation. Proved here. -/
theorem denominator {X : Type*} [Fintype X] (f : X → Nat) (pos : 0 < ∑ x, f x) :
    let N := ∑ x,f x
    let g := univ.gcd f
    let d := N/g
    0<g ∧ 0<d ∧ (∑ x,f x/g)=d ∧ (∀ m,Preserves f m ↔ 0<m ∧ d ∣ m) ∧
      IsLeast {m | Preserves f m} d := by
  classical
  intro N g d; change 0<N at pos
  have dv (x : X) : g ∣ f x := gcd_dvd (mem_univ x)
  have dn : g ∣ N := Finset.dvd_sum (fun x _ => dv x)
  have gp : 0<g := by
    by_contra! h; have z : g=0 := by omega
    rw [z,zero_dvd_iff] at dn; omega
  have factor : g*d=N := Nat.mul_div_cancel' dn
  have dp : 0<d := by
    apply Nat.pos_of_ne_zero; intro z
    rw [z,Nat.mul_zero] at factor; exact (Nat.ne_of_gt pos) factor.symm
  have fx (x : X) : g*(f x/g)=f x := Nat.mul_div_cancel' (dv x)
  have size : (∑ x,f x/g)=d := by
    apply Nat.eq_of_mul_eq_mul_left gp; rw [Finset.mul_sum]; simp only [fx]; exact factor.symm
  have law (m : Nat) : Preserves f m ↔ 0<m ∧ d ∣ m := by
    constructor
    · rintro ⟨mp,rep,_,same⟩; refine ⟨mp,?_⟩
      have gcdEq := congrArg (fun h : X → Nat => univ.gcd h) (funext same)
      change (univ.gcd fun i => N*rep i)=(univ.gcd fun i => m*f i) at gcdEq
      simp only [Finset.gcd_mul_left,normalize_eq] at gcdEq
      have dvd : N ∣ m*g := ⟨univ.gcd rep,gcdEq.symm⟩
      exact Nat.dvd_of_mul_dvd_mul_left gp (by rwa [factor,Nat.mul_comm g m])
    · rintro ⟨mp,c,mul⟩; refine ⟨mp,fun x => (f x/g)*c,?_,?_⟩
      · rw [←Finset.sum_mul,size,←mul]
      · intro x; change N*((f x/g)*c)=m*f x; rw [mul,←factor]; calc
          _ = d*c*(g*(f x/g)) := by ring
          _ = _ := by rw [fx]
  exact ⟨gp,dp,size,law,(law d).2 ⟨dp,dvd_rfl⟩,fun m hm => Nat.le_of_dvd hm.1 ((law m).1 hm).2⟩

/-- **Two binary margins can fit two tickets while their joint law needs arbitrarily many.**
Give each agreeing signature one ticket and each disagreeing signature $k$ tickets.
Each individual bit is fair on the resulting pool of size $2(k+1)$, as on an equal mix
of the two agreeing signatures. The original joint law's least pool size is $2(k+1)$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, Definition 7.4, p. 117, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source supplies the uniform tape model. Proved here. -/
theorem marginGap (k : Nat) :
    let f := fun x : Bool × Bool => if x.1=x.2 then 1 else k
    let tiny := fun x : Bool × Bool => if x.1=x.2 then 1 else 0
    ((∑ x,f x)=2*(k+1)) ∧ (∑ x,tiny x)=2 ∧
    (∀ b : Bool,(∑ y,f (b,y))=k+1 ∧ (∑ y,f (y,b))=k+1 ∧
      (∑ y,tiny (b,y))=1 ∧ (∑ y,tiny (y,b))=1) ∧ IsLeast {m | Preserves f m} (2*(k+1)) := by
  intro f tiny; have tot : (∑ x,f x)=2*(k+1) := by simp [f,Fintype.sum_prod_type]; omega
  have one : univ.gcd f=1 :=
    Nat.dvd_one.mp (show univ.gcd f ∣ f (true,true) from gcd_dvd (mem_univ _))
  refine ⟨tot,by decide,?_,?_⟩
  · intro b; cases b <;> simp [f,tiny,Nat.add_comm]
  · simpa [one,tot] using (denominator f (by rw [tot]; omega)).2.2.2.2

end SeedUnit
