/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Kim's half-residue product at a product of two odd primes -/

namespace MetaMathlibExt
open Finset

private def liftFactor (p k : ℕ) : ZMod p := if (k : ZMod p) = 0 then 1 else k
private def block (p n : ℕ) : ZMod p := ∏ i ∈ range n, liftFactor p (i+1)

private lemma facBlock {p n : ℕ} [Fact p.Prime] (h : n < p) : block p n = n.factorial := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block,prod_range_succ]; change block p n * _ = _
    have N : ¬p ∣ n+1 := fun H ↦ (Nat.le_of_dvd (by omega) H).not_gt h
    rw [ih (by omega),liftFactor,ite_eq_right (fun H ↦ N ((ZMod.natCast_eq_zero_iff ..).mp H)),
      Nat.factorial_succ,Nat.cast_mul,mul_comm]

private lemma periodicBlock (p k n : ℕ) [hp : Fact p.Prime] :
    block p (p*k+n) = (-1) ^ k * block p n := by
  have P := hp.out.pos
  have oneBlock : block p p = -1 := by
    have E : p-1+1=p := by omega
    conv_lhs => arg 2; rw [← E]
    rw [block,prod_range_succ,E]; change block p (p-1)*liftFactor p p=_
    rw [facBlock (by omega),ZMod.wilsons_lemma]; simp [liftFactor]
  have shift (j : ℕ) : block p (p+j)=block p p*block p j := by
    rw [block,prod_range_add]; congr 1; apply prod_congr rfl; intro x _
    simp [liftFactor,Nat.cast_add]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show p*(k+1)+n=p+(p*k+n) by ring,shift,oneBlock,ih,pow_succ]; ring

/-- **Kim's reduced half-residue product modulo a prime.**
For distinct odd primes $p,q$, multiply all positive integers at most $(pq-1)/2$ that
are coprime to $pq$. Modulo $p$ the product is the product of the Legendre symbols
$(-1/q)$ and $(q/p)$.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf),
§3.3, Lemma 3.16, p. 50. -/
public theorem kim_reduced_half_residue_product_mod_prime (p q : ℕ) [hp : Fact p.Prime]
    [hq : Fact q.Prime] (op : Odd p) (oq : Odd q) (ne : p ≠ q) :
    (∏ a ∈ (Icc 1 ((p * q - 1) / 2)).filter (fun a ↦ a.Coprime (p * q)), (a : ZMod p)) =
      ((legendreSym q (-1) * legendreSym p q : ℤ) : ZMod p) := by
  let k := p/2; let j := q/2; let N := (p*q-1)/2; let S := Icc 1 N
  have P : p=2*k+1 := by have := Nat.odd_iff.mp op; dsimp [k]; omega
  have Q : q=2*j+1 := by have := Nat.odd_iff.mp oq; dsimp [j]; omega
  have Np : N=p*j+k := by dsimp [N]; rw [show p*q=2*(p*j+k)+1 by nlinarith]; omega
  have Nq : N=q*k+j := by dsimp [N]; rw [show p*q=2*(q*k+j)+1 by nlinarith]; omega
  have pos := hq.out.pos; have pk : k<p := by omega
  have pq : ¬ p ∣ q := fun H ↦ ((Nat.dvd_prime hq.out).mp H).elim hp.out.ne_one ne
  have nozero (a : ℕ) (h : ¬p ∣ a) : liftFactor p a=(a:ZMod p) :=
    ite_eq_right (fun z ↦ h ((ZMod.natCast_eq_zero_iff ..).mp z))
  have whole : ∏ a ∈ S, liftFactor p a = (-1)^j*(k.factorial:ZMod p) := by
    have I : S=Ico 1 (N+1) := by ext a; simp [S]
    rw [I,prod_Ico_eq_prod_range]; simp only [Nat.add_one_sub_one]
    change (∏ i ∈ range N, liftFactor p (1+i)) = _
    simp_rw [Nat.add_comm 1]; change block p N=_; rw [Np,periodicBlock,facBlock pk]
  let A := S.filter (fun a ↦ a.Coprime (p*q))
  have clean : (∏ a ∈ S with ¬q ∣ a, liftFactor p a) = ∏ a ∈ A, (a:ZMod p) := by
    rw [prod_filter]; dsimp only [A]; rw [prod_filter]; apply prod_congr rfl; intro a ha
    have c : a.Coprime (p*q) ↔ ¬p ∣ a ∧ ¬q ∣ a := by
      rw [Nat.coprime_mul_iff_right,Nat.coprime_comm (m:=p) (n:=a),
        Nat.coprime_comm (m:=q) (n:=a),hp.out.coprime_iff_not_dvd,hq.out.coprime_iff_not_dvd]
    by_cases H : q ∣ a
    · simp [H,c]
    · by_cases M : p ∣ a
      · simp [H,M,c,liftFactor,(ZMod.natCast_eq_zero_iff ..).mpr M]
      · simp [H,M,c,nozero a M]
  have mults : S.filter (fun a ↦ q ∣ a)=(Icc 1 k).image (fun i ↦ q*i) := by
    ext a; simp only [S,mem_filter,mem_Icc,mem_image]; constructor
    · rintro ⟨⟨lo,hi⟩,i,rfl⟩; refine ⟨i,⟨?_,?_⟩,rfl⟩
      · by_contra! bad
        have e : i=0 := by omega
        simp [e] at lo
      · by_contra! bad; have H := Nat.mul_le_mul_left q (show k + 1 ≤ i by omega)
        rw [Nat.mul_add,Nat.mul_one] at H; omega
    · rintro ⟨i,⟨lo,hi⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos pos lo,by have := Nat.mul_le_mul_left q hi; omega⟩,
        dvd_mul_right ..⟩
  have rem : (∏ a ∈ S with q ∣ a, liftFactor p a) = (q:ZMod p)^k*k.factorial := by
    rw [mults,prod_image (fun _ _ _ _ H ↦ Nat.mul_left_cancel pos H)]
    calc _ = ∏ i ∈ Icc 1 k, (q:ZMod p)*i := by
           apply prod_congr rfl; intro i hi; obtain ⟨lo,le⟩ := mem_Icc.mp hi
           rw [nozero _ (fun H ↦ (hp.out.dvd_mul.mp H).elim pq
             (fun h ↦ (Nat.le_of_dvd lo h).not_gt (by omega))),Nat.cast_mul]
         _ = _ := by
           rw [prod_mul_distrib,prod_const,Nat.card_Icc,Nat.add_one_sub_one]; congr 1
           have E : Icc 1 k=Ico 1 (k+1) := by ext i; simp
           rw [E,prod_Ico_eq_prod_range]; simp only [Nat.add_one_sub_one]; push_cast
           rw [← prod_range_add_one_eq_factorial k]; push_cast; simp [add_comm]
  have eq := prod_filter_mul_prod_filter_not S (fun a ↦ q ∣ a) (liftFactor p)
  rw [rem,clean,whole] at eq
  have k0 : (k.factorial : ZMod p)≠0 := fun H ↦ pk.not_ge (hp.out.dvd_factorial.mp
    ((ZMod.natCast_eq_zero_iff ..).mp H))
  have B : (q:ZMod p)^k*(∏ a ∈ A,(a:ZMod p))=(-1)^j := by
    apply mul_right_cancel₀ k0; convert eq using 1; ring
  have Z : ((q:ℤ):ZMod p) ≠ 0 := by simpa using (mt (ZMod.natCast_eq_zero_iff ..).mp pq)
  have sq := congrArg (fun a : ℤ ↦ (a:ZMod p)) (legendreSym.sq_one p Z)
  have eu := legendreSym.eq_pow p (q:ℤ); push_cast at eu sq
  change (∏ a ∈ A, (a:ZMod p))=_
  rw [legendreSym.at_neg_one (show q ≠ 2 by omega),
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp oq)]; push_cast
  change _=(-1:ZMod p)^j*(legendreSym p q:ZMod p)
  change (legendreSym p q:ZMod p)=(q:ZMod p)^k at eu; rw [← eu] at B
  linear_combination (legendreSym p q:ZMod p)*B-(∏ a ∈ A,(a:ZMod p))*sq

end MetaMathlibExt
