/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaussianIntPrimeBasics
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # An oriented Gaussian factorization with norm 8247397 -/

namespace MetaMathlibExt
open GaussianInt
private abbrev R := GaussianInt
private lemma marked (a b : ℕ) (ord : a ≤ b) (H : a ^ 2 + b ^ 2 = 8247397) :
    (a,b)=(511,2826) ∨ (a,b)=(879,2734) ∨ (a,b)=(1249,2586) ∨ (a,b)=(1694,2319) := by
  have le : a<2032 := by nlinarith [Nat.pow_le_pow_left ord 2]
  let x : Fin 2032 := ⟨a,le⟩
  have S : 8247397-a^2=b^2 := by omega
  have B : (8247397-a^2).sqrt=b := by rw [S,Nat.sqrt_eq']
  have C : ∀ j : Fin 2032, let t := 8247397-j.val^2; t.sqrt^2=t →
      (j.val,t.sqrt)=(511,2826) ∨ (j.val,t.sqrt)=(879,2734) ∨
      (j.val,t.sqrt)=(1249,2586) ∨ (j.val,t.sqrt)=(1694,2319) := by decide +kernel
  simpa only [x,B] using C x (by change (8247397-a^2).sqrt^2=8247397-a^2; rw [B,S])

set_option maxRecDepth 32768 in
/-- **A prime factorization of 511 + 2826i and the sums of two squares equal to its norm.**
It factors into primes as $511+2826i=(1+4i)(2-5i)(40+123i)$, of norms $17$, $29$ and $16729$, with
$695+46i=(2-5i)(40+123i)$, and none of the conjugates $1-4i$, $2+5i$, $40-123i$ divides it. Its
norm $8247397$ is a sum of two squares of naturals $a\le b$ in exactly four ways:
$511^2+2826^2=879^2+2734^2=1249^2+2586^2=1694^2+2319^2$.

Source: K. Conrad, [*The Gaussian integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf),
Example 6.8, p. 15. The source prints the last factor as $40-123i$, a sign misprint: the
declaration shows that $40-123i$ does not divide $511+2826i$. The source checks that $2+5i$ does
not divide $695+46i$. The exclusion of $1-4i$ and $40-123i$ and the exhaustive list of
representations are derived here. -/
public theorem oriented_gaussian_factorization_of_511_plus_2826_i :
    let z : GaussianInt := ⟨511,2826⟩; let p : GaussianInt := ⟨1,4⟩
    let q : GaussianInt := ⟨2,-5⟩; let t : GaussianInt := ⟨40,123⟩
    z=p*q*t ∧ (⟨695,46⟩ : GaussianInt)=q*t ∧ (p.norm,q.norm,t.norm)=(17,29,16729) ∧
    Prime p ∧ Prime q ∧ Prime t ∧ ¬star p ∣ z ∧ ¬star q ∣ z ∧ ¬star t ∣ z ∧
    z.norm=8247397 ∧ ∀ a b : ℕ, a≤b → (a^2+b^2=8247397 ↔
      (a,b)=(511,2826) ∨ (a,b)=(879,2734) ∨ (a,b)=(1249,2586) ∨ (a,b)=(1694,2319)) := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,by decide,?_⟩
  · apply gaussianInt_prime_of_natAbs_norm_prime; change Nat.Prime 17; norm_num
  · apply gaussianInt_prime_of_natAbs_norm_prime; change Nat.Prime 29; norm_num
  · apply gaussianInt_prime_of_natAbs_norm_prime; change Nat.Prime 16729; norm_num
  · rintro ⟨⟨x,y⟩,H⟩; have A := congrArg Zsqrtd.re H; have B := congrArg Zsqrtd.im H
    change 511=1*x+(-1)*(-4)*y at A; change 2826=1*y+(-4)*x at B
    have eq : -10793=17*x := by linear_combination 1*A+(-4)*B
    omega
  · rintro ⟨⟨x,y⟩,H⟩; have A := congrArg Zsqrtd.re H; have B := congrArg Zsqrtd.im H
    change 511=2*x+(-1)*5*y at A; change 2826=2*y+5*x at B
    have eq : 15152=29*x := by linear_combination 2*A+(5)*B
    omega
  · rintro ⟨⟨x,y⟩,H⟩; have A := congrArg Zsqrtd.re H; have B := congrArg Zsqrtd.im H
    change 511=40*x+(-1)*(-123)*y at A; change 2826=40*y+(-123)*x at B
    have eq : -327158=16729*x := by linear_combination 40*A+(-123)*B
    omega
  · intro a b le; refine ⟨marked a b le,?_⟩
    rintro (h|h|h|h) <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;> decide

end MetaMathlibExt
