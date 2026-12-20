/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace MetaMathlibExt
namespace PureTwenty
open Matrix Polynomial
/-- Integer coordinates $(x_0,x_1,x_2)$, read as $x_0+x_1a+x_2b$ in the basis $1,a,b$ with
$a^3=20$ and $b=a^2/2$. -/
public abbrev V := Fin 3 → ℤ
/-- Product of coordinate vectors, using $a^2=2b$, $ab=10$ and $b^2=5a$. -/
public def times (x y : V) : V := ![x 0*y 0+10*(x 1*y 2+x 2*y 1),x 0*y 1+x 1*y 0+5*x 2*y 2,
  x 0*y 2+x 2*y 0+2*x 1*y 1]
/-- The coordinate vector of $1$. -/
public def one : V := ![1,0,0]
/-- `power z n` is the $n$th power of `z` under `times`, starting from `power z 0 = one`. -/
public def power (z : V) : ℕ → V
  | 0 => one
  | n+1 => times z (power z n)
/-- The matrix whose columns are the coordinate vectors of $1$, $z$ and $z^2$. -/
public def triple (z : V) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => (![one,z,times z z]:Fin 3 → V) j i
/-- The cubic form $2s^3-5t^3$ over a commutative ring. -/
public def form {A : Type*} [CommRing A] (s t : A) := 2*s^3-5*t^3
private lemma det (z : V) : (triple z).det = form (z 1) (z 2) := by
  rw [Matrix.det_fin_three]; simp [triple,one,times,form]; ring
/-- `inSpan z w`: `w` is an integer combination of `one`, `z` and `times z z`. -/
public def inSpan (z w : V) := ∃ a b c:ℤ,∀ i,w i=a*one i+b*z i+c*times z z i
private lemma cube (z : V) : inSpan z (times z (times z z)) := by
  refine ⟨((z 0)*(z 0)*(z 0)+(10*(z 2))*(5*(z 2))*(z 2)+(10*(z 1))*(z 1)*(2*(z 1))-(z
    0)*(5*(z 2))*(2*(z 1))-(10*(z 2))*(z 1)*(z 0)-(10*(z 1))*(z 0)*(z 2)),((10*(z 2))*(z
      1)+(10*(z 1))*(z 2)+(5*(z 2))*(2*(z 1))-(z 0)*(z 0)-(z 0)*(z 0)-(z 0)*(z 0)),
        ((z 0)+(z 0)+(z 0)),?_⟩
  intro i; fin_cases i <;> simp [times,one] <;> ring
private lemma closed (z w : V) (h : inSpan z w) : inSpan z (times z w) := by
  obtain ⟨a,b,c,e⟩:=h; obtain ⟨d,f,g,hs⟩:=cube z
  refine ⟨c*d,a+c*f,b+c*g,?_⟩; intro i
  have dist (q:V) : times z (fun i => a*one i+b*z i+c*q i)=
      (fun i => a*z i+b*times z z i+c*times z q i) := by
    funext i; fin_cases i <;> simp [times,one] <;> ring
  rw [funext e,congrFun (dist (times z z)) i,hs i]; ring
private lemma included (z : V) (n : ℕ) : inSpan z (power z n) := by
  induction n with
  | zero => exact ⟨1,0,0,fun i => by simp [power]⟩
  | succ n h => exact closed z _ h
/-- `generated z w`: `w` is a finite integer combination of the powers `power z k`. -/
public def generated (z w : V) := ∃ n:ℕ,∃ c:ℕ → ℤ,w=∑ k ∈ Finset.range n,c k • power z k
private lemma range (z w : V) (hg : generated z w) : ∃ a:V,(triple z).mulVec a=w := by
  obtain ⟨n,c,rfl⟩:=hg
  have closed' (k:ℕ) : ∃ a:V,(triple z).mulVec a=power z k := by
    obtain ⟨u,v,t,h⟩:=included z k; refine ⟨![u,v,t],?_⟩
    funext i; rw [h i]; simp [triple,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]; ring
  choose a ha using closed'
  refine ⟨∑ k ∈ Finset.range n,c k • a k,?_⟩; rw [Matrix.mulVec_sum]; apply Finset.sum_congr rfl
  intro k _; rw [Matrix.mulVec_smul,ha]
private lemma notAll (z : V) (h : (triple z).det ≠ 1 ∧ (triple z).det ≠ -1) :
    ¬∀ w,generated z w := by
  intro gen; have allR (w:V) := range z w (gen w)
  choose a ha using allR
  let N : Matrix (Fin 3) (Fin 3) ℤ := fun i j => a (fun i => (1:Matrix (Fin 3) (Fin 3) ℤ) i j) i
  have eq : triple z*N=1 := by
    ext i j; exact congrFun (ha (fun i => (1:Matrix (Fin 3) (Fin 3) ℤ) i j)) i
  have e:=congrArg Matrix.det eq; rw [Matrix.det_mul,Matrix.det_one] at e
  exact (Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ e)).elim h.1 h.2
/-- The modulus $7^{e+1}$, for $e=0,1,2$. -/
public def modulus (e : Fin 3) := 7^(e.val+1)
/-- The table $18,0,6,9,9,6,0$, read at the residue of $c$ modulo $7$. -/
public def expect (c : ℕ) := (![18,0,6,9,9,6,0]:Fin 7 → ℕ) (Fin.ofNat 7 c)
/-- `indexClass m c s t`: $s$ and $t$ are not both divisible by $7$, and
$2s^3 \equiv c+5t^3 \pmod m$. -/
public abbrev indexClass (m c s t : ℕ) := (s%7≠0 ∨ t%7≠0) ∧ (2*s^3)%m=(c+5*t^3)%m
/-- `fibers e c` counts the pairs $(s,t)$ with $0\le s,t<7^{e+1}$ such that
`indexClass (modulus e) c s t` holds. -/
public def fibers (e : Fin 3) (c : ℕ) := let n:=modulus e
∑ s ∈ Finset.range n,((Finset.range n).filter (fun t => indexClass n c s t)).card
private def tSet (e : Fin 3) (u : Bool) (x : ℕ) := (Finset.range (modulus e)).filter fun t =>
    (u=true ∨ t%7≠0) ∧ (5*t^3)%modulus e=x
private def num0_0Part0 : Array ℕ := #[0,0,3,0,0,3,0]
private def num0_0 (n : ℕ) : ℕ := ((#[num0_0Part0] : Array (Array ℕ))[n/32]!).getD (n%32) 0
private def num0_1Part0 : Array ℕ := #[1,0,3,0,0,3,0]
private def num0_1 (n : ℕ) : ℕ := ((#[num0_1Part0] : Array (Array ℕ))[n/32]!).getD (n%32) 0
private def num1_0Part0 : Array ℕ := #[0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,
    0,0,0,3,0]
private def num1_0Part1 : Array ℕ := #[0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0]
private def num1_0 (n : ℕ) : ℕ := ((#[num1_0Part0,num1_0Part1] : Array
    (Array ℕ))[n/32]!).getD (n%32) 0
private def num1_1Part0 : Array ℕ := #[7,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,
    0,0,0,3,0]
private def num1_1Part1 : Array ℕ := #[0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0]
private def num1_1 (n : ℕ) : ℕ := ((#[num1_1Part0,num1_1Part1] : Array
    (Array ℕ))[n/32]!).getD (n%32) 0
private def num2_0Part0 : Array ℕ := #[0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,
    0,0,0,3,0]
private def num2_0Part1 : Array ℕ := #[0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,
    0,0,3,0,0]
private def num2_0Part2 : Array ℕ := #[0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,
    0,0,3,0,0]
private def num2_0Part3 : Array ℕ := #[3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,
    0,3,0,0,0]
private def num2_0Part4 : Array ℕ := #[3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,
    0,3,0,0,3]
private def num2_0Part5 : Array ℕ := #[0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,
    3,0,0,0,3]
private def num2_0Part6 : Array ℕ := #[0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,
    3,0,0,3,0]
private def num2_0Part7 : Array ℕ := #[0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,
    0,0,0,3,0]
private def num2_0Part8 : Array ℕ := #[0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,
    0,0,3,0,0]
private def num2_0Part9 : Array ℕ := #[0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,
    0,0,3,0,0]
private def num2_0Part10 : Array ℕ := #[3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0]
private def num2_0 (n : ℕ) : ℕ := ((#[num2_0Part0,num2_0Part1,num2_0Part2,num2_0Part3,
    num2_0Part4,num2_0Part5,num2_0Part6,
    num2_0Part7,num2_0Part8,num2_0Part9,num2_0Part10] : Array (Array ℕ))[n/32]!).getD (n%32) 0
private def num2_1Part0 : Array ℕ := #[49,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,
    0,0,0,3,0]
private def num2_1Part1 : Array ℕ := #[0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,
    0,0,3,0,0]
private def num2_1Part2 : Array ℕ := #[0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,
    0,0,3,0,0]
private def num2_1Part3 : Array ℕ := #[3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,
    0,3,0,0,0]
private def num2_1Part4 : Array ℕ := #[3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,
    0,3,0,0,3]
private def num2_1Part5 : Array ℕ := #[0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,
    3,0,0,0,3]
private def num2_1Part6 : Array ℕ := #[0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,
    3,0,0,3,0]
private def num2_1Part7 : Array ℕ := #[0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,
    0,0,0,3,0]
private def num2_1Part8 : Array ℕ := #[0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,
    0,0,3,0,0]
private def num2_1Part9 : Array ℕ := #[0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,
    0,0,3,0,0]
private def num2_1Part10 : Array ℕ := #[3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0,0,0,3,0,0,3,0]
private def num2_1 (n : ℕ) : ℕ := ((#[num2_1Part0,num2_1Part1,num2_1Part2,num2_1Part3,
    num2_1Part4,num2_1Part5,num2_1Part6,
    num2_1Part7,num2_1Part8,num2_1Part9,num2_1Part10] : Array (Array ℕ))[n/32]!).getD (n%32) 0
private def tab (e : Fin 3) (u : Bool) : ℕ → ℕ := if u then (![num0_1,num1_1,num2_1]:Fin 3 → ℕ →
    ℕ) e else (![num0_0,num1_0,num2_0]:Fin 3 → ℕ → ℕ) e
private lemma part0at0 : ∀ (u:Bool) (t:Fin 7),(tSet 0 u (0+t.val)).card=tab 0 u (0+t.val) := by
  decide +kernel
private lemma part0 (u : Bool) (x : Fin 7) : (tSet 0 u x.val).card=tab 0 u x.val := by
  let t:Fin 7:=⟨x.val-0,by omega⟩
  have e : 0+t.val=x.val := by dsimp [t]; omega
  exact e ▸ part0at0 u t
private lemma part1at0 : ∀ (u:Bool) (t:Fin 12),(tSet 1 u (0+t.val)).card=tab 1 u (0+t.val) := by
  decide +kernel
private lemma part1at12 : ∀ (u:Bool) (t:Fin 12),(tSet 1 u (12+t.val)).card=tab 1 u (12+t.val) := by
  decide +kernel
private lemma part1at24 : ∀ (u:Bool) (t:Fin 12),(tSet 1 u (24+t.val)).card=tab 1 u (24+t.val) := by
  decide +kernel
private lemma part1at36 : ∀ (u:Bool) (t:Fin 12),(tSet 1 u (36+t.val)).card=tab 1 u (36+t.val) := by
  decide +kernel
private lemma part1at48 : ∀ (u:Bool) (t:Fin 1),(tSet 1 u (48+t.val)).card=tab 1 u (48+t.val) := by
  decide +kernel
private lemma part1 (u : Bool) (x : Fin 49) : (tSet 1 u x.val).card=tab 1 u x.val := by
  by_cases h0:x.val<12
  · let t:Fin 12:=⟨x.val-0,by omega⟩
    have e : 0+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part1at0 u t
  by_cases h12:x.val<24
  · let t:Fin 12:=⟨x.val-12,by omega⟩
    have e : 12+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part1at12 u t
  by_cases h24:x.val<36
  · let t:Fin 12:=⟨x.val-24,by omega⟩
    have e : 24+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part1at24 u t
  by_cases h36:x.val<48
  · let t:Fin 12:=⟨x.val-36,by omega⟩
    have e : 36+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part1at36 u t
  let t:Fin 1:=⟨x.val-48,by omega⟩
  have e : 48+t.val=x.val := by dsimp [t]; omega
  exact e ▸ part1at48 u t
private lemma part2at0 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (0+t.val)).card=tab 2 u (0+t.val) := by
  decide +kernel
private lemma part2at12 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (12+t.val)).card=tab 2 u (12+t.val) := by
  decide +kernel
private lemma part2at24 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (24+t.val)).card=tab 2 u (24+t.val) := by
  decide +kernel
private lemma part2at36 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (36+t.val)).card=tab 2 u (36+t.val) := by
  decide +kernel
private lemma part2at48 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (48+t.val)).card=tab 2 u (48+t.val) := by
  decide +kernel
private lemma part2at60 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (60+t.val)).card=tab 2 u (60+t.val) := by
  decide +kernel
private lemma part2at72 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (72+t.val)).card=tab 2 u (72+t.val) := by
  decide +kernel
private lemma part2at84 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (84+t.val)).card=tab 2 u (84+t.val) := by
  decide +kernel
private lemma part2at96 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (96+t.val)).card=tab 2 u (96+t.val) := by
  decide +kernel
private lemma part2at108 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (108+t.val)).card=tab 2 u
    (108+t.val) := by
  decide +kernel
private lemma part2at120 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (120+t.val)).card=tab 2 u
    (120+t.val) := by
  decide +kernel
private lemma part2at132 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (132+t.val)).card=tab 2 u
    (132+t.val) := by
  decide +kernel
private lemma part2at144 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (144+t.val)).card=tab 2 u
    (144+t.val) := by
  decide +kernel
private lemma part2at156 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (156+t.val)).card=tab 2 u
    (156+t.val) := by
  decide +kernel
private lemma part2at168 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (168+t.val)).card=tab 2 u
    (168+t.val) := by
  decide +kernel
private lemma part2at180 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (180+t.val)).card=tab 2 u
    (180+t.val) := by
  decide +kernel
private lemma part2at192 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (192+t.val)).card=tab 2 u
    (192+t.val) := by
  decide +kernel
private lemma part2at204 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (204+t.val)).card=tab 2 u
    (204+t.val) := by
  decide +kernel
private lemma part2at216 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (216+t.val)).card=tab 2 u
    (216+t.val) := by
  decide +kernel
private lemma part2at228 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (228+t.val)).card=tab 2 u
    (228+t.val) := by
  decide +kernel
private lemma part2at240 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (240+t.val)).card=tab 2 u
    (240+t.val) := by
  decide +kernel
private lemma part2at252 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (252+t.val)).card=tab 2 u
    (252+t.val) := by
  decide +kernel
private lemma part2at264 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (264+t.val)).card=tab 2 u
    (264+t.val) := by
  decide +kernel
private lemma part2at276 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (276+t.val)).card=tab 2 u
    (276+t.val) := by
  decide +kernel
private lemma part2at288 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (288+t.val)).card=tab 2 u
    (288+t.val) := by
  decide +kernel
private lemma part2at300 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (300+t.val)).card=tab 2 u
    (300+t.val) := by
  decide +kernel
private lemma part2at312 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (312+t.val)).card=tab 2 u
    (312+t.val) := by
  decide +kernel
private lemma part2at324 : ∀ (u:Bool) (t:Fin 12),(tSet 2 u (324+t.val)).card=tab 2 u
    (324+t.val) := by
  decide +kernel
private lemma part2at336 : ∀ (u:Bool) (t:Fin 7),(tSet 2 u (336+t.val)).card=tab 2 u
    (336+t.val) := by
  decide +kernel
private lemma part2 (u : Bool) (x : Fin 343) : (tSet 2 u x.val).card=tab 2 u x.val := by
  by_cases h0:x.val<12
  · let t:Fin 12:=⟨x.val-0,by omega⟩
    have e : 0+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at0 u t
  by_cases h12:x.val<24
  · let t:Fin 12:=⟨x.val-12,by omega⟩
    have e : 12+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at12 u t
  by_cases h24:x.val<36
  · let t:Fin 12:=⟨x.val-24,by omega⟩
    have e : 24+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at24 u t
  by_cases h36:x.val<48
  · let t:Fin 12:=⟨x.val-36,by omega⟩
    have e : 36+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at36 u t
  by_cases h48:x.val<60
  · let t:Fin 12:=⟨x.val-48,by omega⟩
    have e : 48+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at48 u t
  by_cases h60:x.val<72
  · let t:Fin 12:=⟨x.val-60,by omega⟩
    have e : 60+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at60 u t
  by_cases h72:x.val<84
  · let t:Fin 12:=⟨x.val-72,by omega⟩
    have e : 72+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at72 u t
  by_cases h84:x.val<96
  · let t:Fin 12:=⟨x.val-84,by omega⟩
    have e : 84+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at84 u t
  by_cases h96:x.val<108
  · let t:Fin 12:=⟨x.val-96,by omega⟩
    have e : 96+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at96 u t
  by_cases h108:x.val<120
  · let t:Fin 12:=⟨x.val-108,by omega⟩
    have e : 108+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at108 u t
  by_cases h120:x.val<132
  · let t:Fin 12:=⟨x.val-120,by omega⟩
    have e : 120+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at120 u t
  by_cases h132:x.val<144
  · let t:Fin 12:=⟨x.val-132,by omega⟩
    have e : 132+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at132 u t
  by_cases h144:x.val<156
  · let t:Fin 12:=⟨x.val-144,by omega⟩
    have e : 144+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at144 u t
  by_cases h156:x.val<168
  · let t:Fin 12:=⟨x.val-156,by omega⟩
    have e : 156+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at156 u t
  by_cases h168:x.val<180
  · let t:Fin 12:=⟨x.val-168,by omega⟩
    have e : 168+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at168 u t
  by_cases h180:x.val<192
  · let t:Fin 12:=⟨x.val-180,by omega⟩
    have e : 180+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at180 u t
  by_cases h192:x.val<204
  · let t:Fin 12:=⟨x.val-192,by omega⟩
    have e : 192+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at192 u t
  by_cases h204:x.val<216
  · let t:Fin 12:=⟨x.val-204,by omega⟩
    have e : 204+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at204 u t
  by_cases h216:x.val<228
  · let t:Fin 12:=⟨x.val-216,by omega⟩
    have e : 216+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at216 u t
  by_cases h228:x.val<240
  · let t:Fin 12:=⟨x.val-228,by omega⟩
    have e : 228+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at228 u t
  by_cases h240:x.val<252
  · let t:Fin 12:=⟨x.val-240,by omega⟩
    have e : 240+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at240 u t
  by_cases h252:x.val<264
  · let t:Fin 12:=⟨x.val-252,by omega⟩
    have e : 252+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at252 u t
  by_cases h264:x.val<276
  · let t:Fin 12:=⟨x.val-264,by omega⟩
    have e : 264+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at264 u t
  by_cases h276:x.val<288
  · let t:Fin 12:=⟨x.val-276,by omega⟩
    have e : 276+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at276 u t
  by_cases h288:x.val<300
  · let t:Fin 12:=⟨x.val-288,by omega⟩
    have e : 288+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at288 u t
  by_cases h300:x.val<312
  · let t:Fin 12:=⟨x.val-300,by omega⟩
    have e : 300+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at300 u t
  by_cases h312:x.val<324
  · let t:Fin 12:=⟨x.val-312,by omega⟩
    have e : 312+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at312 u t
  by_cases h324:x.val<336
  · let t:Fin 12:=⟨x.val-324,by omega⟩
    have e : 324+t.val=x.val := by dsimp [t]; omega
    exact e ▸ part2at324 u t
  let t:Fin 7:=⟨x.val-336,by omega⟩
  have e : 336+t.val=x.val := by dsimp [t]; omega
  exact e ▸ part2at336 u t
private lemma tabEq (e : Fin 3) (u : Bool) (x : Fin (modulus e)) : (tSet e u x.val).card=tab e u
    x.val := by
  fin_cases e
  · exact part0 u x
  · exact part1 u x
  · exact part2 u x
private def res (m c s : ℕ) := ((2*s^3)%m+m-c)%m
private lemma diff {m c s t : ℕ} (hc : c < m) : (2 * s ^ 3)%m = (c + 5 * t ^ 3)%m
    ↔ (5 * t ^ 3)%m = res m c s := by
  have m0:0<m := by omega
  have cb : (c:ZMod m)+(5*t^3:ℕ)=(c+5*t^3:ℕ) := by push_cast; rfl
  unfold res
  have le : c≤(2*s^3)%m+m := by omega
  rw [←Nat.ModEq,←ZMod.natCast_eq_natCast_iff,←Nat.ModEq,←ZMod.natCast_eq_natCast_iff]
  push_cast [Nat.cast_sub le]
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    CharP.cast_eq_zero, add_zero]
  constructor <;> intro h <;> linear_combination -h
private lemma fibEq (e : Fin 3) (c : Fin (modulus e)) : fibers e c.val=∑ s∈Finset.range
    (modulus e),tab e (decide (s%7≠0)) (res (modulus e) c.val s) := by
  unfold fibers; dsimp only; apply Finset.sum_congr rfl; intro s _
  have h:(Finset.filter (fun t=>indexClass (modulus e) c.val s t) (Finset.range
    (modulus e)))=tSet e (decide (s%7≠0)) (res (modulus e) c.val s) := by
      ext t; simp [indexClass,tSet,diff c.isLt]
  rw [h]; exact tabEq _ _ ⟨_,Nat.mod_lt _ (by unfold modulus; positivity)⟩
private lemma sum0at0 : ∀ t:Fin 7,let c:=0+t.val
(∑ s ∈ Finset.range 7,tab 0 (decide (s%7≠0)) (res 7 c s))=7^0*expect c := by decide +kernel
private lemma sum0 (c : Fin 7) : (∑ s∈Finset.range 7,tab 0 (decide (s%7≠0))
    (res 7 c.val s))=7^0*expect c.val := by
  let t:Fin 7:=⟨c.val-0,by omega⟩
  have eq : 0+t.val=c.val := by dsimp [t]; omega
  exact eq ▸ sum0at0 t
private lemma sum1at0 : ∀ t:Fin 12,let c:=0+t.val
(∑ s ∈ Finset.range 49,tab 1 (decide (s%7≠0)) (res 49 c s))=7^1*expect c := by decide +kernel
private lemma sum1at12 : ∀ t:Fin 12,let c:=12+t.val
(∑ s ∈ Finset.range 49,tab 1 (decide (s%7≠0)) (res 49 c s))=7^1*expect c := by decide +kernel
private lemma sum1at24 : ∀ t:Fin 12,let c:=24+t.val
(∑ s ∈ Finset.range 49,tab 1 (decide (s%7≠0)) (res 49 c s))=7^1*expect c := by decide +kernel
private lemma sum1at36 : ∀ t:Fin 12,let c:=36+t.val
(∑ s ∈ Finset.range 49,tab 1 (decide (s%7≠0)) (res 49 c s))=7^1*expect c := by decide +kernel
private lemma sum1at48 : ∀ t:Fin 1,let c:=48+t.val
(∑ s ∈ Finset.range 49,tab 1 (decide (s%7≠0)) (res 49 c s))=7^1*expect c := by decide +kernel
private lemma sum1 (c : Fin 49) : (∑ s∈Finset.range 49,tab 1 (decide (s%7≠0))
    (res 49 c.val s))=7^1*expect c.val := by
  by_cases h0:c.val<12
  · let t:Fin 12:=⟨c.val-0,by omega⟩
    have eq : 0+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum1at0 t
  by_cases h12:c.val<24
  · let t:Fin 12:=⟨c.val-12,by omega⟩
    have eq : 12+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum1at12 t
  by_cases h24:c.val<36
  · let t:Fin 12:=⟨c.val-24,by omega⟩
    have eq : 24+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum1at24 t
  by_cases h36:c.val<48
  · let t:Fin 12:=⟨c.val-36,by omega⟩
    have eq : 36+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum1at36 t
  let t:Fin 1:=⟨c.val-48,by omega⟩
  have eq : 48+t.val=c.val := by dsimp [t]; omega
  exact eq ▸ sum1at48 t
private lemma sum2at0 : ∀ t:Fin 12,let c:=0+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at12 : ∀ t:Fin 12,let c:=12+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at24 : ∀ t:Fin 12,let c:=24+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at36 : ∀ t:Fin 12,let c:=36+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at48 : ∀ t:Fin 12,let c:=48+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at60 : ∀ t:Fin 12,let c:=60+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at72 : ∀ t:Fin 12,let c:=72+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at84 : ∀ t:Fin 12,let c:=84+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at96 : ∀ t:Fin 12,let c:=96+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at108 : ∀ t:Fin 12,let c:=108+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at120 : ∀ t:Fin 12,let c:=120+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at132 : ∀ t:Fin 12,let c:=132+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at144 : ∀ t:Fin 12,let c:=144+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at156 : ∀ t:Fin 12,let c:=156+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at168 : ∀ t:Fin 12,let c:=168+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at180 : ∀ t:Fin 12,let c:=180+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at192 : ∀ t:Fin 12,let c:=192+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at204 : ∀ t:Fin 12,let c:=204+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at216 : ∀ t:Fin 12,let c:=216+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at228 : ∀ t:Fin 12,let c:=228+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at240 : ∀ t:Fin 12,let c:=240+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at252 : ∀ t:Fin 12,let c:=252+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at264 : ∀ t:Fin 12,let c:=264+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at276 : ∀ t:Fin 12,let c:=276+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at288 : ∀ t:Fin 12,let c:=288+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at300 : ∀ t:Fin 12,let c:=300+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at312 : ∀ t:Fin 12,let c:=312+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at324 : ∀ t:Fin 12,let c:=324+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2at336 : ∀ t:Fin 7,let c:=336+t.val
(∑ s ∈ Finset.range 343,tab 2 (decide (s%7≠0)) (res 343 c s))=7^2*expect c := by decide +kernel
private lemma sum2 (c : Fin 343) : (∑ s∈Finset.range 343,tab 2 (decide (s%7≠0))
    (res 343 c.val s))=7^2*expect c.val := by
  by_cases h0:c.val<12
  · let t:Fin 12:=⟨c.val-0,by omega⟩
    have eq : 0+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at0 t
  by_cases h12:c.val<24
  · let t:Fin 12:=⟨c.val-12,by omega⟩
    have eq : 12+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at12 t
  by_cases h24:c.val<36
  · let t:Fin 12:=⟨c.val-24,by omega⟩
    have eq : 24+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at24 t
  by_cases h36:c.val<48
  · let t:Fin 12:=⟨c.val-36,by omega⟩
    have eq : 36+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at36 t
  by_cases h48:c.val<60
  · let t:Fin 12:=⟨c.val-48,by omega⟩
    have eq : 48+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at48 t
  by_cases h60:c.val<72
  · let t:Fin 12:=⟨c.val-60,by omega⟩
    have eq : 60+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at60 t
  by_cases h72:c.val<84
  · let t:Fin 12:=⟨c.val-72,by omega⟩
    have eq : 72+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at72 t
  by_cases h84:c.val<96
  · let t:Fin 12:=⟨c.val-84,by omega⟩
    have eq : 84+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at84 t
  by_cases h96:c.val<108
  · let t:Fin 12:=⟨c.val-96,by omega⟩
    have eq : 96+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at96 t
  by_cases h108:c.val<120
  · let t:Fin 12:=⟨c.val-108,by omega⟩
    have eq : 108+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at108 t
  by_cases h120:c.val<132
  · let t:Fin 12:=⟨c.val-120,by omega⟩
    have eq : 120+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at120 t
  by_cases h132:c.val<144
  · let t:Fin 12:=⟨c.val-132,by omega⟩
    have eq : 132+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at132 t
  by_cases h144:c.val<156
  · let t:Fin 12:=⟨c.val-144,by omega⟩
    have eq : 144+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at144 t
  by_cases h156:c.val<168
  · let t:Fin 12:=⟨c.val-156,by omega⟩
    have eq : 156+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at156 t
  by_cases h168:c.val<180
  · let t:Fin 12:=⟨c.val-168,by omega⟩
    have eq : 168+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at168 t
  by_cases h180:c.val<192
  · let t:Fin 12:=⟨c.val-180,by omega⟩
    have eq : 180+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at180 t
  by_cases h192:c.val<204
  · let t:Fin 12:=⟨c.val-192,by omega⟩
    have eq : 192+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at192 t
  by_cases h204:c.val<216
  · let t:Fin 12:=⟨c.val-204,by omega⟩
    have eq : 204+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at204 t
  by_cases h216:c.val<228
  · let t:Fin 12:=⟨c.val-216,by omega⟩
    have eq : 216+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at216 t
  by_cases h228:c.val<240
  · let t:Fin 12:=⟨c.val-228,by omega⟩
    have eq : 228+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at228 t
  by_cases h240:c.val<252
  · let t:Fin 12:=⟨c.val-240,by omega⟩
    have eq : 240+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at240 t
  by_cases h252:c.val<264
  · let t:Fin 12:=⟨c.val-252,by omega⟩
    have eq : 252+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at252 t
  by_cases h264:c.val<276
  · let t:Fin 12:=⟨c.val-264,by omega⟩
    have eq : 264+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at264 t
  by_cases h276:c.val<288
  · let t:Fin 12:=⟨c.val-276,by omega⟩
    have eq : 276+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at276 t
  by_cases h288:c.val<300
  · let t:Fin 12:=⟨c.val-288,by omega⟩
    have eq : 288+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at288 t
  by_cases h300:c.val<312
  · let t:Fin 12:=⟨c.val-300,by omega⟩
    have eq : 300+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at300 t
  by_cases h312:c.val<324
  · let t:Fin 12:=⟨c.val-312,by omega⟩
    have eq : 312+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at312 t
  by_cases h324:c.val<336
  · let t:Fin 12:=⟨c.val-324,by omega⟩
    have eq : 324+t.val=c.val := by dsimp [t]; omega
    exact eq ▸ sum2at324 t
  let t:Fin 7:=⟨c.val-336,by omega⟩
  have eq : 336+t.val=c.val := by dsimp [t]; omega
  exact eq ▸ sum2at336 t
private lemma law (e : Fin 3) (c : Fin (modulus e)) : fibers e c.val=7^e.val*expect c.val := by
  rw [fibEq]; fin_cases e
  · exact sum0 c
  · exact sum1 c
  · exact sum2 c
private lemma avoid (s t : ℤ) : form s t≠1 ∧ form s t≠ -1 := by
  have h : (form (s:ZMod 7) (t:ZMod 7))≠1 ∧ form (s:ZMod 7) (t:ZMod 7)≠ -1 :=
    (by decide +kernel : ∀ s t:ZMod 7,form s t≠1 ∧ form s t≠ -1) _ _
  constructor <;> intro e <;> have z:=congrArg (fun v:ℤ => (v:ZMod 7)) e <;> simp only [form,
    Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_one,Int.cast_neg] at z h <;>
      tauto
private lemma congruent (e : Fin 3) (c s t : ℕ) : indexClass (modulus e) c s t ↔
    (s%7≠0 ∨ t%7≠0) ∧ form (s:ℤ) (t:ℤ) ≡ (c:ℤ) [ZMOD (modulus e:ℤ)] := by
  unfold indexClass form; apply and_congr_right; intro _
  change Nat.ModEq (modulus e) (2*s^3) (c+5*t^3) ↔ _
  rw [←Int.natCast_modEq_iff]; push_cast
  simp only [Int.modEq_iff_dvd]; convert Iff.rfl using 2; ring
end PureTwenty
open PureTwenty

/-- **The cubic index form of the cube root of twenty at powers of seven.**
In the basis $1,a,b$ with $a^3=20$, $a^2=2b$, $ab=10$ and $b^2=5a$, the signed
determinant of $1,z,z^2$ for $z=h+sa+tb$ is $2s^3-5t^3$. It cannot be $\pm1$, so the
order has no single generator. For $m=7^e$, $1\le e\le3$, take $s,t$ modulo $m$ not
both divisible by seven. For $c$ of residue $0,1,2,3,4,5,6$ modulo seven, the numbers
of pairs of determinant $c\pmod m$ are respectively $7^{e-1}$ times $18,0,6,9,9,6,0$.
Thus $5\cdot7^{e-1}$ distinct residues occur at each precision.

Source: The underlying problem is posed as an exercise in Peter Stevenhagen, *Number Rings*,
online version of September 23, 2026,
[§4, exercise 16, p. 50](https://websites.math.leidenuniv.nl/algebra/ant.pdf#page=50). -/
public theorem the_cubic_index_form_of_the_cube_root_of_twenty_at_powers_of_seven :
    (∀ z:V,(triple z).det=form (z 1) (z 2) ∧ (triple z).det≠1 ∧ (triple z).det≠ -1 ∧ ¬∀ w,
      generated z w) ∧
    (∀ (e:Fin 3) (c s t:ℕ),indexClass (modulus e) c s t ↔ (s%7≠0 ∨ t%7≠0) ∧ form (s:ℤ)
      (t:ℤ) ≡ (c:ℤ) [ZMOD (modulus e:ℤ)]) ∧
    (∀ (e:Fin 3) (c:Fin (modulus e)),fibers e c.val=7^e.val*expect c.val) ∧
    (∀ e:Fin 3,((Finset.range (modulus e)).filter (fun c => expect c≠0)).card=5*7^e.val) := by
  refine ⟨?_,congruent,law,by decide +kernel⟩; intro z; have h:=avoid (z 1) (z 2); rw [←det z] at h
  exact ⟨det z,h.1,h.2,notAll z h⟩
end MetaMathlibExt
