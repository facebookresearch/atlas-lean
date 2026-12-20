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
import Mathlib.Tactic

namespace MetaMathlibExt
namespace DedekindDepth
open Matrix Polynomial
/-- Coordinates of an element $h+s\alpha+t\beta$ of the order in the basis $1,\alpha,\beta$,
where $\alpha^3+\alpha^2-2\alpha+8=0$ and $2\beta=\alpha^2+\alpha$. -/
public abbrev V := Fin 3 → ℤ
/-- The multiplication table of the order in the basis $1,\alpha,\beta$: `times x y` gives the
coordinates of the product of the elements with coordinates `x` and `y`. -/
public def times (x y : V) : V := ![x 0*y 0-4*(x 1*y 2+x 2*y 1)-2*x 2*y 2,
  x 0*y 1+x 1*y 0-x 1*y 1+x 1*y 2+x 2*y 1-2*x 2*y 2,
  x 0*y 2+x 2*y 0+2*x 1*y 1+x 2*y 2]
/-- The coordinates of $1$. -/
public def one : V := ![1,0,0]
/-- `power z n` gives the coordinates of $z^n$, computed with `times`. -/
public def power (z : V) : ℕ → V
  | 0 => one
  | n+1 => times z (power z n)
/-- The matrix whose columns are the coordinates of $1$, $z$ and $z^2$. -/
public def triple (z : V) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => (![one,z,times z z]:Fin 3 → V) j i
/-- The index form $F(s,t)=2s^3+s^2t-st^2+2t^3$, in any commutative ring. -/
public def form {A : Type*} [CommRing A] (s t : A) := 2*s^3+s^2*t-s*t^2+2*t^3
private lemma det (z : V) : (triple z).det = form (z 1) (z 2) := by
  rw [Matrix.det_fin_three]; simp [triple,one,times,form]; ring
/-- `inSpan z w` says that `w` is an integer combination of $1$, $z$ and $z^2$. -/
public def inSpan (z w : V) := ∃ a b c:ℤ,∀ i,w i=a*one i+b*z i+c*times z z i
private lemma cube (z : V) : inSpan z (times z (times z z)) := by
  refine ⟨((z 0)*((z 0)-(z 1)+(z 2))*((z 0)+(z 2))+(-4*(z 2))*((z 1)-2*(z 2))*(z 2)+(-4*(z
    1)-2*(z 2))*(z 1)*(2*(z 1))-(z 0)*((z 1)-2*(z 2))*(2*(z 1))-(-4*(z 2))*(z 1)*((z 0)+(z
      2))-(-4*(z 1)-2*(z 2))*((z 0)-(z 1)+(z 2))*(z 2)),((-4*(z 2))*(z 1)+(-4*(z 1)-2*(z
        2))*(z 2)+((z 1)-2*(z 2))*(2*(z 1))-(z 0)*((z 0)-(z 1)+(z 2))-(z 0)*((z 0)+(z 2))-((z
        0)-(z 1)+(z 2))*((z 0)+(z 2))),((z 0)+((z 0)-(z 1)+(z 2))+((z 0)+(z 2))),?_⟩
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
/-- `generated z w` says that `w` is an integer polynomial in `z`: an integer combination of
finitely many powers of `z`. -/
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
/-- The modulus $2^{e+1}$ for `e : Fin 6`, that is, $2,4,\ldots,64$. -/
public def modulus (e : Fin 6) := 2^(e.val+1)
/-- `depth q s t` is $\gcd(q,F(s,t))$. -/
public def depth (q s t : ℕ) := Int.gcd q (form (s:ℤ) (t:ℤ))
/-- `number e j` counts the pairs $s,t$ below `modulus e`, not both even, whose `depth` is
$2^j$. -/
public def number (e : Fin 6) (j : Fin 7) := let q:=modulus e
  ∑ s ∈ Finset.range q,((Finset.range q).filter (fun t => (s%2=1 ∨ t%2=1) ∧
    depth q s t=2^j.val)).card
private lemma evenF (s t : ℤ) : 2∣form s t := by
  have ra : s%2=0 ∨ s%2=1 := by omega
  have rb : t%2=0 ∨ t%2=1 := by omega
  obtain ⟨a,ea⟩ : ∃ a,s=2*a+s%2 := ⟨s/2,by omega⟩
  obtain ⟨b,eb⟩ : ∃ b,t=2*b+t%2 := ⟨t/2,by omega⟩
  rcases ra with h|h <;> rcases rb with k|k <;> rw [h] at ea <;> rw [k] at eb <;> rw [ea,eb] <;>
      unfold form <;> ring_nf <;> omega
private lemma nu (e : Fin 6) (j : Fin 7) : number e j=(if j.val=0 ∨ e.val+1<j.val then 0 else if
    j.val=e.val+1 then 3*2^e.val else 3*2^(2*(e.val+1)-j.val-2)) := by
  fin_cases e
  · revert j; decide +kernel
  · revert j; decide +kernel
  · revert j; decide +kernel
  · revert j; decide +kernel
  · revert j; decide +kernel
  · revert j; decide +kernel
end DedekindDepth
open DedekindDepth

/-- **Dyadic index depths in Dedekind’s nonmonogenic cubic order.**
Use the integral basis $1,\alpha,\beta$ with $\alpha^3+\alpha^2-2\alpha+8=0$ and
$2\beta=\alpha^2+\alpha$. For $z=h+s\alpha+t\beta$, the determinant for $1,z,z^2$ is
$F=2s^3+s^2t-st^2+2t^3$. It is always even and equals 2 at $z=\alpha$. No single
element generates the order. For $1\le e\le6$, take $s,t$ modulo $2^e$, at least one odd.
The number with $\gcd(2^e,F)=2^j$ is $3\cdot2^{2e-j-2}$ for $1\le j<e$ and
$3\cdot2^{e-1}$ at $j=e$. At modulus 64 the six counts are $1536,768,384,192,96,96$.

Source: The underlying problem is posed as an exercise in Peter Stevenhagen, *Number Rings*,
online version of 23 September 2026,
[§4, exercises 14–15, p. 50](https://websites.math.leidenuniv.nl/algebra/ant.pdf#page=50). -/
public theorem dyadic_index_depths_in_dedekinds_nonmonogenic_cubic_order :
    (∀ z:V,(triple z).det=form (z 1) (z 2) ∧ 2∣(triple z).det ∧ ¬∀ w,generated z w) ∧
    (triple ![0,1,0]).det=2 ∧ ∀ (e:Fin 6) (j:Fin 7),number e j=(if j.val=0 ∨
      e.val+1<j.val then 0 else if j.val=e.val+1 then 3*2^e.val else
        3*2^(2*(e.val+1)-j.val-2)) := by
  refine ⟨?_,?_,nu⟩
  · intro z; have h:2∣(triple z).det := det z ▸ evenF _ _
    exact ⟨det z,h,notAll z ⟨by omega,by omega⟩⟩
  · rw [det]; decide +kernel
end MetaMathlibExt
