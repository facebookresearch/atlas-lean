/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace MetaMathlibExt
namespace HurwitzThirteen
public abbrev Q := ℤ × ℤ × ℤ × ℤ
public abbrev normFiber (n : ℕ) (v : Q) := let (a,b,c,d):=v
  a%2=b%2 ∧ a%2=c%2 ∧ a%2=d%2 ∧ a^2+b^2+c^2+d^2=4*(n:ℤ)
public def product (u v : Q) : Q := let (a,b,c,d):=u; let (e,f,g,h):=v
  ((a*e-b*f-c*g-d*h)/2,(a*f+b*e+c*h-d*g)/2,(a*g-b*h+c*e+d*f)/2,(a*h+b*g-c*f+d*e)/2)
public def unit : Fin 24 → Q := ![(-2,0,0,0),(-1,-1,-1,-1),(-1,-1,-1,1),(-1,-1,1,-1),(-1,-1,1,
    1),(-1,1,-1,-1),(-1,1,-1,1),(-1,1,1,-1),(-1,1,1,1),(0,-2,0,0),(0,0,-2,0),(0,0,0,-2),(0,0,
      0,2),(0,0,2,0),(0,2,0,0),(1,-1,-1,-1),(1,-1,-1,1),(1,-1,1,-1),(1,-1,1,1),(1,1,-1,-1),(1,
      1,-1,1),(1,1,1,-1),(1,1,1,1),(2,0,0,0)]
public def rep : Fin 4 → Q := ![(2,2,2,0),(2,2,0,2),(2,2,0,-2),(2,2,-2,0)]
private def point (i j k l : Fin 7) : Q := ((i.val:ℤ)-3,(j.val:ℤ)-3,(k.val:ℤ)-3,(l.val:ℤ)-3)
private lemma bounds (n : ℕ) (hn : n ≤ 3) (v : Q) (h : normFiber n v) : ∃ i j k l,
    point i j k l=v := by
  obtain ⟨a,b,c,d⟩:=v; obtain ⟨_,_,_,e⟩:=h
  have bound (z : ℤ) (hz : z^2≤12) : -3≤z ∧ z≤3 := by constructor <;> by_contra! h <;> nlinarith
  have lim : (n:ℤ)≤3 := by exact_mod_cast hn
  obtain ⟨ha,ha'⟩:=bound a (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d])
  obtain ⟨hb,hb'⟩:=bound b (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d])
  obtain ⟨hc,hc'⟩:=bound c (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d])
  obtain ⟨hd,hd'⟩:=bound d (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c])
  refine ⟨⟨(a+3).toNat,by omega⟩,⟨(b+3).toNat,by omega⟩,⟨(c+3).toNat,by omega⟩,
    ⟨(d+3).toNat,by omega⟩,?_⟩; unfold point; simp only [Prod.mk.injEq]; omega
private lemma uniqueUnit (v : Q) : normFiber 1 v ↔ ∃! i,unit i=v := by
  constructor
  · intro h; obtain ⟨i,j,k,l,rfl⟩:=bounds 1 (by decide) _ h
    have cov := (by decide +kernel : ∀ i j k l,normFiber 1 (point i j k l) → ∃ r,
      unit r=point i j k l) i j k l h
    obtain ⟨r,hr⟩:=cov
    exact ⟨r,hr,fun t ht => (by decide +kernel : ∀ u v,unit u=unit v → u=v) _ _ (ht.trans hr.symm)⟩
  · rintro ⟨i,rfl,_⟩; exact (by decide +kernel : ∀ i,normFiber 1 (unit i)) i
public def coset (z : Fin 24 × Fin 4) := product (unit z.1) (rep z.2)
private lemma uniqueCoset (v : Q) : normFiber 3 v ↔ ∃! z,coset z=v := by
  constructor
  · intro h; obtain ⟨i,j,k,l,rfl⟩:=bounds 3 (by decide) _ h
    have cov := (by decide +kernel : ∀ i j k l,normFiber 3 (point i j k l) → ∃ z,
      coset z=point i j k l) i j k l h
    obtain ⟨r,hr⟩:=cov
    exact ⟨r,hr,fun t ht => (by decide +kernel : ∀ u v,coset u=coset v → u=v) _ _
      (ht.trans hr.symm)⟩
  · rintro ⟨i,rfl,_⟩; exact (by decide +kernel : ∀ i,normFiber 3 (coset i)) i
public local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
public abbrev R := ZMod 13
public def mat (v : Q) : R × R × R × R := let (a,b,c,d):=v
  (a+3*c+4*d,b+4*c-3*d,-b+4*c-3*d,a-3*c-4*d)
public def act (v : Q) (x : Fin 14) : Fin 14 := let (a,b,c,d):=mat v
  let (s,t):R×R := if x=13 then (1,0) else ((x.val:ℕ),1)
  let y:=c*s+d*t; if y=0 then 13 else Fin.ofNat 14 ((a*s+b*t)/y).val
public def orbit : Fin 14 → Fin 3 := ![0,1,2,0,0,2,2,1,2,2,2,1,1,0]
public def neighbours (x : Fin 14) (j : Fin 3) := (Finset.univ.filter fun u => orbit (act
    (rep u) x)=j).card
public def weights : Fin 3 → Fin 3 → ℕ := ![![1,0,3],![0,1,3],![2,2,0]]
public abbrev V := ℤ × ℤ × ℤ
public abbrev harmonic (x : V) := 4*x.1+4*x.2.1+6*x.2.2=0
public def T (x : V) : V := (x.1+3*x.2.2,x.2.1+3*x.2.2,2*x.1+2*x.2.1)
public def eig (a b : ℤ) : V := (a+3*b,-a+3*b,-4*b)
private lemma eigen (x : V) (h : harmonic x) : (T x=x ↔ ∃ a,x=eig a 0) ∧
    (T x=(-3:ℤ) • x ↔ ∃ b,x=eig 0 b) ∧ ((∃ a b,x=eig a b) ↔ 4∣x.2.2) := by
  rcases x with ⟨x,y,z⟩; change 4*x+4*y+6*z=0 at h
  simp only [T,eig,Prod.mk.injEq,Prod.smul_mk,Int.zsmul_eq_mul,zero_add,add_zero,mul_zero,neg_zero]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro e; exact ⟨x,by omega⟩
  · rintro ⟨a,e⟩; omega
  · intro e; exact ⟨-(z/4),by omega⟩
  · rintro ⟨b,e⟩; omega
  · rintro ⟨a,b,e⟩; exact ⟨-b,by omega⟩
  · rintro ⟨k,e⟩; exact ⟨x+3*k,-k,by omega⟩
public def hclass (x : V) : ZMod 2 := ((x.2.2/2:ℤ):ZMod 2)
private lemma kernel (x : V) (h : harmonic x) : hclass x=0 ↔ ∃ a b,x=eig a b := by
  rw [(eigen x h).2.2]; unfold hclass; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold harmonic at h; omega
public def count (b : Bool) := 1 + (Finset.univ.filter fun z:ZMod 3×ZMod 3 => let (x, y):=z
  y^2+x*y+y=if b then x^3-x^2-3*x+3 else x^3-5*x-8).card
end HurwitzThirteen
open HurwitzThirteen

/-- **Two integral Hecke eigenlines on the Hurwitz edges at thirteen.**
The Hurwitz units act on $\mathbb P^1(\mathbb F_{13})$ with orbits $\{\infty,0,3,4\}$,
$\{1,7,11,12\}$ and $\{2,5,6,8,9,10\}$. Write a Hurwitz quaternion as
$(a+bi+cj+dk)/2$ with four integers of the same parity. There are 24 of norm one and 96 of
norm three; the latter are the four left cosets represented by $1+i\pm j,1+i\pm k$.
At the cube root of unity $3\bmod13$, these cosets give the correspondence
$(a,b,c)\mapsto(a+3c,b+3c,2a+2b)$ on the harmonic lattice $4a+4b+6c=0$.
Its two integral eigenlines are generated by $(1,-1,0)$ and $(3,3,-4)$; together they have
index two, measured by $c/2\bmod2$. Their eigenvalues 1 and $-3$ are the traces at 3 on
$y^2+xy+y=x^3-5x-8$ and $y^2+xy+y=x^3-x^2-3x+3$, respectively. Matching the traces
does not require an analytic identification.

Source: Henri Darmon, *Rational points on modular elliptic curves*,
[posed as an exercise in Chapter 6, Exercise 3(a)–(d), p. 76](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=86). -/
public theorem two_integral_hecke_eigenlines_on_the_hurwitz_edges_at_thirteen :
    (∀ v,normFiber 1 v ↔ ∃! i,unit i=v) ∧ (∀ v,normFiber 3 v ↔ ∃! z,coset z=v) ∧
    (∀ x y,orbit x=orbit y ↔ ∃ i,act (unit i) x=y) ∧ (∀ x j,neighbours x j=weights (orbit x) j) ∧
    (∀ x,harmonic x → (T x=x ↔ ∃ a,x=eig a 0) ∧ (T x=(-3:ℤ) • x ↔ ∃ b,x=eig 0 b)) ∧
    (∀ x,harmonic x → (hclass x=0 ↔ ∃ a b,x=eig a b)) ∧
    (∀ x y,harmonic x → harmonic y → hclass (x+y)=hclass x+hclass y) ∧
    harmonic (0,-3,2) ∧ hclass (0,-3,2)=1 ∧ count false=3 ∧ count true=7 := by
  refine ⟨uniqueUnit,uniqueCoset,by decide +kernel,by decide +kernel,
    fun x h => ⟨(eigen x h).1,(eigen x h).2.1⟩,kernel,?_,by decide,by decide,by decide,by decide⟩
  intro x y hx hy; unfold harmonic at hx hy; unfold hclass; rw [←Int.cast_add]; congr 1
  change (x.2.2+y.2.2)/2=_; omega
end MetaMathlibExt
