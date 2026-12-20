/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic

namespace MetaMathlibExt
namespace LeidenGenerators
/-- The order $\mathbb Z[\alpha]$ with $\alpha^2=\alpha+285$, as `QuadraticAlgebra ℤ 285 1`; its
discriminant is $1+4\cdot285=1141$. -/
public abbrev O := QuadraticAlgebra ℤ 285 1
/-- Indices for the seven pairs $(p,r)$ of the theorem. -/
public abbrev I := Fin 7
/-- The primes $2,3,5,7,11,13$. -/
@[expose] public def primes : Fin 6 → ℕ := ![2,3,5,7,11,13]
/-- The prime of each pair: $3,3,5,5,7,13,13$. -/
@[expose] public def p : I → ℤ := ![3,3,5,5,7,13,13]
/-- The residue of each pair: $0,1,0,1,4,4,10$. The theorem shows that these are exactly the
roots of $X^2-X-285$ modulo the primes $p\le13$. -/
@[expose] public def r : I → ℤ := ![0,1,0,1,4,4,10]
/-- The coefficient $y$ of each pair's generators: $244,244,18,18,2797,1,1$. The theorem shows
that it is the least nonnegative $y$ of a generator $x+y\alpha$ of the ideal `idealAt i`. -/
@[expose] public def yMin : I → ℤ := ![244,244,18,18,2797,1,1]
/-- The coefficient $x$ of each pair's generators: $3999,-4243,295,-313$, then $45841$ when
`other` is `true` and $-48638$ when it is `false`, then $-17,16$. -/
@[expose] public def xMin (other : Bool) : I → ℤ :=
  ![3999,-4243,295,-313,if other then 45841 else -48638,-17,16]
/-- The element $x+y\alpha$ of $O$. -/
@[expose] public def elem (x y : ℤ) : O := ⟨x,y⟩
/-- The ideal $(p,\alpha-r)$ of $O$ for the $i$-th pair, spanned by $p$ and $-r+\alpha$. -/
public def idealAt (i : I) := Ideal.span ({elem (p i) 0,elem (-(r i)) 1}:Set O)
private lemma prodN (x y u v : ℤ) : elem x y*elem u v=elem (x*u+285*y*v) (x*v+y*u+y*v) := by
  ext <;> dsimp [elem]; ring
private lemma addE (x y u v : ℤ) : elem x y+elem u v=elem (x+u) (y+v) := rfl
private lemma emb {x y u v : ℤ} : elem x y=elem u v ↔ x=u ∧ y=v := by simp [elem]
private lemma gives (i : I) (other : Bool) :
    Ideal.span {elem (xMin other i) (yMin i)} = idealAt i := by
  let x:=xMin other i; let y:=yMin i; let q:=p i; let t:=r i
  have h := (by decide +kernel : ∀ (i:I) (o:Bool),
    let x:=xMin o i; let y:=yMin i; let q:=p i; let t:=r i
    (x+t*y)/q*q-y*t=x ∧ x^2+x*y-285*y^2= -q ∧
    x*((t*(x+y)+285*y)/q)+285*y*(-(x+t*y)/q)= -t ∧
    x*(-(x+t*y)/q)+y*((t*(x+y)+285*y)/q)+y*(-(x+t*y)/q)=1) i other
  apply le_antisymm
  · apply Ideal.span_le.mpr; rintro _ (rfl : _=elem _ _)
    apply Ideal.mem_span_pair.mpr; refine ⟨elem ((x+t*y)/q) 0,elem y 0,?_⟩
    rw [prodN,prodN,addE,emb]; exact ⟨by simpa [x,y,q,t,sub_eq_add_neg] using h.1,by ring⟩
  · apply Ideal.span_le.mpr; intro z hz; rcases (Set.mem_insert_iff.mp hz) with e|e
    · subst z; apply Ideal.mem_span_singleton.mpr; refine ⟨elem (-(x+y)) y,?_⟩
      rw [prodN,emb]; constructor
      · dsimp [q,x,y] at *; linear_combination h.2.1
      · ring
    · obtain rfl:=Set.mem_singleton_iff.mp e
      apply Ideal.mem_span_singleton.mpr
      refine ⟨elem ((t*(x+y)+285*y)/q) (-(x+t*y)/q),?_⟩
      rw [prodN,emb]; exact ⟨h.2.2.1.symm,h.2.2.2.symm⟩
private lemma normOf (i : I) (x y : ℤ) (h : Ideal.span {elem x y} = idealAt i) :
    (elem x y).norm=p i ∨ (elem x y).norm= -p i := by
  have h1:=gives i false
  have eq:Ideal.span {elem x y}=Ideal.span {elem (xMin false i) (yMin i)} := h.trans h1.symm
  have dvd1:elem x y∣elem (xMin false i) (yMin i) := Ideal.mem_span_singleton.mp
    (eq ▸ Ideal.subset_span rfl)
  have dvd2:elem (xMin false i) (yMin i)∣elem x y := Ideal.mem_span_singleton.mp
    (eq.symm ▸ Ideal.subset_span rfl)
  have mulD {a b:O} (h:a∣b) : a.norm∣b.norm := map_dvd QuadraticAlgebra.norm h
  have z:Int.natAbs ((elem x y).norm)=Int.natAbs ((elem (xMin false i) (yMin i)).norm) :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr (mulD dvd1)) (Int.natAbs_dvd_natAbs.mpr (mulD dvd2))
  have a:=(by decide +kernel : ∀ i:I,(elem (xMin false i) (yMin i)).norm= -p i) i
  rw [a,Int.natAbs_neg,Int.natAbs_eq_natAbs_iff] at z; exact z
private lemma residue (i : I) (x y : ℤ) (h : Ideal.span {elem x y} = idealAt i)
    : (x+r i*y)%(p i)=0 := by
  have m:elem x y∈idealAt i := h ▸ Ideal.subset_span rfl
  obtain ⟨⟨u,v⟩,⟨w,t⟩,e⟩:=Ideal.mem_span_pair.mp m
  change elem u v*_+elem w t*_=elem x y at e
  rw [prodN,prodN,addE,emb] at e
  have root:=(by decide +kernel : ∀ i:I,(r i)^2-r i-285=p i*((r i^2-r i-285)/p i)) i
  apply Int.emod_eq_zero_of_dvd; refine ⟨u+r i*v-t*((r i^2-r i-285)/p i),?_⟩
  rw [←e.1,←e.2]; linear_combination -t*root
private def work (i : I) (y : ℤ) (neg : Bool) := let q:=if neg then -(p i) else p i
  let d:=1141*y^2+4*q; let a:=d.sqrt
  [((a-y)/2),((-a-y)/2)].all (fun x => decide (((elem x y).norm=q ∧ (x+r i*y)%p i=0) →
    y=yMin i ∧ (x=xMin false i ∨ x=xMin true i)))
private lemma allY (i : I) (y : ℤ) (lo : 0 ≤ y) (hi : y ≤ yMin i)
    (neg : Bool) : work i y neg = true := by
  have max:=(by decide : ∀ i:I,yMin i≤2797) i
  let a:Fin 53:=⟨y.toNat/53,by omega⟩; let b:Fin 53:=⟨y.toNat%53,Nat.mod_lt _ (by decide)⟩
  have eq:y=((53*a.val+b.val:ℕ):ℤ) := by dsimp [a,b]; omega
  rw [eq] at hi ⊢
  exact (by decide +kernel : ∀ (i:I) (a b:Fin 53) (neg:Bool),let y:ℤ:=53*a.val+b.val
    y≤yMin i → work i y neg=true) i a b neg hi
private lemma minProof (i : I) (x y : ℤ) (lo : 0 ≤ y) (h : Ideal.span {elem x y} = idealAt i) :
    yMin i≤y ∧ (y=yMin i → x=xMin false i ∨ x=xMin true i) := by
  by_cases hi:y≤yMin i
  · let neg : Bool := decide ((elem x y).norm= -p i)
    let q:=if neg then -(p i) else p i
    have eq:(elem x y).norm=q := by
      by_cases negN:(elem x y).norm= -p i
      · simpa only [q,neg,decide_eq_true negN,ite_true] using negN
      · simpa only [q,neg,decide_eq_false negN,Bool.false_eq_true,ite_false] using
          (normOf i x y h).resolve_right negN
    have sq:1141*y^2+4*q=(2*x+y)^2 := by have e:x*x+1*x*y-285*y*y=q := eq; linear_combination -4*e
    have xs:x∈[((1141*y^2+4*q).sqrt-y)/2,(-(1141*y^2+4*q).sqrt-y)/2] := by
      rw [sq,pow_two,Int.sqrt_eq,Int.natCast_natAbs]; rcases le_total 0 (2*x+y) with z|z
      · simp [abs_of_nonneg z]
      · simp [abs_of_nonpos z]
    have v:=of_decide_eq_true (List.all_eq_true.mp (allY i y lo hi neg) x xs) ⟨eq,residue i x y h⟩
    exact ⟨v.1.ge,fun _ => v.2⟩
  · exact ⟨by omega,by omega⟩
end LeidenGenerators
open LeidenGenerators

/-- **Least coefficient generators for the small primes at discriminant 1141.**
Let $O=\mathbb Z[\alpha]$, $\alpha^2=\alpha+285$, with discriminant 1141. For
$p=2,3,5,7,11,13$, take the roots $r$ of $X^2-X-285$ modulo $p$. There are none for 2
or 11. For the ideals $(p,\alpha-r)$ take generators $x+y\alpha$ with least nonnegative
$y$. At $(p,r)=(3,0),(3,1),(5,0),(5,1)$ the pairs are $(3999,244),(-4243,244),(295,18)$
and $(-313,18)$. At $(7,4)$ both $(-48638,2797)$ and $(45841,2797)$ attain the minimum.
At $(13,4),(13,10)$ they are $(-17,1),(16,1)$. All have norm $-p$.

Source: The underlying problem is posed as an exercise in Peter Stevenhagen, *Number Rings*,
2026 version, [§7, example 7.1 and exercise 1, pp. 69–71](https://websites.math.leidenuniv.nl/algebra/ant.pdf#page=70). -/
public theorem least_coefficient_generators_for_the_small_primes_at_discriminant_1141 :
    (∀ (j:Fin 6) (a:ℕ),a<primes j → ((a^2)%primes j=(a+285)%primes j ↔ ∃ i:I,p i=primes j ∧
      r i=a)) ∧
    (∀ (i:I) (o:Bool),Ideal.span {elem (xMin o i) (yMin i)}=idealAt i ∧ (elem (xMin o i)
      (yMin i)).norm= -p i) ∧
    (∀ (i:I) (x y:ℤ),0≤y → Ideal.span {elem x y}=idealAt i → yMin i≤y ∧ (y=yMin i →
      x=xMin false i ∨ x=xMin true i)) := by
  refine ⟨?_,fun i o => ⟨gives i o,(by decide +kernel : ∀ i o,(elem (xMin o i)
    (yMin i)).norm= -p i) i o⟩,minProof⟩
  intro j a h; have b:=(by decide : ∀ j:Fin 6,primes j≤13) j
  exact (by decide +kernel : ∀ (j:Fin 6) (a:Fin 13),a.val<primes j →
    (a.val^2%primes j=(a.val+285)%primes j ↔ ∃ i:I,p i=primes j ∧ r i=a.val)) j ⟨a,by omega⟩ h
end MetaMathlibExt
