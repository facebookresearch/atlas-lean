/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace OrdinaryProfiles
public abbrev M (p : ℕ) := ZMod (p^3)
/-- The norm for a cyclic group of order pⁿ acting by multiplication by u. -/
public def norm (p : ℕ) (u : M p) (n : ℕ) := ∑ j ∈ Finset.range (p^n),u^j
public def fixed (p : ℕ) [NeZero (p ^ 3)] (u : M p) (n : ℕ) := Finset.univ.filter fun x:M p =>
    u^(p^n)*x=x
public def cycles (p : ℕ) [NeZero (p ^ 3)] (u : M p) (n : ℕ) := (fixed p u n).filter fun x =>
    norm p u n*x=0
public def boundaries (p : ℕ) [NeZero (p ^ 3)] (u : M p) (n : ℕ) := (fixed p u n).image fun
    x => (u-1)*x
/-- The coefficient of a cocycle representative with stride d, taken modulo h. -/
public def index {p : ℕ} (d h : ℕ) (x : M p) := x.val/d%h
public def count2 := 1 + (Finset.univ.filter fun z:ZMod 2×ZMod 2 =>
    z.2^2+z.1*z.2=z.1^3-115*z.1+392).card
public def count5 := 1 + (Finset.univ.filter fun z:ZMod 5×ZMod 5 =>
    z.2^2+z.2=z.1^3-z.1^2-10*z.1-20).card
namespace At2
public abbrev K := M 2
public def h : Fin 5→ℕ := ![1,1,2,4,4]
public def d : Fin 5→ℕ := ![8,4,2,1,1]
public def b : Fin 5→ℕ := ![8,4,4,4,4]
public def nrm : Fin 5→K := ![1,6,4,0,0]
public abbrev cl (n : Fin 5) (x : K) := index (d n) (h n) x
private lemma nvalid : ∀ n : Fin 5,norm 2 5 n.val=nrm n := by decide +kernel
private lemma Btest : ∀ (n : Fin 5) (x : K),x∈boundaries 2 5 n.val ↔ x.val%b n=0 := by
  have sets : ∀ n : Fin 5,boundaries 2 5 n.val=Finset.univ.filter fun x:K => x.val%b n=0 := by
    decide +kernel
  intro n x; rw [sets]; simp
private lemma Ktest : ∀ (n : Fin 5) (x : K),x∈cycles 2 5 n.val ↔ x.val%d n=0 := by
  intro n x; rw [cycles,Finset.mem_filter,nvalid,fixed,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  revert x n; decide +kernel
private lemma eqClass (n : Fin 5) (x y : K) (hx : x ∈ cycles 2 5 n.val)
    (hy : y ∈ cycles 2 5 n.val) :
    (x-y∈boundaries 2 5 n.val ↔ cl n x=cl n y) ∧ cl n (x+y)=(cl n x+cl n y)%h n := by
  rw [Ktest] at hx hy; rw [Btest]
  exact (by decide +kernel : ∀ (n : Fin 5) (x y : K),x.val%d n=0 → y.val%d n=0 →
    ((x-y).val%b n=0 ↔ cl n x=cl n y) ∧ cl n (x+y)=(cl n x+cl n y)%h n) n x y hx hy
private lemma surj (n : Fin 5) (j : Fin (h n)) : (d n*j.val:K)∈cycles 2 5 n.val ∧ cl n
    (d n*j.val)=j.val := by
  rw [Ktest]; revert j n; decide +kernel
private lemma sizes (n : Fin 5) : (fixed 2 5 n.val).card=(![4,8,8,8,8]:Fin 5→ℕ) n ∧
    (cycles 2 5 n.val).card=(![1,2,4,8,8]:Fin 5→ℕ) n ∧ (boundaries 2 5 n.val).card=(![1,2,2,2,
      2]:Fin 5→ℕ) n := by
  unfold cycles; rw [nvalid]; revert n; decide +kernel
private lemma infl (j : Fin 4)
    (x : K) (h : x ∈ cycles 2 5 j.castSucc.val) : x ∈ cycles 2 5 j.succ.val ∧
    cl j.succ x=((d j.castSucc/d j.succ)*cl j.castSucc x)%At2.h j.succ := by
  rw [Ktest] at h; rw [Ktest]
  exact (by decide +kernel : ∀ (j : Fin 4) (x : K),x.val%d j.castSucc=0 → x.val%d j.succ=0 ∧
    cl j.succ x=((d j.castSucc/d j.succ)*cl j.castSucc x)%At2.h j.succ) j x h
public def result := (∀ n:Fin 5,norm 2 5 n.val=nrm n) ∧
    (∀ n:Fin 5,(fixed 2 5 n.val).card=(![4,8,8,8,8]:Fin 5→ℕ) n ∧ (cycles 2 5 n.val).card=(![1,
      2,4,8,8]:Fin 5→ℕ) n ∧ (boundaries 2 5 n.val).card=(![1,2,2,2,2]:Fin 5→ℕ) n) ∧
    (∀ n x y,x∈cycles 2 5 n.val → y∈cycles 2 5 n.val → (x-y∈boundaries 2 5 n.val ↔ cl n x=cl
      n y) ∧ cl n (x+y)=(cl n x+cl n y)%h n) ∧
    (∀ n (j : Fin (h n)),(d n*j.val:K)∈cycles 2 5 n.val ∧ cl n (d n*j.val)=j.val) ∧
    (∀ (j : Fin 4) (x:K),x∈cycles 2 5 j.castSucc.val → x∈cycles 2 5 j.succ.val ∧
      cl j.succ x=((d j.castSucc/d j.succ)*cl j.castSucc x)%h j.succ)
private lemma complete : result := ⟨nvalid,sizes,eqClass,surj,infl⟩
end At2
namespace At5
public abbrev K := M 5
public def h : Fin 5→ℕ := ![1,1,1,5,5]
public def d : Fin 5→ℕ := ![125,25,5,1,1]
public def b : Fin 5→ℕ := ![125,25,5,5,5]
public def nrm : Fin 5→K := ![1,80,25,0,0]
public abbrev cl (n : Fin 5) (x : K) := index (d n) (h n) x
private lemma nvalid : ∀ n : Fin 5,norm 5 96 n.val=nrm n := by decide +kernel
private lemma Btest : ∀ (n : Fin 5) (x : K),x∈boundaries 5 96 n.val ↔ x.val%b n=0 := by
  have sets : ∀ n : Fin 5,boundaries 5 96 n.val=Finset.univ.filter fun x:K => x.val%b n=0 := by
    decide +kernel
  intro n x; rw [sets]; simp
private lemma Ktest : ∀ (n : Fin 5) (x : K),x∈cycles 5 96 n.val ↔ x.val%d n=0 := by
  intro n x; rw [cycles,Finset.mem_filter,nvalid,fixed,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  revert x n; decide +kernel
private lemma eqClass (n : Fin 5) (x y : K) (hx : x ∈ cycles 5 96 n.val)
    (hy : y ∈ cycles 5 96 n.val) :
    (x-y∈boundaries 5 96 n.val ↔ cl n x=cl n y) ∧ cl n (x+y)=(cl n x+cl n y)%h n := by
  rw [Ktest] at hx hy; rw [Btest]
  exact (by decide +kernel : ∀ (n : Fin 5) (x y : K),x.val%d n=0 → y.val%d n=0 →
    ((x-y).val%b n=0 ↔ cl n x=cl n y) ∧ cl n (x+y)=(cl n x+cl n y)%h n) n x y hx hy
private lemma surj (n : Fin 5) (j : Fin (h n)) : (d n*j.val:K)∈cycles 5 96 n.val ∧ cl n
    (d n*j.val)=j.val := by
  rw [Ktest]; revert j n; decide +kernel
private lemma sizes (n : Fin 5) : (fixed 5 96 n.val).card=(![5,25,125,125,125]:Fin 5→ℕ) n ∧
    (cycles 5 96 n.val).card=(![1,5,25,125,125]:Fin 5→ℕ) n ∧
      (boundaries 5 96 n.val).card=(![1,5,25,25,25]:Fin 5→ℕ) n := by
  unfold cycles; rw [nvalid]; revert n; decide +kernel
private lemma infl (j : Fin 4) (x : K) (h : x ∈ cycles 5 96 j.castSucc.val) : x ∈ cycles 5 96
    j.succ.val ∧
    cl j.succ x=((d j.castSucc/d j.succ)*cl j.castSucc x)%At5.h j.succ := by
  rw [Ktest] at h; rw [Ktest]
  exact (by decide +kernel : ∀ (j : Fin 4) (x : K),x.val%d j.castSucc=0 → x.val%d j.succ=0 ∧
    cl j.succ x=((d j.castSucc/d j.succ)*cl j.castSucc x)%At5.h j.succ) j x h
public def result := (∀ n:Fin 5,norm 5 96 n.val=nrm n) ∧
    (∀ n:Fin 5,(fixed 5 96 n.val).card=(![5,25,125,125,125]:Fin 5→ℕ) n ∧
      (cycles 5 96 n.val).card=(![1,5,25,125,125]:Fin 5→ℕ) n ∧
        (boundaries 5 96 n.val).card=(![1,5,25,25,25]:Fin 5→ℕ) n) ∧
    (∀ n x y,x∈cycles 5 96 n.val → y∈cycles 5 96 n.val → (x-y∈boundaries 5 96 n.val ↔ cl n
      x=cl n y) ∧ cl n (x+y)=(cl n x+cl n y)%h n) ∧
    (∀ n (j : Fin (h n)),(d n*j.val:K)∈cycles 5 96 n.val ∧ cl n (d n*j.val)=j.val) ∧
    (∀ (j : Fin 4) (x:K),x∈cycles 5 96 j.castSucc.val → x∈cycles 5 96 j.succ.val ∧
      cl j.succ x=((d j.castSucc/d j.succ)*cl j.castSucc x)%h j.succ)
private lemma complete : result := ⟨nvalid,sizes,eqClass,surj,infl⟩
end At5
end OrdinaryProfiles
open OrdinaryProfiles

/-- **Cyclic first cohomology of two ordinary elliptic reductions.**
For y²+xy=x³−115x+392 at 2 and y²+y=x³−x²−10x−20 at 5, the reductions have 4 and 5 points.
The traces are −1 and 1; the respective unit roots of u²−aₚu+p modulo p³ are 5 and 96.
Use the ordinary étale torsion identification: geometric p³-torsion on the reduction is
cyclic of order p³ with Frobenius u. For 0≤n≤4 let Aₙ be fixed by u to the power pⁿ.
For the cyclic group of order pⁿ the first cohomology is the norm kernel modulo (u−1)Aₙ.

At 2 the fixed groups have orders 4,8,8,8,8 and the norm residues are 1,6,4,0,0.
The cyclic cohomology groups have orders 1,1,2,4,4. The class of 2 modulo 8 at n=2
inflates to twice a generator at n=3. At 5 the fixed groups have orders 5,25,125,125,125,
the norms are 1,80,25,0,0 and the cyclic cohomology orders are 1,1,1,5,5. In both cases
the class of 1 generates at n=3 and 4, and inflation between these levels is an isomorphism.

Source: Ralph Greenberg, *Introduction to Iwasawa Theory for Elliptic Curves*,
[posed as exercises in 2.2 and 2.12, pp. 27–29; exercise 4.3, p. 54](https://sites.math.washington.edu/~greenber/Park.ps#page=31). -/
public theorem cyclic_first_cohomology_of_two_ordinary_elliptic_reductions :
    count2=4 ∧ count5=5 ∧ (∀ u : M 2,(u.val%2≠0 ∧ u^2-(-1)*u+2=0) ↔ u=5) ∧
    (∀ u : M 5,(u.val%5≠0 ∧ u^2-(1)*u+5=0) ↔ u=96) ∧ At2.result ∧ At5.result :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,At2.complete,
    At5.complete⟩
end MetaMathlibExt
