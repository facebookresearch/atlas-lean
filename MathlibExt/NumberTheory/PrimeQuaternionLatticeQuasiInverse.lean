/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open scoped Quaternion Pointwise
open QuaternionAlgebra

namespace MetaMathlibExt
namespace PrimeQuaternionLattice

private abbrev Q (p : ℕ) := ℍ[ℚ,(p:ℚ),(p:ℚ)]
private abbrev E := Fin 4 → ℤ
private def coord {p : ℕ} (x : Q p) := ![x.re,x.imI,x.imJ,x.imK]
private def axis (p : ℕ) (k : Fin 4) (r : ℚ) : Q p :=
  ![⟨r,0,0,0⟩,⟨0,r,0,0⟩,⟨0,0,r,0⟩,⟨0,0,0,r⟩] k
private def idx (i j : Fin 4) : Fin 4 := !![0,1,2,3;1,0,3,2;2,3,0,1;3,2,1,0] i j
private def carry (i j : Fin 4) : ℕ := !![0,0,0,0;0,1,0,1;0,0,1,1;0,1,1,2] i j
private def sign (i j : Fin 4) : ℤ := !![1,1,1,1;1,1,1,1;1,-1,1,-1;1,-1,1,-1] i j
private def gen (p : ℕ) (e : E) (i : Fin 4) := axis p i ((p:ℚ)^e i)
/-- The integer lattice with the four given prime exponents in the standard symbol basis. -/
public def lattice (p : ℕ) (e : Fin 4 → ℤ) : Submodule ℤ ℍ[ℚ,(p:ℚ),(p:ℚ)] :=
  Submodule.span ℤ (Set.range (gen p e))
private lemma gm (p : ℕ) (e : E) (i) : gen p e i ∈ lattice p e :=
  Submodule.subset_span ⟨i,rfl⟩
private lemma ax_smul (p : ℕ) (k : Fin 4) (n : ℤ) (r : ℚ) :
    n • axis p k r=axis p k (n*r) := by fin_cases k <;> ext <;> simp [axis,zsmul_eq_mul]
private lemma ax_mul (p : ℕ) (i j : Fin 4) (r s : ℚ) :
    axis p i r*axis p j s=axis p (idx i j) ((sign i j:ℚ)*((p:ℚ)^carry i j)*r*s) := by
  fin_cases i <;> fin_cases j <;> ext <;> simp [axis,idx,carry,sign]
  ring_nf
  simp
private lemma coord_right {p : ℕ} (x : Q p) (i j : Fin 4) (r : ℚ) :
    coord (x*axis p j r) (idx i j)=sign i j*(p:ℚ)^carry i j*coord x i*r := by
  fin_cases i <;> fin_cases j <;> simp [axis,coord,idx,carry,sign]
  ring_nf
  simp
private lemma coord_left {p : ℕ} (x : Q p) (i j : Fin 4) (r : ℚ) :
    coord (axis p j r*x) (idx i j)=sign j i*(p:ℚ)^carry i j*coord x i*r := by
  fin_cases i <;> fin_cases j <;> simp [axis,coord,idx,carry,sign] <;> ring
private lemma mem {p : ℕ} {u : E} {x : Q p} :
    x ∈ lattice p u ↔ ∀ i, ∃ n : ℤ, coord x i=n*(p:ℚ)^u i := by
  constructor
  · intro h; induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz; intro i; use if i=j then 1 else 0
      fin_cases i <;> fin_cases j <;> simp [gen,axis,coord]
    | zero => intro i; use 0; fin_cases i <;> simp [coord]
    | add a b _ _ ha hb =>
      intro i; obtain ⟨m,hm⟩ := ha i; obtain ⟨n,hn⟩ := hb i; use m+n
      rw [Int.cast_add,add_mul,←hm,←hn]; fin_cases i <;> rfl
    | smul a b _ hb =>
      intro i; obtain ⟨n,hn⟩ := hb i; use a*n; rw [Int.cast_mul,mul_assoc,←hn]
      fin_cases i <;> simp [coord,zsmul_eq_mul]
  · intro h; choose n hn using h
    have eq : x=∑ i, n i • gen p u i := by
      apply QuaternionAlgebra.ext <;> simp only [Fin.sum_univ_four,gen,ax_smul]
      all_goals first | simpa [coord,axis] using hn 0 | simpa [coord,axis] using hn 1
                      | simpa [coord,axis] using hn 2 | simpa [coord,axis] using hn 3
    exact eq ▸ Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (gm p u i))

private lemma reducepow (p : ℕ) (hp : p ≠ 0) (a b : ℤ) (h : b ≤ a) :
    ((p:ℚ)^((a-b).toNat))*(p:ℚ)^b=(p:ℚ)^a := by
  have q : (p:ℚ)≠0 := by exact_mod_cast hp
  rw [←zpow_natCast,←zpow_add₀ q,Int.toNat_of_nonneg (by omega)]; congr 1; omega

private lemma gg (p : ℕ) (hp : p ≠ 0) (u v : E) (i j : Fin 4) :
    gen p u i * gen p v j=axis p (idx i j) (sign i j*(p:ℚ)^(u i+v j+carry i j)) := by
  have q : (p:ℚ)≠0 := by exact_mod_cast hp
  rw [gen,gen,ax_mul,zpow_add₀ q,zpow_add₀ q,zpow_natCast]; ring
private lemma gg_le (p : ℕ) (hp : p ≠ 0) (u v t : E)
    (h : ∀ i j, t (idx i j) ≤ u i + v j + carry i j) : lattice p u * lattice p v ≤ lattice p t := by
  rw [lattice,lattice,Submodule.span_mul_span]; apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩; change gen p u i*gen p v j ∈ lattice p t; rw [gg p hp]
  let a := u i+v j+carry i j; let b := t (idx i j)
  have H := (lattice p t).smul_mem (sign i j*(p:ℤ)^(a-b).toNat) (gm p t (idx i j))
  simp only [gen,ax_smul,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_assoc] at H
  change axis p (idx i j) ((sign i j:ℚ)*((p:ℚ)^(a-b).toNat*(p:ℚ)^b)) ∈ lattice p t at H
  rwa [reducepow p hp a b (h i j)] at H
private lemma prod_eq (p : ℕ) (hp : p ≠ 0) (u v t : E)
    (h : ∀ i j, t (idx i j) ≤ u i + v j + carry i j)
    (sur : ∀ k, ∃ i j, idx i j = k ∧ t k = u i + v j + carry i j) :
    lattice p u*lattice p v=lattice p t := by
  apply le_antisymm (gg_le _ hp _ _ _ h); apply Submodule.span_le.mpr; rintro _ ⟨k,rfl⟩
  change gen p t k ∈ lattice p u*lattice p v
  obtain ⟨i,j,rfl,he⟩ := sur k
  have H := (lattice p u*lattice p v).smul_mem (sign i j)
    (Submodule.mul_mem_mul (gm p u i) (gm p v j)); rw [gg p hp,ax_smul] at H
  have sqsign : (sign i j:ℚ)*(sign i j:ℚ)=1 := by
    exact_mod_cast (by decide +kernel : ∀ i j, sign i j*sign i j=1) i j
  simpa only [gen,he,←mul_assoc,sqsign,one_mul] using H

private lemma extractScale (p : ℕ) (hp : p ≠ 0) (s : ℤ) (hs : s * s = 1) (x : ℚ)
    (a b t : ℤ) (k : ℕ) (e : t = a + b + k) (n : ℤ)
    (h : (s : ℚ) * (p : ℚ) ^ k * x * (p : ℚ) ^ b = n * (p : ℚ) ^ t) :
    x = (s * n : ℤ) * (p : ℚ) ^ a := by
  have q : (p:ℚ)≠0 := by exact_mod_cast hp
  have hs' : (s:ℚ)*(s:ℚ)=1 := by exact_mod_cast hs
  rw [e,zpow_add₀ q,zpow_add₀ q,zpow_natCast] at h
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero k q) (zpow_ne_zero b q))
  push_cast; linear_combination (s:ℚ)*h - (x*(p:ℚ)^k*(p:ℚ)^b)*hs'

/-- Left and right multiplication taking one lattice into another. -/
public def preserves {p : ℕ} (left : Bool) (L T : Submodule ℤ ℍ[ℚ,(p : ℚ),(p : ℚ)])
    (x : ℍ[ℚ,(p : ℚ),(p : ℚ)]) := ∀ y ∈ L, (if left then x * y else y * x) ∈ T
private lemma colon (p : ℕ) (hp : p ≠ 0) (a b t : E)
    (h : ∀ i j, t (idx i j) ≤ a i + b j + carry i j)
    (hit : ∀ i, ∃ j, t (idx i j) = a i + b j + carry i j) (l : Bool) (x : Q p) :
    preserves l (lattice p b) (lattice p t) x ↔ x ∈ lattice p a := by
  have symm (i j) : idx i j=idx j i ∧ carry i j=carry j i :=
    (by decide : ∀ i j, idx i j=idx j i ∧ carry i j=carry j i) i j
  constructor
  · intro H; apply mem.mpr; intro i; obtain ⟨j,hj⟩ := hit i
    obtain ⟨n,hn⟩ := mem.mp (H _ (gm p b j)) (idx i j)
    have sqs (i j) : sign i j*sign i j=1 := (by decide : ∀ i j, sign i j*sign i j=1) i j
    cases l
    · exact ⟨_,extractScale p hp _ (sqs j i) _ _ _ _ _ hj n (by
        simpa only [gen,Bool.false_eq_true,ite_false,coord_left] using hn)⟩
    · exact ⟨_,extractScale p hp _ (sqs i j) _ _ _ _ _ hj n (by
        simpa only [gen,ite_true,coord_right] using hn)⟩
  · intro hx y hy; cases l
    · exact gg_le p hp b a t (fun i j => by
        rw [(symm i j).1,(symm i j).2,add_comm (b i)]; exact h j i) (Submodule.mul_mem_mul hy hx)
    · exact gg_le p hp a b t h (Submodule.mul_mem_mul hx hy)

private abbrev iExp : E := ![2,0,0,0]
private abbrev oExp : E := ![0,1,1,0]
private abbrev jExp : E := ![1,0,0,0]
private abbrev tExp : E := ![0,0,0,-1]
private abbrev rExp : E := ![1,1,1,0]
private lemma table (p : ℕ) (hp : Nat.Prime p) :
    let I := lattice p iExp; let O := lattice p oExp; let J := lattice p jExp
    let T := lattice p tExp; let R := lattice p rExp
    (∀ x l, preserves l I I x ↔ x ∈ O) ∧
    (∀ x, (∀ a ∈ I, ∀ b ∈ I, a*x*b ∈ I) ↔ x ∈ J) ∧
    (∀ x l, preserves l J J x ↔ x ∈ T) ∧ I*J=R ∧ J*I=R ∧ R<O ∧
    ¬ ∃ K : Submodule ℤ (Q p), I*K=O ∧ K*I=O := by
  dsimp only
  have hO := colon p hp.ne_zero oExp iExp iExp (by decide +kernel) (by decide +kernel)
  have hJ := colon p hp.ne_zero jExp iExp oExp (by decide +kernel) (by decide +kernel)
  have hT := colon p hp.ne_zero tExp jExp jExp (by decide +kernel) (by decide +kernel)
  have right := prod_eq p hp.ne_zero iExp jExp rExp (by decide +kernel) (by decide +kernel)
  have left := prod_eq p hp.ne_zero jExp iExp rExp (by decide +kernel) (by decide +kernel)
  have quasi (x : Q p) : (∀ a ∈ lattice p iExp, ∀ b ∈ lattice p iExp, a*x*b ∈ lattice p iExp) ↔
      x ∈ lattice p jExp := by
    rw [←hJ false]; unfold preserves; simp only [Bool.false_eq_true,ite_false]
    exact forall₂_congr fun a ha => hO true (a*x)
  have inO : (1 : Q p) ∈ lattice p oExp := by
    change (⟨1,0,0,0⟩ : Q p) ∈ _
    simpa [gen,axis] using gm p oExp 0
  have notR : (1 : Q p) ∉ lattice p rExp := by
    intro H; obtain ⟨n,hn⟩ := mem.mp H 0
    have e : (1:ℤ)=n*p := by exact_mod_cast (show (1:ℚ)=(n:ℚ)*p by simpa [coord,rExp] using hn)
    exact hp.not_dvd_one (by exact_mod_cast (show (p:ℤ) ∣ 1 from ⟨n,by rwa [mul_comm]⟩))
  have lt' : lattice p rExp<lattice p oExp := by
    refine lt_of_le_of_ne ?_ (fun e => notR (e.symm ▸ inO))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩; fin_cases i
    · have h := (lattice p oExp).smul_mem (p:ℤ) (gm p oExp 0)
      rw [gen,ax_smul] at h
      simpa [gen,rExp,oExp] using h
    all_goals exact gm p oExp _
  refine ⟨fun x l => hO l x,quasi,fun x l => hT l x,right,left,lt',?_⟩
  rintro ⟨K,hK,_⟩; have sub : K≤lattice p jExp := by
    intro x hx; apply (hJ false x).mp; intro a ha
    exact hK ▸ Submodule.mul_mem_mul ha hx
  have down : lattice p iExp*K≤lattice p rExp := by
    rw [←right]; exact Submodule.mul_le.mpr fun _ ha _ hb => Submodule.mul_mem_mul ha (sub hb)
  exact notR (down (hK.symm ▸ inO))

end PrimeQuaternionLattice

open PrimeQuaternionLattice in
/-- **Multiplier orders of a noninvertible quaternion lattice at every prime.**
Let p be any prime, and let i and j anticommute and each square to p over the rationals.
For integers $e_0,e_1,e_2,e_3$ put
$L(e_0,e_1,e_2,e_3)=p^{e_0}\mathbb Z+p^{e_1}\mathbb Zi+p^{e_2}\mathbb Zj+p^{e_3}\mathbb Zij$. The
lattice $I=L(2,0,0,0)$ has left and right multiplier orders both equal to $L(0,1,1,0)$. Its
quasi-inverse, the set of all $x$ with $axb\in I$ for all $a,b\in I$, is $L(1,0,0,0)$, and both
multiplier orders of the quasi-inverse equal $L(0,0,0,-1)$. The product of $I$ and its
quasi-inverse, in either order, is $L(1,1,1,0)$, a proper sublattice of $L(0,1,1,0)$. There is no
two-sided inverse lattice.

Source: John Voight, *Quaternion Algebras*, [Example 16.5.12, p. 259](https://jvoight.github.io/quat-book.pdf#page=279);
the quasi-inverse is defined on p. 257. -/
public theorem multiplier_orders_of_a_noninvertible_quaternion_lattice_at_every_prime
    (p : ℕ) (hp : p.Prime) :
    let I := lattice p ![2,0,0,0]; let O := lattice p ![0,1,1,0]
    let J := lattice p ![1,0,0,0]; let T := lattice p ![0,0,0,-1]; let R := lattice p ![1,1,1,0]
    (∀ x l, preserves l I I x ↔ x ∈ O) ∧
    (∀ x, (∀ a ∈ I, ∀ b ∈ I, a*x*b ∈ I) ↔ x ∈ J) ∧
    (∀ x l, preserves l J J x ↔ x ∈ T) ∧ I*J=R ∧ J*I=R ∧ R<O ∧
    ¬ ∃ K : Submodule ℤ ℍ[ℚ,(p:ℚ),(p:ℚ)], I*K=O ∧ K*I=O := table p hp

end MetaMathlibExt
