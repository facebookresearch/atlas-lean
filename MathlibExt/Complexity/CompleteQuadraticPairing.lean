/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
private abbrev K := ZMod 2
private abbrev Word (n : ℕ) := Fin n → K
private def Q {n} (x : Word n) := ∑ i, ∑ j, if i<j then x i*x j else 0
private def NF (n k : ℕ) := ∃ (U : Word n →ₗ[K] (Fin k → K × K)) (L : Word n →ₗ[K] K),
  Function.Surjective U ∧ ∀ x, Q x=L x+∑ i,(U x i).1*(U x i).2

private lemma step {n k : ℕ} (ih : NF n k) : NF (n+2) (k+1) := by
  obtain ⟨U,L,sur,rep⟩ := ih
  let tail (x : Word (n+2)) : Word n := fun i => x i.succ.succ
  let sum (x : Word (n+2)) := ∑ j,tail x j
  have add x y : sum (x+y)=sum x+sum y := by simp [sum,tail,sum_add_distrib]
  have smul (c : K) x : sum (c • x)=c*sum x := by simp [sum,tail,mul_sum]
  let V : Word (n+2) →ₗ[K] (Fin (k+1) → K × K) :=
    { toFun := fun x => Fin.cons (x 0+sum x,x 1+sum x) (U (tail x))
      map_add' := by
        intro x y; funext i; refine Fin.cases ?_ (fun j => ?_) i
        · simp [add,add_assoc,add_left_comm]
        · change U (tail x+tail y) j=_; rw [map_add]; rfl
      map_smul' := by
        intro c x; funext i; refine Fin.cases ?_ (fun j => ?_) i
        · simp [smul,mul_add]
        · change U (c • tail x) j=_; rw [map_smul]; rfl }
  let D : Word (n+2) →ₗ[K] K :=
    { toFun := fun x => L (tail x)+sum x
      map_add' := by intro x y; change L (tail x+tail y)+_=_; rw [map_add,add]; abel
      map_smul' := by intro c x; change L (c • tail x)+_=_; rw [map_smul,smul]; simp [mul_add] }
  refine ⟨V,D,?_,?_⟩
  · intro v; obtain ⟨y,hy⟩ := sur (fun j => v j.succ)
    let a := (v 0).1-∑ j,y j; let b := (v 0).2-∑ j,y j
    let x : Word (n+2) := Fin.cons a (Fin.cons (α := fun _ : Fin (n+1) => K) b y)
    have eq : tail x=y := by funext j; simp [tail,x]
    refine ⟨x,?_⟩; funext i; refine Fin.cases ?_ (fun j => ?_) i
    · change (x 0+sum x,x 1+sum x)=v 0; simp [sum,eq,x,a,b,Fin.cons_one]
    · change U (tail x) j=v j.succ; rw [eq,hy]
  · intro x
    have decomp : Q x=x 0*x 1+(x 0+x 1)*sum x+Q (tail x) := by
      dsimp only [Q,sum,tail]; simp [Fin.sum_univ_succ, ← mul_sum,add_mul]; ring
    have bit : ∀ b : ZMod 2, b^2=b := by decide
    have two : (2:K)=0 := by decide
    rw [decomp,rep,Fin.sum_univ_succ]; change _=L (tail x)+sum x+
      ((x 0+sum x)*(x 1+sum x)+∑ i,(U (tail x) i).1*(U (tail x) i).2)
    linear_combination -bit (sum x) - two * sum x

/-- **The complete quadratic Boolean gate has a full pairing of linear measurements.**
For $n$ binary inputs, sum the products over all unordered pairs in the field of two
elements. After subtracting a linear term the value is the sum of products of
$\lfloor n/2\rfloor$ pairs of linear measurements. Their joint map is onto: every
assignment of all $2\lfloor n/2\rfloor$ measured bits occurs. Thus the paired forms are
independent in both even and odd dimension.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.20, p. 166, referring to (6.8) on p. 165, which asks for the
rank and a normal form for the complete quadratic without using Dickson’s theorem. The paired
linear measurements, their surjectivity certificate and the affine remainder are constructed
here. -/
theorem complete_quadratic_pairing (n : ℕ) :
    ∃ (U : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n / 2) → ZMod 2 × ZMod 2))
      (L : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2), Function.Surjective U ∧
        ∀ x, (∑ i, ∑ j, if i < j then x i * x j else 0) = L x + ∑ i, (U x i).1 * (U x i).2 := by
  change NF n (n/2)
  induction n using Nat.twoStepInduction with
  | zero => change NF 0 0; refine ⟨0,0,fun v => ⟨0,Subsingleton.elim ..⟩,?_⟩; simp [Q]
  | one => change NF 1 0; refine ⟨0,0,fun v => ⟨0,Subsingleton.elim ..⟩,?_⟩; simp [Q]
  | more n ih _ => simpa only [show (n+2)/2=n/2+1 by omega] using step ih

end MathlibExt.Complexity
