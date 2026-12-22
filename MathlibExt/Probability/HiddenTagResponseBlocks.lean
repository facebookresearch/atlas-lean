/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Joint hidden tag blocks from separate paired-report surveys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines comparison by event tests. The identification of
whole latent response blocks and their multiplicities is local.
-/

@[expose] public section

namespace MathlibExt.Probability.HiddenTagResponseBlocks
open Matrix Finset

variable {X Y I J T : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable [DecidableEq I] [DecidableEq J]

private theorem rankKeep (A : Matrix X I ℝ) (B : Matrix I Y ℝ)
    (L : Matrix I X ℝ) (R : Matrix Y I ℝ) (left : L * A = 1) (right : B * R = 1)
    (D : Matrix I I ℝ) : (A*D*B).rank=D.rank := by
  apply le_antisymm ((rank_mul_le_left ..).trans (rank_mul_le_right ..))
  have e : L*(A*D*B)*R=D := by calc
    _ = (L*A)*D*(B*R) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [left,right,Matrix.one_mul,Matrix.mul_one]
  calc
    D.rank = (L*(A*D*B)*R).rank := congrArg Matrix.rank e.symm
    _ ≤ _ := (rank_mul_le_left ..).trans (rank_mul_le_right ..)

/-- **Separate tag readings recover whole joint response blocks and their hidden populations.**
Two finite reports are conditionally independent given a hidden class. Absorb its mass
into its left response column, so the baseline report table factors as $AB$. For each
instrument read a second table with its own scalar tag multiplying each hidden class.
Assume the left factor has a left inverse and the right factor a right inverse in each
model. At least two reference classes have the same complete tag profile. No inverse or
hidden roster is assumed to be shared; the rival must have a repeated profile as well.
Equal baseline and single-tag tables determine the aggregate report table after weighting
by *any* function of the entire tag profile, with no joint-tag survey. They also fix the
number of hidden classes having each exact profile. Coordinates may tie separately or
together; for classes sharing a whole profile, the conclusions concern their block as a
whole. All three conclusions hold for arbitrary real matrices; stochastic factors and class
masses give the independent-report interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan discusses comparison of finite output laws by tests. The
reconstruction of joint tag profiles and hidden multiplicities from separate weighted reports is
local. -/
theorem recover (A : Matrix X I ℝ) (B : Matrix I Y ℝ) (C : Matrix X J ℝ) (D : Matrix J Y ℝ)
    (s : I → T → ℝ) (t : J → T → ℝ) (pooled : ¬Function.Injective s)
    (refLeft : ∃ L : Matrix I X ℝ, L * A = 1) (refRight : ∃ R : Matrix Y I ℝ, B * R = 1)
    (altLeft : ∃ L : Matrix J X ℝ, L * C = 1) (altRight : ∃ R : Matrix Y J ℝ, D * R = 1)
    (base : A * B = C * D)
    (meters : ∀ z, A * diagonal (fun i ↦ s i z) * B = C * diagonal (fun j ↦ t j z) * D) :
    (∀ f : (T → ℝ) → ℝ, A*diagonal (fun i ↦ f (s i))*B=C*diagonal (fun j ↦ f (t j))*D) ∧
      (∀ v : T → ℝ, Nat.card {i // s i=v}=Nat.card {j // t j=v}) ∧ ¬Function.Injective t := by
  classical
  obtain ⟨L,l⟩ := refLeft; obtain ⟨R,r⟩ := refRight
  obtain ⟨U,u⟩ := altLeft; obtain ⟨V,v⟩ := altRight
  let H := L*C
  have hb : H*D=B := by
    calc
      _ = L*(C*D) := Matrix.mul_assoc ..
      _ = L*(A*B) := by rw [base]
      _ = _ := by rw [←Matrix.mul_assoc,l,Matrix.one_mul]
  have ah : A*H=C := by calc
    _ = (A*H)*(D*V) := by rw [v,Matrix.mul_one]
    _ = (A*B)*V := by rw [←Matrix.mul_assoc,Matrix.mul_assoc A H D,hb]
    _ = _ := by rw [base,Matrix.mul_assoc,v,Matrix.mul_one]
  have intertwine (z) : diagonal (fun i ↦ s i z)*H=H*diagonal (fun j ↦ t j z) := by
    let P := diagonal (fun i ↦ s i z); let Q := diagonal (fun j ↦ t j z)
    have m := congrArg (fun Z : Matrix X Y ℝ ↦ L*Z*V) (meters z)
    change L*(A*P*B)*V=L*(C*Q*D)*V at m
    have bv : B*V=H := by rw [←hb,Matrix.mul_assoc,v,Matrix.mul_one]
    calc
      _ = (L*A)*(P*(B*V)) := by rw [l,Matrix.one_mul,bv]
      _ = L*(A*P*B)*V := by simp only [Matrix.mul_assoc]
      _ = _ := m
      _ = (L*C)*Q*(D*V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [v,Matrix.mul_one]
  have support (i j) (nz : H i j≠0) : s i=t j := by
    funext z; have e := congrArg (fun Z : Matrix I J ℝ ↦ Z i j) (intertwine z)
    simp only [diagonal_mul,mul_diagonal] at e
    exact mul_left_cancel₀ nz (by linarith only [e] : H i j*s i z=H i j*t j z)
  have joint (f : (T → ℝ) → ℝ) : A*diagonal (fun i ↦ f (s i))*B=C*diagonal (fun j ↦ f (t j))*D := by
    have commute : diagonal (fun i ↦ f (s i))*H=H*diagonal (fun j ↦ f (t j)) := by
      ext i j; rw [diagonal_mul,mul_diagonal]
      by_cases zero : H i j=0
      · simp [zero]
      · rw [support i j zero,mul_comm]
    rw [←hb,←ah,←Matrix.mul_assoc _ H D,Matrix.mul_assoc A _ H,commute]
    simp only [Matrix.mul_assoc]
  have pop (z : T → ℝ) : Nat.card {i // s i=z}=Nat.card {j // t j=z} := by
    let hit := fun y : T → ℝ ↦ if y=z then (1:ℝ) else 0
    have eq := congrArg Matrix.rank (joint hit)
    rw [rankKeep _ _ L R l r,rankKeep _ _ U V u v,rank_diagonal,rank_diagonal] at eq
    simp [hit] at eq
    simpa only [Nat.card_eq_fintype_card] using eq
  refine ⟨joint,pop,?_⟩
  obtain ⟨i,j,same,ne⟩ := Function.not_injective_iff.mp pooled
  let A₀ := {k // s k=s i}; let B₀ := {k // t k=s i}
  have e : Fintype.card A₀=Fintype.card B₀ := by
    simpa only [Nat.card_eq_fintype_card] using pop (s i)
  let f := Fintype.equivOfCardEq e
  let x : A₀ := ⟨i,rfl⟩; let y : A₀ := ⟨j,same.symm⟩
  intro inj; apply ne
  have xy : f x=f y := Subtype.ext (inj ((f x).property.trans (f y).property.symm))
  exact congrArg Subtype.val (f.injective xy)

end MathlibExt.Probability.HiddenTagResponseBlocks
