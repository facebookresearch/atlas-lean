/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Adjacent gap sums from cyclic windows with exactly one marker -/

@[expose] public section
namespace GapWindow
open Finset Polynomial

/-- **A one-marker window takes some zeros from either neighboring gap.**
The exponent is the number of zeros (one less than the window length). The
coefficient counts windows with their start positions, not distinct spellings.
The successor permutation permits several circular components as well as one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
indexed word windows. The one-marker polynomial is local. Defined here. -/
noncomputable def spectrum {I : Type*} [Fintype I] (g : I → Nat) (p : Equiv.Perm I) : ℤ[X] :=
  ∑ i,(∑ a ∈ range (g i+1),X^a)*(∑ b ∈ range (g (p i)+1),X^b)

/-- **The one-marker spectrum detects exactly the multiplicities of adjacent gap sums.**
The finitely many gap lengths are supplied with their names but their circular order is unknown.
If sums distinguish unordered pairs of gap names, the observations determine which
unordered pairs are neighbors. A direction for traversing the circles is not read.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
finite word positions. The gap-adjacency readout is local. Proved here. -/
theorem identify {I : Type*} [Fintype I] [DecidableEq I] (g : I → Nat) (p q : Equiv.Perm I) :
    let hist := fun (u : Equiv.Perm I) k => (univ.filter (fun i => g i+g (u i)=k)).card
    (spectrum g p=spectrum g q ↔ ∀ k,hist p k=hist q k) ∧
      ((∀ i j a b,g i+g j=g a+g b → ({i,j} : Finset I)={a,b}) → spectrum g p=spectrum g q →
        ∀ a b,(∃ i,({i,p i} : Finset I)={a,b}) ↔ ∃ j,({j,q j} : Finset I)={a,b}) := by
  classical
  intro hist; let Z : ℤ[X] := X; let H := fun (u : Equiv.Perm I) => ∑ i : I,Z^(g i+g (u i))
  let L : ℤ[X] := ∑ i,Z^(g i+1)
  have peel (u : Equiv.Perm I) : spectrum g u*(Z-1)^2=Z^2*H u-L-L+Fintype.card I := by
    have each i : ((∑ a ∈ range (g i+1),Z^a)*(∑ b ∈ range (g (u i)+1),Z^b))*(Z-1)^2=
        Z^2*Z^(g i+g (u i))-Z^(g i+1)-Z^(g (u i)+1)+1 := by
      calc _ = ((∑ a ∈ range (g i+1),Z^a)*(Z-1))*((∑ b ∈ range (g (u i)+1),Z^b)*(Z-1)) := by ring
           _ = _ := by rw [geom_sum_mul,geom_sum_mul]; simp only [pow_add,pow_one]; ring
    change (∑ i : I,(∑ a ∈ range (g i+1),Z^a)*(∑ b ∈ range (g (u i)+1),Z^b))*(Z-1)^2=_
    rw [sum_mul]; simp only [each]; rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum]
    have eq := Equiv.sum_comp u (fun i => Z^(g i+1)); rw [eq]; simp [H,L]
  have e1 : spectrum g p=spectrum g q ↔ H p=H q := by
    have nz : Z≠0 := Polynomial.X_ne_zero; have one : Z-1≠0 := Polynomial.X_sub_C_ne_zero 1
    constructor
    · intro eq; have e := (peel p).symm.trans ((congrArg (·*(Z-1)^2) eq).trans (peel q))
      apply mul_left_cancel₀ (pow_ne_zero 2 nz); linear_combination e
    · intro eq; apply mul_right_cancel₀ (pow_ne_zero 2 one); rw [peel,peel,eq]
  have coeff u k : (H u).coeff k=(hist u k : ℤ) := by
    dsimp only [H,Z,hist]; simp [coeff_X_pow,eq_comm]
  have result : spectrum g p=spectrum g q ↔ ∀ k,hist p k=hist q k := by
    rw [e1]; constructor
    · intro e k; have h := congrArg (fun v : ℤ[X] => v.coeff k) e
      simpa only [coeff,Int.natCast_inj] using h
    · intro h; ext k; rw [coeff,coeff,h]
  refine ⟨result,?_⟩; intro sep e a b; have cnt := result.1 e
  have transfer (u v : Equiv.Perm I) (h : ∀ k,hist u k=hist v k) (i : I) :
      ∃ j,({j,v j} : Finset I)={i,u i} := by
    let k := g i+g (u i); have pos : 0<hist u k := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    rw [h] at pos; obtain ⟨j,m⟩ := card_pos.mp pos; exact ⟨j,sep _ _ _ _ (mem_filter.mp m).2⟩
  constructor
  · rintro ⟨i,hi⟩; obtain ⟨j,m⟩ := transfer p q cnt i; exact ⟨j,m.trans hi⟩
  · rintro ⟨i,hi⟩; obtain ⟨j,m⟩ := transfer q p (fun k => (cnt k).symm) i; exact ⟨j,m.trans hi⟩

end GapWindow
