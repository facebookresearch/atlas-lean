/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-! # Target-conditioned child-swap enumerators -/

@[expose] public section
namespace FlipInventory
open BinaryTree Finset Polynomial

/-- **A swap mask makes an independent Boolean choice at each original internal node.**
Labels identify observations and may repeat. A true choice exchanges the two children.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered full binary shapes. Defined here. -/
abbrev Mask {A : Type*} : BinaryTree A → Type
  | nil => Unit | node _ l r => Bool × Mask l × Mask r

/-- **The finite mask domain distinguishes all choices, including invisible swaps.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the two child positions. Defined here. -/
@[instance_reducible] def domain {A : Type*} : (t : BinaryTree A) → Fintype (Mask t)
  | nil => inferInstanceAs (Fintype Unit)
  | node _ l r => letI := domain l; letI := domain r
                  inferInstanceAs (Fintype (Bool × Mask l × Mask r))

/-- **Applying a mask gives its ordered target and its number of selected swaps.**
Swapping two identical children is still charged once if the mask requests it.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary parse shapes. Defined here. -/
def play {A : Type*} : (t : BinaryTree A) → Mask t → BinaryTree A × Nat
  | nil,_ => (nil,0)
  | node a l r,(b,x,y) => let (u,i) := play l x; let (v,j) := play r y
                          (if b then node a v u else node a u v,i+j+b.toNat)

/-- **The target polynomial combines straight and exchanged child matches at each root.**
Mismatched roots give zero and an exchanged root contributes a factor of $X$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes the binary tree setting. Defined here. -/
noncomputable def poly {A : Type*} [DecidableEq A] : BinaryTree A → BinaryTree A → Polynomial Nat
  | nil,nil => 1 | nil,node .. | node ..,nil => 0
  | node a l r,node b u v => if a=b then poly l u*poly r v+X*(poly l v*poly r u) else 0

/-- **The coefficient at a cost counts precisely the masks attaining that cost and target.**
Summing the target polynomials over all distinct outputs gives $(1+X)^N$ for $N$
internal nodes. For a single terminal the unique mask costs zero. Symmetries can
produce several different masks for the same target even at the same cost.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the ordered full binary tree model. Proved here. -/
theorem census {A : Type*} [DecidableEq A] (t u : BinaryTree A) :
    let _ := domain t
    (∀ k,(poly t u).coeff k=(univ.filter (fun m : Mask t => play t m=(u,k))).card) ∧
    (∑ v ∈ univ.image (fun m : Mask t => (play t m).1),poly t v)=(1+X)^t.numNodes := by
  classical
  intro _
  let inst (v : BinaryTree A) := domain v
  let mass (t u : BinaryTree A) :=
    ∑ m : Mask t,if (play t m).1=u then (X : Polynomial Nat)^(play t m).2 else 0
  have prod (l r x y : BinaryTree A) : mass l x*mass r y=
      ∑ i : Mask l,∑ j : Mask r,if (play l i).1=x ∧ (play r j).1=y then
        (X : Polynomial Nat)^((play l i).2+(play r j).2) else 0 := by
    simp only [mass,sum_mul,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    split_ifs <;> simp_all [pow_add]
  have law (s v : BinaryTree A) : poly s v=mass s v := by
    induction s generalizing v with
    | nil => cases v <;> simp [poly,mass,play,Mask]
    | node a l r il ir =>
      cases v with
      | nil => change 0=∑ m : Bool × Mask l × Mask r,_
               rw [Fintype.sum_prod_type,Fintype.sum_bool]; simp [play]
      | node b x y =>
        change (if a=b then _ else _)=∑ m : Bool × Mask l × Mask r,_
        rw [Fintype.sum_prod_type,Fintype.sum_bool]; simp only [Fintype.sum_prod_type,play]
        by_cases eq : a=b
        · subst b; simp only [ite_true,il,ir,prod,mul_sum]; rw [add_comm]; apply congrArg₂ (·+·)
          · apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
            split_ifs <;> simp_all [pow_succ,mul_comm]
          · apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; split_ifs <;> simp_all
        · simp [eq]
  have total (s : BinaryTree A) :
      (∑ m : Mask s,(X : Polynomial Nat)^(play s m).2)=(1+X)^s.numNodes := by
    induction s with
    | nil => simp [Mask,play,numNodes]
    | node a l r il ir =>
      change (∑ m : Bool × Mask l × Mask r,_) = _
      rw [Fintype.sum_prod_type,Fintype.sum_bool]; simp only [Fintype.sum_prod_type,play]
      simp [pow_add,←sum_mul,←mul_sum,numNodes,il,ir]; ring
  constructor
  · intro k; rw [law]; simp only [mass,finsetSum_coeff,card_filter]; apply sum_congr rfl; intro m _
    obtain ⟨z,j⟩ := play t m
    by_cases e : z=u <;> by_cases h : k=j <;> simp [e,h,coeff_X_pow]; omega
  · simp_rw [law]; dsimp only [mass]; rw [sum_comm,←total]; apply sum_congr rfl; intro i _
    rw [sum_ite_eq]; simp

end FlipInventory
