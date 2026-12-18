/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

/-!
# Fibers of three binary pair sums with prescribed total

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §6.3.
-/

/-- **Lifts of three pair sums and a total in characteristic two.**
Let $G$ be an abelian group in which $g+g=0$ for all $g$. Given $u,v,w,s\in G$,
count the ordered quadruples $(x,y,x',y')\in G^4$ satisfying $x+y=u$, $x'+y=v$,
$x+x'=w$, and $x+y+x'+y'=s$. There are $|G|$ such quadruples when $u+v=w$
(equivalently $u+v+w=0$) and none otherwise, where $|G|$ is `Nat.card G`, so the count is $0$
when $G$ is infinite. In the compatible case any value of $y$
determines a unique lift, independently of the prescribed total.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §6.3, pp. 33–34, for the three pair sums and their zero-sum relation. The full fiber count is derived here. -/
public theorem binary_three_pair_sums_fiber_card {G : Type*} [AddCommGroup G]
    [DecidableEq G] (h₂ : ∀ g : G, g + g = 0) (u v w s : G) :
    Nat.card {z : (G × G) × (G × G) // z.1.1 + z.1.2 = u ∧ z.2.1 + z.1.2 = v ∧
      z.1.1 + z.2.1 = w ∧ z.1.1 + z.1.2 + z.2.1 + z.2.2 = s} =
      if u + v = w then Nat.card G else 0 := by
  let T := {z : (G × G) × (G × G) // z.1.1+z.1.2=u ∧ z.2.1+z.1.2=v ∧
    z.1.1+z.2.1=w ∧ z.1.1+z.1.2+z.2.1+z.2.2=s}
  by_cases h : u+v=w
  · rw [ite_eq_left h]; apply Nat.card_congr
    refine { toFun := fun z : T => z.1.1.2
             invFun := fun y => ⟨((u-y,y),(v-y,s-(u+(v-y)))),?h⟩
             left_inv := ?left
             right_inv := fun _ => rfl }
    case h y =>
      simp only [sub_add_cancel]; refine ⟨trivial,trivial,?_,by abel⟩
      calc u-y+(v-y) = u+v-(y+y) := by abel
           _ = w := by rw [h₂,sub_zero,h]
    case left =>
      rintro ⟨⟨⟨x,y⟩,x',y'⟩,hxy,hx',-,hs⟩; apply Subtype.ext
      dsimp only at *; subst u; subst v; subst s; simp
  · rw [ite_eq_right h]; change Nat.card T = 0
    have : IsEmpty T := by
      constructor; rintro ⟨⟨⟨x,y⟩,x',y'⟩,hu,hv,hw,-⟩; apply h
      dsimp only at *; rw [←hu,←hv,←hw]
      calc x+y+(x'+y) = x+x'+(y+y) := by abel
           _ = _ := by rw [h₂,add_zero]
    simp
