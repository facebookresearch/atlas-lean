/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SignedChromaticExpansion

open SimpleGraph SimpleGraph.SignedChromatic Finset

private abbrev triangle := (⊤ : SimpleGraph (Fin 3))
private abbrev neg : Sym2 (Fin 3) → Bool := fun _ => true
private abbrev pos : Sym2 (Fin 3) → Bool := fun _ => false
-- Two fixed colors on the left and one interchanged pair on the right.
private def mixed : Bool ⊕ Bool → Bool ⊕ Bool
  | .inl x => .inl x
  | .inr x => .inr (!x)

-- All three negative edges make an unbalanced cycle. Every proper subset is balanced:
-- the subsets of sizes 0,1,2 contribute x³, -3x², 3x; the full subset contributes -y.
example : balanceCheck triangle neg = false ∧ stats triangle neg = (0, 1) ∧
    stats triangle pos = (1, 0) ∧ stats (⊥ : SimpleGraph (Fin 3)) neg = (3, 0) := by
  decide +kernel

example : subsetEval triangle neg 4 2 = 26 ∧ count triangle neg mixed = 26 ∧
    subsetEval triangle pos 4 2 = 24 ∧ count triangle pos mixed = 24 := by decide +kernel

-- With the ordinary three colors the signed triangle has eight colorings; with the zero-free
-- pair it has two (constant sign). The all-positive triangle has six and zero, respectively.
example : count triangle neg (Option.map (@negatePair 1)) = 8 ∧
    count triangle neg (@negatePair 1) = 2 ∧ count triangle pos (Option.map (@negatePair 1)) = 6 ∧
    count triangle pos (@negatePair 1) = 0 := by decide +kernel

example : (polynomial triangle neg (1 : ℤ)).eval 3 = 8 := by
  rw [← subsetEval_spec]; decide +kernel

-- Switching at vertex 0 turns two negative edges positive but does not balance the cycle.
example : balanceCheck triangle (switchSign neg (fun x => decide (x = 0))) = false ∧
    count triangle (switchSign neg (fun x => decide (x = 0))) mixed = 26 := by decide +kernel

-- On a triangle plus an isolate, the isolate has four choices even when the triangle is
-- unbalanced. The full edge set has one balanced and one unbalanced component.
private abbrev withIsolate : SimpleGraph (Fin 4) := fromRel fun x y => x.val < 3 ∧ y.val < 3
private instance : DecidableRel withIsolate.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x.val < 3 ∧ y.val < 3) ∨ (y.val < 3 ∧ x.val < 3))))
example : stats withIsolate (fun _ => true) = (1, 1) ∧
    count withIsolate (fun _ => true) mixed = 104 := by decide +kernel

-- Zero colors give one coloring of the empty graph and none of a graph with an isolate.
example : subsetEval (⊥ : SimpleGraph (Fin 0)) (fun _ => true) 0 0 = 1 ∧
    subsetEval (⊥ : SimpleGraph (Fin 1)) (fun _ => true) 0 0 = 0 := by decide +kernel

-- Coefficients of x³−3x²+3x−y in the two independent variables. The last term, and only
-- that term, is removed by the zero-free specialization. Check the formal coefficient too.
example : coeffEval triangle neg 3 0 = 1 ∧ coeffEval triangle neg 2 0 = -3 ∧
    coeffEval triangle neg 1 0 = 3 ∧ coeffEval triangle neg 0 1 = -1 := by decide +kernel

example : ((polynomial triangle neg (Polynomial.X : Polynomial ℤ)).coeff 0).coeff 1 = -1 := by
  rw [← coeffEval_spec]; decide +kernel

-- Test the polynomial identity away from palette sizes: at zero, `X - 1` is negative.
open scoped Classical in
example : (∑ S ∈ (univ : Finset (Finset (Fin 3))).filter
    (fun S : Finset (Fin 3) => triangle.IsIndepSet (S : Set (Fin 3))),
    (polynomial (triangle.induce (S : Set (Fin 3))ᶜ) (fun e => neg (e.map Subtype.val)) (0 : ℤ)).eval (-1)) = -1 := by
  have h := congrArg (Polynomial.eval (0 : ℤ)) (zero_class_polynomial triangle neg)
  rw [Polynomial.eval_finsetSum] at h
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    zero_sub] at h
  have val : (polynomial triangle neg (1 : ℤ)).eval 0 = -1 := by
    rw [← subsetEval_spec]; decide +kernel
  convert h.symm.trans val using 1
  apply Finset.sum_congr
  · ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro S _; congr <;> apply Subsingleton.elim

-- Nat.card of an infinite family of balanced isolates is zero, not its cardinality as a cardinal.
example : balancedCount (⊥ : SimpleGraph ℕ) (fun _ => false) = 0 := by
  classical
  let G : SimpleGraph ℕ := ⊥
  have good : Balanced G (fun _ => false) := (G.exists_side_iff_forall_isCycle_even _).mp
    ⟨fun _ => false, fun {_ _} _ => rfl⟩
  have inj : Function.Injective G.connectedComponentMk := fun _ _ h =>
    SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.exact h)
  have _ : Infinite G.ConnectedComponent := Infinite.of_injective _ inj
  exact (counts_of_balanced G _ good).1.trans
    (Nat.card_eq_zero_of_infinite (α := G.ConnectedComponent))
