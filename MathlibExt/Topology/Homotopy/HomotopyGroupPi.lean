/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Product
public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial

/-!
# Homotopy groups of a product

For a family of pointed spaces `(X i, x i)`, the projections induce a bijection
`HomotopyGroup N (∀ i, X i) x → ∀ i, HomotopyGroup N (X i) (x i)` for every cube index type `N`.
In each positive integer degree, the induced group homomorphism is bijective. For path-connected
factors and ordinary homotopy groups this is Hatcher's Proposition 4.2.

* `HomotopyGroup.pi_mapOfEq_eval_bijective`: the map induced by the projections is bijective, for
  every index type `N` of the cube.
* `HomotopyGroup.pi_mapOfEqMonoidHom_eval_bijective`: the homomorphism
  `π_ (n + 1) (∀ i, X i) x →* ∀ i, π_ (n + 1) (X i) (x i)` induced by the projections is
  bijective.

A generalized loop in the product is the same as a family of generalized loops in the factors, and
likewise for homotopies relative to the boundary of the cube (`ContinuousMap.HomotopyRel.pi`).
Unlike Hatcher's statement, which leaves basepoints implicit and so assumes the factors
path-connected, the statements here fix basepoints and need no connectedness.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022),
  §4.1, Proposition 4.2, p. 343. Page numbers here are those of that edition.
-/

@[expose] public section

open scoped Topology Topology.Homotopy unitInterval

noncomputable section

variable {N ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] {x : ∀ i, X i}

namespace HomotopyGroup

/-- The generalized loop in the product whose components are the given generalized loops. -/
private def genLoopPi (f : ∀ i, Ω^ N (X i) (x i)) : Ω^ N (∀ i, X i) x :=
  ⟨ContinuousMap.pi fun i ↦ (f i : C(I^N, X i)),
    fun y hy ↦ funext fun i ↦ GenLoop.boundary (f i) y hy⟩

/-- **The homotopy sets of a product are the products of the homotopy sets.** Let
$(X_i, x_i)_{i \in \iota}$ be any family of pointed topological spaces and let $N$ be any set.
Then the map
$\pi_N\bigl(\prod_i X_i, x\bigr) \to \prod_i \pi_N(X_i, x_i)$,
$[f] \mapsto ([\mathrm{pr}_i \circ f])_i$, induced by the projections
$\mathrm{pr}_i\colon \prod_j X_j \to X_i$, is bijective.
Here $x=(x_i)_i$. Write $B_N$ for the set of points of $[0,1]^N$ having a coordinate in
$\{0,1\}$. Then $\pi_N(Y,y)$ consists of the continuous maps $[0,1]^N \to Y$ that equal $y$
on $B_N$, modulo homotopies fixed on $B_N$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Proposition 4.2, page 343, which states that $\pi_n\bigl(\prod_\alpha X_\alpha\bigr) \cong
\prod_\alpha \pi_n(X_\alpha)$ for all $n$ and any family of path-connected spaces; it is the case
$N = \{1, \dots, n\}$, here with basepoints and without connectedness. -/
theorem pi_mapOfEq_eval_bijective :
    Function.Bijective fun (a : HomotopyGroup N (∀ i, X i) x) (i : ι) ↦
      mapOfEq (ContinuousMap.eval i) (rfl : ContinuousMap.eval i x = x i) a := by
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
  · induction a using Quotient.inductionOn with | h f => ?_
    induction b using Quotient.inductionOn with | h g => ?_
    have h (i : ι) : GenLoop.Homotopic (GenLoop.mapOfEq (ContinuousMap.eval i) rfl f)
        (GenLoop.mapOfEq (ContinuousMap.eval i) rfl g) := by
      have := congr_fun hab i
      beta_reduce at this
      rw [mapOfEq_mk, mapOfEq_mk] at this
      exact Quotient.exact this
    exact Quotient.sound ⟨ContinuousMap.HomotopyRel.pi fun i ↦ (h i).some⟩
  · refine Quotient.induction_on_pi b fun f ↦ ?_
    exact ⟨⟦genLoopPi f⟧, funext fun i ↦ rfl⟩

/-- **The homotopy groups of a product are the products of the homotopy groups.** Let
$(X_i, x_i)_{i \in \iota}$ be any family of pointed topological spaces. For every $n \ge 0$, the
group homomorphism
$\pi_{n+1}\bigl(\prod_i X_i, x\bigr) \to \prod_i \pi_{n+1}(X_i, x_i)$,
$[f] \mapsto ([\mathrm{pr}_i \circ f])_i$, induced by the projections
$\mathrm{pr}_i\colon \prod_j X_j \to X_i$, is bijective, so it is a group isomorphism. Thus these
homomorphisms are isomorphisms in every degree $k \ge 1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Proposition 4.2, page 343, stated there for path-connected spaces with basepoints left implicit.
-/
theorem pi_mapOfEqMonoidHom_eval_bijective (n : ℕ) :
    Function.Bijective (MonoidHom.pi fun i : ι ↦
      mapOfEqMonoidHom (N := Fin (n + 1)) (ContinuousMap.eval i)
        (rfl : ContinuousMap.eval i x = x i)) :=
  pi_mapOfEq_eval_bijective

end HomotopyGroup
