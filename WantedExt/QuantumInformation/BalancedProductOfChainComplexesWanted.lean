/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.BinaryShortComplex
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.LinearAlgebra.TensorProduct.Balanced

/-!
# Balanced products of based binary complexes

We work on the direct sum of the chain groups, with an integer degree on each basis index.
Thus the inputs need not be bounded or have finite rank. The group acts on the basis indices;
`IsCancelSMul` expresses freeness. Each orbit of indices gives one free group-algebra summand.

## References

* [N. P. Breuckmann and J. N. Eberhardt, *Balanced Product Quantum Codes*
  (§IV.A.1, §IV.B–D, pp. 13–15)][breuckmann2021balancedv3].
-/

namespace Cslib.CodingTheory

open MulOpposite
open scoped MonoidAlgebra TensorProduct

local notation "𝔽₂" => ZMod 2

/-- **Balanced product of binary chain complexes.** Let a finite group $G$ act freely on
homogeneous binary bases of two complexes, on the right on $A$ and on the left on $B$.
The actions preserve degrees and the group-algebra linear differentials lower degree by one
and square to zero. In the binary tensor product the span of $ag\otimes b-a\otimes gb$ as
$g$ runs over $G$ is the entire relation space for tensoring over $\mathbb F_2[G]$. The
quotient has a basis of anti-diagonal orbits of pairs, graded by the sum of the degrees.
The orbit set times $G$ is in bijection with the set of pairs of input basis indices.
The quotient carries a square-zero differential of degree $-1$ sending $[a,b]$ to
$[d_A a,b]+[a,d_B b]$, where brackets denote classes of pure tensors.

For graphs, use two equivariant endpoint maps on each basis. They fix vertices (degree zero),
send edges (degree one) to vertices and sum on chains to the boundary. The product is a square
complex in degrees zero through two: taking endpoints in each coordinate descends to commuting
face operations, and the boundary sums the four faces (a vertex coordinate contributes twice
and cancels). For finite graphs, counting vertices and edges in each input, the number of
product cells is $|A||B|/|G|$. There is a numbering of the cells by degree giving a binary
short complex with the indicated boundary coefficients.

Source: [N. P. Breuckmann and J. N. Eberhardt, *Balanced Product Quantum Codes*
(§IV.A.1, §IV.B.1–2, Fig. 8, §IV.C and §IV.D.1, pp. 13–15)][breuckmann2021balancedv3].
The source does not prove the cell count or the full graph assertion without its additional
restriction on edges joining vertices in the same orbit. -/
public def_wanted balancedProductOfChainComplexes
    (G : Type*) [Group G] [Finite G]
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module 𝔽₂ A] [Module 𝔽₂ B]
    [Module 𝔽₂[G]ᵐᵒᵖ A] [Module 𝔽₂[G] B]
    {X Y : Type*} [MulAction Gᵐᵒᵖ X] [MulAction G Y]
    [IsCancelSMul Gᵐᵒᵖ X] [IsCancelSMul G Y]
    (a : Module.Basis X 𝔽₂ A) (b : Module.Basis Y 𝔽₂ B)
    (p : X → ℤ) (q : Y → ℤ) (dA : Module.End 𝔽₂[G]ᵐᵒᵖ A) (dB : Module.End 𝔽₂[G] B) :
    let ι := MonoidAlgebra.of 𝔽₂ G
    (∀ g x, a (op g • x) = op (ι g) • a x ∧ p (op g • x) = p x) →
    (∀ g y, b (g • y) = ι g • b y ∧ q (g • y) = q y) →
    dA.comp dA = 0 → dB.comp dB = 0 →
    (∀ x x', a.repr (dA (a x)) x' ≠ 0 → p x' = p x - 1) →
    (∀ y y', b.repr (dB (b y)) y' ≠ 0 → q y' = q y - 1) →
    let rel := fun u v : X × Y ↦ ∃ g : G, v = (op g • u.1, g⁻¹ • u.2)
    let C := Quot rel
    let cell := fun x y ↦ Quot.mk rel (x, y)
    let T := TensorProduct.Balanced 𝔽₂ 𝔽₂[G] A B
    let pair := TensorProduct.Balanced.mk 𝔽₂ 𝔽₂[G] A B
    { data : Module.Basis C 𝔽₂ T × (C → ℤ) × Module.End 𝔽₂ T //
      let (e, deg, d) := data
      TensorProduct.balanceRelations 𝔽₂ 𝔽₂[G] A B =
        Submodule.span 𝔽₂ {z | ∃ (g : G) (u : A) (v : B),
          z = (op (ι g) • u) ⊗ₜ[𝔽₂] v - u ⊗ₜ[𝔽₂] (ι g • v)} ∧
      (∀ x y, e (cell x y) = pair (a x) (b y) ∧ deg (cell x y) = p x + q y) ∧
      d.comp d = 0 ∧
      (∀ i j, e.repr (d (e i)) j ≠ 0 → deg j = deg i - 1) ∧
      (∀ u v, d (pair u v) = pair (dA u) v + pair u (dB v)) ∧
      Nonempty (C × G ≃ X × Y) ∧
      ∀ (f : Bool → X → X) (h : Bool → Y → Y),
        (∀ s (g : G) x, f s (op g • x) = op g • f s x) →
        (∀ s (g : G) y, h s (g • y) = g • h s y) →
        (∀ x, (p x = 0 ∧ ∀ s, f s x = x) ∨ (p x = 1 ∧ ∀ s, p (f s x) = 0)) →
        (∀ y, (q y = 0 ∧ ∀ s, h s y = y) ∨ (q y = 1 ∧ ∀ s, q (h s y) = 0)) →
        (∀ x, dA (a x) = a (f false x) + a (f true x)) →
        (∀ y, dB (b y) = b (h false y) + b (h true y)) →
        ∃ F H : Bool → C → C,
          (∀ s x y, F s (cell x y) = cell (f s x) y ∧ H s (cell x y) = cell x (h s y)) ∧
          (∀ s t, Function.Commute (F s) (H t)) ∧
          (∀ i, 0 ≤ deg i ∧ deg i ≤ 2 ∧ d (e i) =
            e (F false i) + e (F true i) + (e (H false i) + e (H true i))) ∧
          (Finite X → Finite Y →
            let I := fun k : ℤ ↦ {i : C // deg i = k}
            let n := fun k ↦ Nat.card (I k)
            n 0 + n 1 + n 2 = Nat.card X * Nat.card Y / Nat.card G ∧
            ∃ (idx : ∀ k, Fin (n k) ≃ I k) (K : BinaryShortComplex (n 2) (n 1) (n 0)),
              (∀ i j, K.d₂ i j = e.repr (d (e (idx 2 j).val)) (idx 1 i).val) ∧
              (∀ i j, K.d₁ i j = e.repr (d (e (idx 1 j).val)) (idx 0 i).val)) }

end Cslib.CodingTheory
