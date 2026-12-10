/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Int
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Tactic

/-!
# The cube-root-of-two order modulo five

## References

* W. Stein, *Algebraic Number Theory: A Computational Approach*, §9.2.2.
-/

namespace NumberField
open Polynomial Ideal

/-- **Residue degrees $1$ and $2$ above five in the cube-root-of-two order.** Modulo $5$, the
order $\mathbb Z[T]/(T^3-2)$ is the product of $\mathbb F_5$ and the quadratic field obtained
by adjoining a root of $T^2+3T+4$ to $\mathbb F_5$. Thus the two residue fields have different
degrees. The first factor corresponds to the root $3=-2$.

Source: W. Stein, [*Algebraic Number Theory: A Computational Approach*](https://wstein.org/books/ant/ant.pdf), §9.2.2, p. 103, factorization modulo five. -/
public theorem cubeRootTwo_mod_five :
    let O := AdjoinRoot (X ^ 3 - 2 : ℤ[X])
    let Q : (ZMod 5)[X] := X ^ 2 + 3 * X + 4
    Irreducible Q ∧ Module.finrank (ZMod 5) (AdjoinRoot Q) = 2 ∧
      Nonempty ((O ⧸ span {(5 : O)}) ≃+* ZMod 5 × AdjoinRoot Q) := by
  let f : ℤ[X] := X ^ 3 - 2
  let I : Ideal ℤ := span {(5 : ℤ)}
  let L := X - C (3 : ZMod 5)
  let Q : (ZMod 5)[X] := X ^ 2 + 3 * X + 4
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdeg : Q.natDegree = 2 := by dsimp [Q]; compute_degree!
  have hirr : Irreducible Q := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · simp [hdeg]
    · intro x
      simp only [Q, IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat]
      exact (by decide +revert : ∀ y : ZMod 5, y^2 + 3*y + 4 ≠ 0) x
  change Irreducible Q ∧ _ ∧ Nonempty (_ ≃+* ZMod 5 × AdjoinRoot Q)
  refine ⟨hirr, (finrank_quotient_span_eq_natDegree (f := Q)).trans hdeg, ?_⟩
  let A := (ZMod 5)[X]
  have h5 : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
  have hc3 : C (3 : ZMod 5) = (3 : (ZMod 5)[X]) := map_ofNat _ _
  have hfact : (X ^ 3 - 2 : (ZMod 5)[X]) = L * Q := by
    dsimp [L, Q]; rw [hc3]; linear_combination (X+2) * h5
  have hcop : IsCoprime (span {L}) (span {Q}) := by
    apply (isCoprime_span_singleton_iff L Q).mpr
    refine ⟨-3*(X+6), 3, ?_⟩
    dsimp [L, Q]; rw [hc3]; linear_combination 13 * h5
  have e := AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I f
  have hi : Ideal.map (AdjoinRoot.of f) I = span {(5 : AdjoinRoot f)} := by
    simp [I, map_span]
  let r := Int.quotientSpanNatEquivZMod 5
  have e' := Ideal.quotientEquiv (span {(f.map (Ideal.Quotient.mk I))})
    (span {(X ^ 3 - 2 : (ZMod 5)[X])}) (Polynomial.mapEquiv r) (by simp [map_span, f, r, I])
  have hid : span {(X ^ 3 - 2 : (ZMod 5)[X])} = span {L} * span {Q} := by
    rw [hfact, span_singleton_mul_span_singleton]
  exact ⟨(Ideal.quotEquivOfEq hi.symm).trans <| e.trans <| e'.trans <|
    (Ideal.quotEquivOfEq hid).trans <| (quotientMulEquivQuotientProd _ _ hcop).trans <|
    RingEquiv.prodCongr (quotientSpanXSubCAlgEquiv (3 : ZMod 5)).toRingEquiv (RingEquiv.refl _)⟩

end NumberField
