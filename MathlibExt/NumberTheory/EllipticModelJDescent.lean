/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
public import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Fields of definition and the elliptic j-invariant

## References

* J. S. Milne, *Modular Functions and Modular Forms*, v1.31, §7.
-/

namespace WeierstrassCurve

/-- **Geometric descent of an elliptic curve is detected by its j-invariant.**
Let $K$ be an algebraic closure of $k$. An elliptic Weierstrass curve $E$ over $K$ is
isomorphic over $K$, by an origin-preserving admissible variable change, to the base
change of an elliptic model over $k$ exactly when $j(E)$ comes from $k$. This also applies
to the exceptional invariants $0$ and $1728$; the descended model need not be unique.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), version 1.31, §7, worked example on p. 93. -/
public theorem elliptic_model_descent_iff_j_in_base (k K : Type*) [Field k] [Field K]
    [Algebra k K] [IsAlgClosure k K] (E : WeierstrassCurve K) [E.IsElliptic] :
    (∃ (W : WeierstrassCurve k) (_ : W.IsElliptic) (C : VariableChange K),
      C • W.map (algebraMap k K) = E) ↔ E.j ∈ Set.range (algebraMap k K) := by
  classical
  let _ : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  constructor
  · rintro ⟨W,h,C,e⟩; refine ⟨W.j,?_⟩
    subst E; rw [variableChange_j,map_j]
  · rintro ⟨j,e⟩; let W := ofJ j
    exact ⟨W,inferInstance,exists_variableChange_of_j_eq (E := W.map (algebraMap k K))
      (E' := E) (by rw [map_j,show W.j=j from ofJ_j j,e])⟩

end WeierstrassCurve
