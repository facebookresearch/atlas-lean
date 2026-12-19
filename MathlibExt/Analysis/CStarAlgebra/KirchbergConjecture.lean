/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import MathlibExt.Analysis.CStarAlgebra.FullGroupAlgebra

/-!
# Kirchberg's tensor-norm conjecture

The two factors are the **full** C*-algebras of the free group on two generators. The
comparison takes place on their common algebraic tensor product. It is not an assertion
that two abstract completions happen to be isomorphic.
-/

@[expose] public section

open scoped TensorProduct

namespace CStarAlgebra

/-- For unital complex C*-algebras `A` and `B`, the C*-tensor norms are the complex seminorms
on `A ⊗[ℂ] B` which come from submultiplicative, star-invariant C*-seminorms (so
`p(x* x) = p(x)²`) and vanish only at zero. The tensor product here is algebraic.

Sources: N. Ozawa, “About the QWEP conjecture”, §1; G. Pisier, *Tensor Products of
C*-Algebras and Operator Spaces*, Introduction. -/
def tensorNorms (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] : Set (Seminorm ℂ (A ⊗[ℂ] B)) :=
  CStarSeminorm.toSeminorm '' {p | ∀ x : A ⊗[ℂ] B, p x = 0 → x = 0}

/-- **Kirchberg's conjecture.** For `A = C*(F₂)`, the full complex C*-algebra of the discrete
free group on two generators, the minimal and maximal C*-tensor norms on `A ⊗[ℂ] A` coincide:
one C*-norm is both least and greatest in pointwise order on the algebraic tensor product.
This defines the proposition; it does not assert it.

Sources: E. Kirchberg, “On non-semisplit extensions, tensor products and exactness of group
C*-algebras”, *Invent. Math.* 112 (1993), 449–489; N. Ozawa, “Tsirelson's problem and
asymptotically commuting unitary matrices”, [§4](https://arxiv.org/pdf/1211.2712) (rank two);
G. Pisier, *Tensor Products of C*-Algebras and Operator Spaces*,
[Introduction](https://assets.cambridge.org/97811084/79011/excerpt/9781108479011_excerpt.pdf),
p. 1 (the unique-norm formulation for countably many generators). -/
def KirchbergConjecture : Prop :=
  let A := FullGroupCStarAlgebra (FreeGroup (Fin 2))
  ∃ p, IsLeast (tensorNorms A A) p ∧ IsGreatest (tensorNorms A A) p

/-- For the full complex group C*-algebra `A` of the discrete free group on two generators,
the least and greatest C*-tensor norms on `A ⊗[ℂ] A` coincide if and only if there is
exactly one C*-norm on this algebraic tensor product.

Sources: G. Pisier, *Tensor Products of C*-Algebras and Operator Spaces*, Introduction;
the equivalence of the two order formulations is proved here. -/
theorem kirchbergConjecture_iff_existsUnique : KirchbergConjecture ↔
    ∃! p, p ∈ tensorNorms (FullGroupCStarAlgebra (FreeGroup (Fin 2)))
      (FullGroupCStarAlgebra (FreeGroup (Fin 2))) := by
  constructor
  · rintro ⟨p, hmin, hmax⟩
    exact ⟨p, hmin.1, fun q hq => le_antisymm (hmax.2 hq) (hmin.2 hq)⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, ⟨hp, fun q hq => (h q hq).ge⟩, ⟨hp, fun q hq => (h q hq).le⟩⟩

end CStarAlgebra
