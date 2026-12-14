/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# A finite extension is algebraic and finitely generated

A finite field extension is algebraic (`Algebra.IsAlgebraic.of_finite`) and generated as a field by
finitely many elements (`IntermediateField.fg_top`).

Source: J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), Proposition 1.30.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **A finite extension is algebraic and finitely generated.** Let $E \supseteq F$ be fields. If
$E$ is a finite extension of $F$, then $E$ is algebraic over $F$ and finitely generated over $F$ as
a field: there are finitely many elements $\alpha_1, \dots, \alpha_n \in E$ with
$E = F(\alpha_1, \dots, \alpha_n)$.

Source: J. S. Milne, *Fields and Galois Theory*, course notes, version 5.10 (2022),
<https://www.jmilne.org/math/CourseNotes/FT.pdf>, Chapter 1, Proposition 1.30, first assertion,
p. 19. -/
public theorem isAlgebraic_and_exists_adjoin_finset_eq_top (F E : Type*) [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] :
    Algebra.IsAlgebraic F E ∧ ∃ s : Finset E, IntermediateField.adjoin F (s : Set E) = ⊤ :=
  ⟨inferInstance, IntermediateField.fg_top F E⟩

end

end MetaMathlibExt
