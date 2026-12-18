/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectExactRows
public import MathlibExtTest.CategoryTheory.Abelian.HomResidueOutgoingCoefficientDefect

/-!
# The actual outgoing composition sequence of the Hom residue obstruction

In ModuleCat.{0} ℤ reuse the original V₈→V₄ reduction short complex S with
outgoing map zero, and the ordinary nonexact Hom(V₄,−) coefficient G. Take
the first coefficient to be the identity. Its source cokernel comparison is
an isomorphism, so the native composition sequence has the original nonzero
Hom defect in its first and middle kernel objects and zero third kernel.

The actual three-kernel head is exact and its first map is an isomorphism.
The nonzero object is the original obstruction to lifting the identity of V₄
through V₈→V₄, without projectivity or a supplied defect-isomorphism hypothesis.

Source: native outgoing composition sequence and the original ordinary Hom lifting obstruction.
-/

public section

namespace CategoryTheory.HomOutgoingCoefficientCompositionSequence

open CategoryTheory CategoryTheory.Limits

local notation "S" => HomResidueOutgoingCoefficientDefect.outgoingResidueComplex
local notation "G" => HomResidueOutgoingCoefficientDefect.homCoefficient
local notation "I" => (𝟭 (ModuleCat.{0} ℤ))

/-- **The actual identity/Hom outgoing composition sequence is native exact.**

For the original epic residue quotient short complex S and ordinary Hom coefficient G,
\[
 \mathrm{Exact}(K_{1,G}).
\]
The first coefficient is the actual identity, with its original cokernel comparison.

Source: outgoingCoefficientCompositionSequence_exact. -/
lemma actual_hom_outgoing_sequence_exact :
    (ShortComplex.outgoingCoefficientCompositionSequence S I G).Exact :=
  ShortComplex.outgoingCoefficientCompositionSequence_exact S I G

/-- **The first actual sequence kernel is the original nonzero Hom coefficient defect.**

For original S,I,G,
\[
 \neg\mathrm{IsZero}(K_0).
\]
Its native first kernel is D_R(S.map I,G), definitionally the original Hom defect.

Source: outgoingCoefficientCompositionFirstIso and outgoing_hom_defect_not_isZero. -/
lemma actual_hom_outgoing_first_not_isZero :
    ¬ IsZero ((ShortComplex.outgoingCoefficientCompositionSequence S I G).obj 0) := by
  intro h
  exact HomResidueOutgoingCoefficientDefect.outgoing_hom_defect_not_isZero
    (IsZero.of_iso h (ShortComplex.outgoingCoefficientCompositionFirstIso S I G).symm)

/-- **The middle actual sequence kernel is the same nonzero direct Hom defect.**

For the same original coefficients and short complex,
\[
 \neg\mathrm{IsZero}(K_1).
\]
The native comparison composition identifies it with D_R(S,I⋙G).

Source: outgoingCoefficientCompositionMiddleIso and the original outgoing Hom defect. -/
lemma actual_hom_outgoing_middle_not_isZero :
    ¬ IsZero ((ShortComplex.outgoingCoefficientCompositionSequence S I G).obj 1) := by
  intro h
  exact HomResidueOutgoingCoefficientDefect.outgoing_hom_defect_not_isZero
    (IsZero.of_iso h (ShortComplex.outgoingCoefficientCompositionMiddleIso S I G).symm)

/-- **The actual third sequence kernel is zero because the first cokernel comparison is
invertible.**

For original S,I,G,
\[
 \mathrm{IsZero}(K_2).
\]
The native first-stage identity cokernel comparison and its G image are isomorphisms.

Source: native identity comparison isomorphism and isZero_kernel_of_mono. -/
lemma actual_hom_outgoing_third_isZero :
    IsZero ((ShortComplex.outgoingCoefficientCompositionSequence S I G).obj 2) := by
  change IsZero (kernel (G.map (cokernelComparison S.f I)))
  exact isZero_kernel_of_mono _

/-- **The actual native first outgoing-sequence map is an isomorphism.**

For the same original S,I,G,
\[
 \mathrm{IsIso}(K_{0\to1}).
\]
The underlying native kernel map postcomposes by G of the invertible identity comparison.

Source: the native kernel.map isomorphism instance. -/
lemma actual_hom_outgoing_first_isIso :
    IsIso ((ShortComplex.outgoingCoefficientCompositionSequence S I G).map' 0 1) := by
  change IsIso (kernel.map (cokernelComparison (I.map S.f) G)
    (cokernelComparison (I.map S.f) G ≫ G.map (cokernelComparison S.f I))
    (𝟙 _) (G.map (cokernelComparison S.f I)) (by simp))
  infer_instance

/-- **The actual explicit outgoing defect row is exact and retains the original nonzero
obstruction.**

For original S,I,G, source exactness and outgoing-zero data construct
\[
 D_R(SI,G)\longrightarrow D_R(S,I\star G)\longrightarrow G(D_R(S,I))
\]
as an actual native exact short complex. Its first two defect objects are nonzero.

Source: outgoingCoefficientDefectRow_exact and the original Hom residue data. -/
lemma actual_hom_outgoing_defect_row_exact :
    (ShortComplex.outgoingCoefficientDefectRow S I G
      HomResidueOutgoingCoefficientDefect.outgoingResidueComplex_exact rfl).Exact :=
  ShortComplex.outgoingCoefficientDefectRow_exact S I G
    HomResidueOutgoingCoefficientDefect.outgoingResidueComplex_exact rfl

/-- **The same actual ordinary Hom obstruction gives a nontrivial exact native composition head.**

For the original residue quotient, identity first coefficient and ordinary Hom second coefficient,
\[
 \mathrm{Exact}(K_{1,G}),\quad\neg\mathrm{IsZero}(K_0),\quad
 \neg\mathrm{IsZero}(K_1),\quad\mathrm{IsZero}(K_2),\quad\mathrm{IsIso}(K_{0\to1}).
\]
The nonzero defect is the original failed identity lift; no image-projectivity
condition is assumed.

Source: the five actual outgoing sequence controls above. -/
lemma genuine_hom_outgoing_composition_head :
    (ShortComplex.outgoingCoefficientCompositionSequence S I G).Exact ∧
      ¬ IsZero ((ShortComplex.outgoingCoefficientCompositionSequence S I G).obj 0) ∧
      ¬ IsZero ((ShortComplex.outgoingCoefficientCompositionSequence S I G).obj 1) ∧
      IsZero ((ShortComplex.outgoingCoefficientCompositionSequence S I G).obj 2) ∧
      IsIso ((ShortComplex.outgoingCoefficientCompositionSequence S I G).map' 0 1) :=
  ⟨actual_hom_outgoing_sequence_exact, actual_hom_outgoing_first_not_isZero,
    actual_hom_outgoing_middle_not_isZero, actual_hom_outgoing_third_isZero,
    actual_hom_outgoing_first_isIso⟩

end CategoryTheory.HomOutgoingCoefficientCompositionSequence

