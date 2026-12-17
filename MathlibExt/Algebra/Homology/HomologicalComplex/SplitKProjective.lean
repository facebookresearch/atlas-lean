/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitProjectiveHomotopy
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.CategoryTheory.Retract

/-!
# K-projectivity from split projective homology

A split complex with projective homology sends every map to an acyclic
complex to zero up to homotopy. The actual target homology objects are zero,
so the original induced homology maps vanish and the split-source
zero-homology criterion supplies the homotopy.

For integer cochain complexes this is the native K-projective property.
Projective terms suffice after a splitting is given, because homology is a
strict retract of its term. No bound or coproduct hypothesis is needed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uI

namespace HomologicalComplex.Splitting

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I} {K L : HomologicalComplex C c}

/-- After an actual splitting is given, homology is projective whenever
the corresponding term is projective. -/
theorem projective_homology_of_projective_term (s : HomologicalComplex.Splitting K)
    (i : I) [Projective (K.X i)] : Projective (K.homology i) := by
  let t : Retract (K.homology i) (K.X i) :=
    { i := s.homologyInclusion.f i
      r := s.homologyProjection.f i
      retract := by
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
          congrArg (fun f : homologyZeroComplex K ⟶ homologyZeroComplex K => f.f i)
            s.homologyInclusion_homologyProjection }
  exact t.projective

/-- For any complex shape, split projective homology makes every actual
map to an acyclic complex null-homotopic. -/
theorem nonempty_homotopy_to_acyclic (s : HomologicalComplex.Splitting K)
    [∀ i : I, Projective (K.homology i)] (f : K ⟶ L) (hL : L.Acyclic) :
    Nonempty (Homotopy f 0) := by
  refine ⟨s.nullHomotopyOfHomologyZero f ?_⟩
  intro i
  exact (hL i).isZero_homology.eq_of_tgt _ _

end HomologicalComplex.Splitting

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Split projective homology gives the actual native K-projective
property, without a boundedness assumption on the integer cochain complex. -/
theorem isKProjective_of_splitHomology (K : CochainComplex C ℤ)
    (s : HomologicalComplex.Splitting K) [∀ i : ℤ, Projective (K.homology i)] :
    K.IsKProjective where
  nonempty_homotopy_zero {L} f hL := s.nonempty_homotopy_to_acyclic f hL

/-- An actual splitting and projective terms imply native K-projectivity.
The splitting is not constructed from term projectivity. -/
theorem isKProjective_of_splitProjectiveTerms (K : CochainComplex C ℤ)
    (s : HomologicalComplex.Splitting K) [∀ i : ℤ, Projective (K.X i)] :
    K.IsKProjective := by
  letI : ∀ i : ℤ, Projective (K.homology i) :=
    fun i => s.projective_homology_of_projective_term i
  exact isKProjective_of_splitHomology K s

/-- An unbounded zero-differential complex of projective objects is
K-projective through its actual zero splitting. -/
theorem isKProjective_of_zeroDifferential (K : CochainComplex C ℤ)
    (hK : ∀ i j, K.d i j = 0) [∀ i : ℤ, Projective (K.X i)] : K.IsKProjective :=
  isKProjective_of_splitProjectiveTerms K (HomologicalComplex.Splitting.ofZero hK)

end CochainComplex
