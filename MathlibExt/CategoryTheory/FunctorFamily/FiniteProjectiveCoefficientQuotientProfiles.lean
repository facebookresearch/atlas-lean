/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveCoefficientQuotient
public import MathlibExt.CategoryTheory.FunctorFamily.FiniteProjectiveCoefficientZeroProfiles

/-!
# Existing coefficient failure profiles as actual quotient-class profiles

Nonzero finite-projective coefficient support is precisely nonzero of the
native coefficient class. The original strict bounds and exact Arrow failure
degrees can therefore be read in the quotient class module without replacing
the support or degree factory. Empty support still has no exact boundary.

The same coefficient transformations and actual finite-projective witnesses
are retained. The class viewpoint adds a faithful generator chart but no
unproved equality of arbitrary natural transformations.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorFamily

universe uI uR vM uE vE

namespace MathlibExt.FiniteProjectiveCoefficientQuotient

variable {ι : Type uI} {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]

/-- **Actual nonzero support is nonzero of the native coefficient class.**
For \(\alpha_i:F_i\Rightarrow G_i\), one has
\(\operatorname{Supp}_{\mathrm{fp}}(\alpha)=\{i\mid[\alpha_i]\ne0\}\).

**Context.** Every coefficient functor is additive over the arbitrary
small ring. The existing support still contains an actual finite-projective witness.

Source: derived here. -/
theorem finiteProjectiveSupport_eq_nonzero_classes
    (F G : ι → ModuleCat.{vM} R ⥤ E) (α : ∀ i, F i ⟶ G i)
    [instF : ∀ i, (F i).Additive] [instG : ∀ i, (G i).Additive] :
    finiteProjectiveCoefficientNonzeroSupport F G α =
      {i | classProjection (F i) (G i) (α i) ≠ 0} := by
  apply Set.ext
  intro i
  rw [mem_finiteProjectiveCoefficientNonzeroSupport_iff]
  change ¬ (α i).app (ModuleCat.of R (Shrink.{vM} R)) = 0 ↔
    ¬ classProjection (F i) (G i) (α i) = 0
  have h : classProjection (F i) (G i) (α i) = 0 ↔
      (α i).app (ModuleCat.of R (Shrink.{vM} R)) = 0 := by
    change Submodule.Quotient.mk (α i) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    rfl
  exact not_congr h.symm

/-- **Strict existing Arrow bounds are zero of all higher coefficient classes.**
The original generator Arrow bound above \(d\) is equivalent to
\([\alpha_n]=0\) for every \(n>d\).

**Context.** The original coefficient Arrow diagrams, additive functor
families and small regular generator are retained; no new bound factory is defined.

Source: derived here. -/
theorem holdsAboveAt_iff_zero_classes
    (F G : ℕ → ModuleCat.{vM} R ⥤ E) (α : ∀ n, F n ⟶ G n)
    [instF : ∀ n, (F n).Additive] [instG : ∀ n, (G n).Additive] (d : ℕ) :
    ArrowFailure.HoldsAboveAt (fun {X Y : E} (f : X ⟶ Y) => f = 0)
      (fun n => (α n).coefficientArrowDiagram) (ModuleCat.of R (Shrink.{vM} R)) d ↔
        ∀ n : ℕ, d < n → classProjection (F n) (G n) (α n) = 0 := by
  rw [← finiteProjectiveCoefficient_holdsAbove_iff F G α d]
  constructor
  · intro h n hn
    exact (classProjection_eq_zero_iff (F n) (G n) (α n)).mpr (h n hn)
  · intro h n hn
    exact (classProjection_eq_zero_iff (F n) (G n) (α n)).mp (h n hn)

/-- **An exact existing Arrow degree has a nonzero quotient-class boundary.**
The degree \(d\) is exact precisely when all classes above \(d\) vanish
and the actual class \([\alpha_d]\) is nonzero.

**Context.** The existing Arrow degree includes the actual failure witness;
the nonzero boundary is a conclusion, not a desired-dimension premise.

Source: derived here. -/
theorem hasDimensionAt_iff_zero_above_nonzero_class
    (F G : ℕ → ModuleCat.{vM} R ⥤ E) (α : ∀ n, F n ⟶ G n)
    [instF : ∀ n, (F n).Additive] [instG : ∀ n, (G n).Additive] (d : ℕ) :
    ArrowFailure.HasDimensionAt (fun {X Y : E} (f : X ⟶ Y) => f = 0)
      (fun n => (α n).coefficientArrowDiagram) (ModuleCat.of R (Shrink.{vM} R)) d ↔
        (∀ n : ℕ, d < n → classProjection (F n) (G n) (α n) = 0) ∧
          classProjection (F d) (G d) (α d) ≠ 0 := by
  rw [← finiteProjectiveCoefficient_hasDimension_iff F G α d,
    finiteProjectiveSupport_eq_nonzero_classes F G α]
  change (_ ∧ classProjection (F d) (G d) (α d) ≠ 0) ↔ _
  constructor
  · rintro ⟨h, hd⟩
    exact ⟨fun n hn => (classProjection_eq_zero_iff (F n) (G n) (α n)).mpr (h n hn), hd⟩
  · rintro ⟨h, hd⟩
    exact ⟨fun n hn => (classProjection_eq_zero_iff (F n) (G n) (α n)).mp (h n hn), hd⟩

/-- **An everywhere-zero class family has empty actual coefficient support.**
If \([\alpha_i]=0\) for every \(i\), then
\(\operatorname{Supp}_{\mathrm{fp}}(\alpha)=\varnothing\).

**Context.** The same original families and existing support definition
are used, including any rank-zero modules in the witness class.

Source: derived here. -/
theorem support_empty_of_classes_zero
    (F G : ι → ModuleCat.{vM} R ⥤ E) (α : ∀ i, F i ⟶ G i)
    [instF : ∀ i, (F i).Additive] [instG : ∀ i, (G i).Additive]
    (h : ∀ i, classProjection (F i) (G i) (α i) = 0) :
    finiteProjectiveCoefficientNonzeroSupport F G α = ∅ := by
  rw [finiteProjectiveSupport_eq_nonzero_classes]
  apply Set.ext
  intro i
  simp only [Set.mem_setOf_eq, h i, ne_eq, not_true_eq_false, Set.mem_empty_iff_false]

end MathlibExt.FiniteProjectiveCoefficientQuotient
