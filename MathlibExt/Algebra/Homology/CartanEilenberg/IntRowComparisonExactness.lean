/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntProjectiveRowAugmentationLift
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitProjectiveExactLift

/-!
# Exact row sequences for CE comparison induction

The actual column and cycle projective resolutions give exactness on terms
and horizontal cycles for every vertical row sequence. The first sequence
ends in the original CE augmentation; each later sequence consists of two
successive original vertical maps. These are precisely the exact sequences
used to construct the higher rows of a strict CE comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ}

/-- The actual CE resolution rows, restricted to their original nonnegative degrees. -/
def rowsNat (P : CartanEilenbergResolutionInt A) : ChainComplex (ChainComplex C ℤ) ℕ :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor (ChainComplex C ℤ)).obj
    P.bicomplex.flip

/-- The vertical row sequence ending in the original augmentation. -/
def augmentationRowSequence (P : CartanEilenbergResolutionInt A) :
    ShortComplex (ChainComplex C ℤ) :=
  ShortComplex.mk (P.rowsNat.d 1 0) P.aug (by
    ext q
    exact P.aug_vertical_zero q)

/-- The initial row sequence is exact on every original term by its native column resolution. -/
theorem augmentationRowSequence_term_exact (P : CartanEilenbergResolutionInt A) (q : ℤ) :
    (P.augmentationRowSequence.map (eval C (.down ℤ) q)).Exact := by
  change (ShortComplex.mk ((P.columnResolution q).complex.d 1 0)
    (P.aug.f q) _).Exact
  rw [← P.columnAugmentation_f_zero q]
  exact (P.columnResolution q).exact₀

/-- The same initial sequence is exact on horizontal cycles by the earned cycle resolution. -/
theorem augmentationRowSequence_cycles_exact (P : CartanEilenbergResolutionInt A) (q : ℤ) :
    (P.augmentationRowSequence.map (cyclesFunctor C (.down ℤ) q)).Exact := by
  change (ShortComplex.mk ((P.cyclesResolution q).complex.d 1 0)
    (cyclesMap P.aug q) _).Exact
  rw [← P.cyclesAugmentation_f_zero q]
  exact (P.cyclesResolution q).exact₀

/-- A later actual vertical row sequence. -/
def successorRowSequence (P : CartanEilenbergResolutionInt A) (n : ℕ) :
    ShortComplex (ChainComplex C ℤ) :=
  ShortComplex.mk (P.rowsNat.d (n + 2) (n + 1)) (P.rowsNat.d (n + 1) n)
    (P.rowsNat.d_comp_d _ _ _)

/-- Each later sequence is exact on terms by the corresponding actual column differential. -/
theorem successorRowSequence_term_exact (P : CartanEilenbergResolutionInt A)
    (n : ℕ) (q : ℤ) : ((P.successorRowSequence n).map (eval C (.down ℤ) q)).Exact := by
  change ((P.columnResolution q).complex.sc' (n + 2) (n + 1) n).Exact
  exact (P.columnResolution q).exact_succ n

/-- Each later sequence is exact on cycles by the corresponding actual cycle-resolution differential. -/
theorem successorRowSequence_cycles_exact (P : CartanEilenbergResolutionInt A)
    (n : ℕ) (q : ℤ) :
    ((P.successorRowSequence n).map (cyclesFunctor C (.down ℤ) q)).Exact := by
  change ((P.cyclesResolution q).complex.sc' (n + 2) (n + 1) n).Exact
  exact (P.cyclesResolution q).exact_succ n

end CategoryTheory.CartanEilenbergResolutionInt
