/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ZeroDifferentialHomologyPreservation
public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartIntervalOneSidedComparisons

/-!
# Native coefficient comparisons at an actually supported single degree

For K an integer cochain complex in an abelian category, strict support at n
makes both arrows of K.sc n zero. Hence every additive coefficient functor
preserves its native left and right homology. These local instances allow the
retained-window equations to be applied to nonexact coefficient functors.

Source: native strict support, the actual incoming-zero cut equation, and the
zero-differential native homology preservation lemmas.
-/

public section

universe uC vC uD vD

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

private lemma singleSupport_outgoing_zero (K : CochainComplex C ℤ) (n : ℤ)
    [K.IsStrictlyLE n] : (K.sc n).g = 0 := by
  have hn : (.up ℤ).next n = n + 1 :=
    ComplexShape.next_eq' (.up ℤ) (by change n + 1 = n + 1; rfl)
  have hZ : IsZero (K.X ((.up ℤ).next n)) :=
    K.isZero_of_isStrictlyLE n _ (by rw [hn]; omega)
  change K.d n ((.up ℤ).next n) = 0
  exact hZ.eq_of_tgt _ _

/-- **An additive functor preserves native left homology at a single support.**

Let C : Type uC and D : Type uD be abelian with morphism universes vC,vD.
For additive F : C ⥤ D and K : CochainComplex C ℤ strictly supported both
above and below n, the native incoming and outgoing arrows of K.sc n vanish.
Consequently
\[
 F.\mathrm{PreservesLeftHomologyOf}(K.sc\,n).
\]
The condition concerns this actual degree, rather than general homology.

Source: zero-differential native left data. -/
instance (priority := 100) retainedSmartWindow_leftHomology_singleSupport
    (K : CochainComplex C ℤ) (F : C ⥤ D) [F.Additive] (n : ℤ)
    [K.IsStrictlyGE n] [K.IsStrictlyLE n] : F.PreservesLeftHomologyOf (K.sc n) :=
  Functor.preservesLeftHomologyOf_zeroDifferentials F (K.sc n)
    (smartInterval_incoming_eq_zero K n) (singleSupport_outgoing_zero K n)

/-- **An additive functor preserves native right homology at a single support.**

For abelian C : Type uC and D : Type uD, with morphism universes vC,vD,
take additive F : C ⥤ D and K : CochainComplex C ℤ strictly supported
above and below n. The actual zero-differential data give
\[
 F.\mathrm{PreservesRightHomologyOf}(K.sc\,n).
\]
This supplies the right-data context needed by native mapNatTrans at that degree.

Source: zero-differential native right data. -/
instance (priority := 100) retainedSmartWindow_rightHomology_singleSupport
    (K : CochainComplex C ℤ) (F : C ⥤ D) [F.Additive] (n : ℤ)
    [K.IsStrictlyGE n] [K.IsStrictlyLE n] : F.PreservesRightHomologyOf (K.sc n) :=
  Functor.preservesRightHomologyOf_zeroDifferentials F (K.sc n)
    (smartInterval_incoming_eq_zero K n) (singleSupport_outgoing_zero K n)

end CochainComplex
