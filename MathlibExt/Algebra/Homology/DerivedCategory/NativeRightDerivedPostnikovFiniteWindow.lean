/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovFiltrationColimit
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Tactic

/-!
# Finite original truncation-image windows and coefficient descent

Restrict the original image filtration to cutoffs `a,a+1,…,a+N`.
If the last cutoff is above the original homology degree, the native
terminal-index cocone gives its original right-derived target as a colimit.
The universal coefficient map is the original derived-homology map and
is independent of the chosen finite width once that bound is reached.

For an input bounded below by `a`, the first object is zero. The case
`N=0` is retained: its degree bound makes that same first object full,
and hence makes the original target zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The actual finite cutoffs are the original integers a+i. -/
def nativeRightDerivedPostnikovFiniteIndex (a : ℤ) (N : ℕ) : Fin (N+1) ⥤ ℤ where
  obj i := a+(i.val : ℤ)
  map {i j} f := homOfLE (by
    have hij : i.val ≤ j.val := leOfHom f
    exact add_le_add_left (by exact_mod_cast hij) a)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The finite diagram is a literal restriction of the original
truncation-image filtration. -/
def nativeRightDerivedPostnikovFiniteWindowDiagram
    (X : DerivedCategory.Plus C) (n a : ℤ) (N : ℕ) : Fin (N+1) ⥤ D :=
  nativeRightDerivedPostnikovFiniteIndex a N ⋙
    (nativeRightDerivedPostnikovFilteredObject F X n).filtration.diagram

/-- The finite cocone retains the original image inclusions into the
same original right-derived homology target. -/
def nativeRightDerivedPostnikovFiniteWindowCocone
    (X : DerivedCategory.Plus C) (n a : ℤ) (N : ℕ) :
    Cocone (nativeRightDerivedPostnikovFiniteWindowDiagram F X n a N) where
  pt := (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj X)
  ι := Functor.whiskerLeft (nativeRightDerivedPostnikovFiniteIndex a N)
    (nativeRightDerivedPostnikovFilteredObject F X n).filtration.ι

/-- The last actual cutoff above n earns a colimit of the complete
finite window, using the native terminal-index construction. -/
def nativeRightDerivedPostnikovFiniteWindowIsColimit
    (X : DerivedCategory.Plus C) (n a : ℤ) (N : ℕ) (h : n < a+(N : ℤ)) :
    IsColimit (nativeRightDerivedPostnikovFiniteWindowCocone F X n a N) := by
  let A := nativeRightDerivedPostnikovFilteredObject F X n
  let J := nativeRightDerivedPostnikovFiniteWindowDiagram F X n a N
  let t : IsTerminal (Fin.last N) := isTerminalTop
  let S := coconeOfDiagramTerminal t J
  let e := nativeRightDerivedPostnikovFilteredObjectFullIso F X n (a+(N : ℤ)) h
  let ec : S ≅ nativeRightDerivedPostnikovFiniteWindowCocone F X n a N :=
    Cocone.ext e (fun i => by
      change A.filtration.diagram.map
          ((nativeRightDerivedPostnikovFiniteIndex a N).map (t.from i)) ≫
          A.filtration.ι.app (a+(N : ℤ)) = A.filtration.ι.app (a+(i.val : ℤ))
      simpa only [Functor.const_map, Category.comp_id] using
        A.filtration.ι.naturality ((nativeRightDerivedPostnikovFiniteIndex a N).map (t.from i)))
  exact (colimitOfDiagramTerminal t J).ofIsoColimit ec

/-- The finite diagram has its constructed colimit, with no global
colimit-existence assumption on the coefficient category. -/
theorem nativeRightDerivedPostnikovFiniteWindow_hasColimit
    (X : DerivedCategory.Plus C) (n a : ℤ) (N : ℕ) (h : n < a+(N : ℤ)) :
    HasColimit (nativeRightDerivedPostnikovFiniteWindowDiagram F X n a N) :=
  ⟨⟨nativeRightDerivedPostnikovFiniteWindowCocone F X n a N,
    nativeRightDerivedPostnikovFiniteWindowIsColimit F X n a N h⟩⟩

/-- The first original finite-window object is zero under the actual
input lower bound, including the width-zero case. -/
theorem nativeRightDerivedPostnikovFiniteWindow_first_isZero
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] (n : ℤ) (N : ℕ) :
    IsZero ((nativeRightDerivedPostnikovFiniteWindowDiagram F X n a N).obj 0) := by
  simpa only [nativeRightDerivedPostnikovFiniteWindowDiagram,
    nativeRightDerivedPostnikovFiniteIndex, Functor.comp_obj, Fin.val_zero,
    add_zero] using nativeRightDerivedPostnikovFilteredObject_isZero F X a n a le_rfl

/-- The last finite-window level retains the actual full-level image
isomorphism onto the original target. -/
def nativeRightDerivedPostnikovFiniteWindowLastIso
    (X : DerivedCategory.Plus C) (n a : ℤ) (N : ℕ) (h : n < a+(N : ℤ)) :
    (nativeRightDerivedPostnikovFiniteWindowDiagram F X n a N).obj (Fin.last N) ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj X) :=
  nativeRightDerivedPostnikovFilteredObjectFullIso F X n (a+(N : ℤ)) h

variable {F} {G : C ⥤ D} [G.Additive] (α : F ⟶ G)

/-- The original filtered coefficient morphism restricts literally to
the actual finite window. -/
def nativeRightDerivedPostnikovFiniteWindowCoefficient
    (X : DerivedCategory.Plus C) (n a : ℤ) (N : ℕ) :
    nativeRightDerivedPostnikovFiniteWindowDiagram F X n a N ⟶
      nativeRightDerivedPostnikovFiniteWindowDiagram G X n a N :=
  Functor.whiskerLeft (nativeRightDerivedPostnikovFiniteIndex a N)
    (nativeRightDerivedPostnikovFilteredCoefficient α X n).natTrans

/-- Every actual finite-window coefficient map preserves the original
cutoff and native image inclusion into the original target. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFiniteWindowCoefficient_ι
    (X : DerivedCategory.Plus C) (n a : ℤ) (N : ℕ) (i : Fin (N+1)) :
    (nativeRightDerivedPostnikovFiniteWindowCoefficient α X n a N).app i ≫
        (nativeRightDerivedPostnikovFiniteWindowCocone G X n a N).ι.app i =
      (nativeRightDerivedPostnikovFiniteWindowCocone F X n a N).ι.app i ≫
        (DerivedCategory.Plus.homologyFunctor D n).map (α.rightDerivedFunctorPlus.app X) :=
  (nativeRightDerivedPostnikovFilteredCoefficient α X n).comm (a+(i.val : ℤ))

/-- The coefficient map and original target inclusions form the
actual finite-window coefficient cocone. -/
def nativeRightDerivedPostnikovFiniteWindowCoefficientCocone
    (X : DerivedCategory.Plus C) (n a : ℤ) (N : ℕ) :
    Cocone (nativeRightDerivedPostnikovFiniteWindowDiagram F X n a N) where
  pt := (DerivedCategory.Plus.homologyFunctor D n).obj (G.rightDerivedFunctorPlus.obj X)
  ι := nativeRightDerivedPostnikovFiniteWindowCoefficient α X n a N ≫
    (nativeRightDerivedPostnikovFiniteWindowCocone G X n a N).ι

/-- The actual finite-window colimit descent is the original
right-derived homology coefficient map. -/
theorem nativeRightDerivedPostnikovFiniteWindow_desc_coefficient
    (X : DerivedCategory.Plus C) (n a : ℤ) (N : ℕ) (h : n < a+(N : ℤ)) :
    (nativeRightDerivedPostnikovFiniteWindowIsColimit F X n a N h).desc
        (nativeRightDerivedPostnikovFiniteWindowCoefficientCocone α X n a N) =
      (DerivedCategory.Plus.homologyFunctor D n).map (α.rightDerivedFunctorPlus.app X) := by
  apply (nativeRightDerivedPostnikovFiniteWindowIsColimit F X n a N h).hom_ext
  intro i
  rw [(nativeRightDerivedPostnikovFiniteWindowIsColimit F X n a N h).fac]
  exact nativeRightDerivedPostnikovFiniteWindowCoefficient_ι α X n a N i

/-- Once the last cutoff is above n, the actual coefficient descent
is independent of finite-window width. -/
theorem nativeRightDerivedPostnikovFiniteWindow_desc_width_independent
    (X : DerivedCategory.Plus C) (n a : ℤ) (N K : ℕ)
    (hN : n < a+(N : ℤ)) (hK : n < a+(K : ℤ)) :
    (nativeRightDerivedPostnikovFiniteWindowIsColimit F X n a N hN).desc
        (nativeRightDerivedPostnikovFiniteWindowCoefficientCocone α X n a N) =
      (nativeRightDerivedPostnikovFiniteWindowIsColimit F X n a K hK).desc
        (nativeRightDerivedPostnikovFiniteWindowCoefficientCocone α X n a K) := by
  rw [nativeRightDerivedPostnikovFiniteWindow_desc_coefficient,
    nativeRightDerivedPostnikovFiniteWindow_desc_coefficient]

end CategoryTheory.Functor
