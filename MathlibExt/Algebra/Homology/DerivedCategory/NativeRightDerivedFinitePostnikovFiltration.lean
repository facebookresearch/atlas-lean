/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovFiltration
public import MathlibExt.CategoryTheory.Filtration.FullTopColimit
public import MathlibExt.CategoryTheory.Filtration.ReindexGradedPiece
import Mathlib.Tactic

/-!
# Finite Postnikov image filtrations on ordinary right-derived homology

Restrict the existing Postnikov image filtration to the finite cuts
a,a+1,...,a+l. The underlying target stays the ordinary homology of the
given right-derived object. A lower bound a of the original input makes
the first cut zero; a+l greater than the total degree makes the last cut
full. Thus the same target is the colimit of this finite diagram, naturally
in the original input. The construction uses the existing right-derived
image filtration and native filtered-object reindexing.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- **Finite consecutive Postnikov cuts.** The index functor sends
$i\in\mathrm{Fin}(l+1)$ to $a+i\in\mathbb Z$ and each ordered arrow to the
corresponding arrow of integer cuts.

Source: derived here. -/
def finitePostnikovCutFunctor (a : ℤ) (l : ℕ) : Fin (l + 1) ⥤ ℤ where
  obj i := a + i.val
  map {i j} f := homOfLE (by
    have h : (i.val : ℤ) ≤ j.val := by exact_mod_cast leOfHom f
    omega)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- **Finite ordinary Postnikov image filtration.** Restrict the existing image
filtration of $H^n(R^+F(X))$ to the cuts $a,a+1,\ldots,a+l$, preserving that same
ordinary homology target.

Source: derived here. -/
def nativeRightDerivedFinitePostnikovFiltration
    (X : DerivedCategory.Plus C) (n a : ℤ) (l : ℕ) : FilteredObject D (Fin (l + 1)) :=
  (FilteredObject.reindexFunctor (finitePostnikovCutFunctor a l)).obj
    (F.nativeRightDerivedPostnikovFilteredObject X n)

/-- **Unchanged ordinary target.** The underlying object of the finite filtration
is exactly $H^n(R^+F(X))$.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedFinitePostnikovFiltration_X
    (X : DerivedCategory.Plus C) (n a : ℤ) (l : ℕ) :
    (F.nativeRightDerivedFinitePostnikovFiltration X n a l).X =
      (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj X) := rfl

/-- **Finite cut term.** The term at $i$ is the original Postnikov image at $a+i$.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedFinitePostnikovFiltration_obj
    (X : DerivedCategory.Plus C) (n a : ℤ) (l : ℕ) (i : Fin (l + 1)) :
    (F.nativeRightDerivedFinitePostnikovFiltration X n a l).filtration.obj i =
      (F.nativeRightDerivedPostnikovFilteredObject X n).filtration.obj (a + i.val) := rfl

/-- **Finite cut inclusion.** The inclusion into ordinary right-derived homology
is the original Postnikov image inclusion at the same integer cut.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedFinitePostnikovFiltration_ι
    (X : DerivedCategory.Plus C) (n a : ℤ) (l : ℕ) (i : Fin (l + 1)) :
    (F.nativeRightDerivedFinitePostnikovFiltration X n a l).filtration.ι.app i =
      (F.nativeRightDerivedPostnikovFilteredObject X n).filtration.ι.app (a + i.val) := rfl

/-- **Finite Postnikov coefficient map.** An arbitrary original input morphism
acts through the existing Postnikov image map, reindexed to the finite cuts.

Source: derived here. -/
def nativeRightDerivedFinitePostnikovMap {X Y : DerivedCategory.Plus C}
    (f : X ⟶ Y) (n a : ℤ) (l : ℕ) :
    F.nativeRightDerivedFinitePostnikovFiltration X n a l ⟶
      F.nativeRightDerivedFinitePostnikovFiltration Y n a l :=
  (FilteredObject.reindexFunctor (finitePostnikovCutFunctor a l)).map
    (F.nativeRightDerivedPostnikovFilteredMap f n)

/-- **Ordinary coefficient on the target.** The underlying finite filtered map
is the ordinary homology map of $R^+F(f)$.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedFinitePostnikovMap_hom {X Y : DerivedCategory.Plus C}
    (f : X ⟶ Y) (n a : ℤ) (l : ℕ) :
    (F.nativeRightDerivedFinitePostnikovMap f n a l).hom =
      (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) := rfl

/-- **Finite Postnikov filtration functor.** In a fixed degree and window,
the construction is a functor of the original derived input.

Source: derived here. -/
def nativeRightDerivedFinitePostnikovFunctor (n a : ℤ) (l : ℕ) :
    DerivedCategory.Plus C ⥤ FilteredObject D (Fin (l + 1)) :=
  F.nativeRightDerivedPostnikovFilteredFunctor n ⋙
    FilteredObject.reindexFunctor (finitePostnikovCutFunctor a l)

/-- **Zero lower endpoint from input support.** If the original input is in
degrees at least $a$, the first image of this finite filtration is zero.

Source: derived here. -/
theorem nativeRightDerivedFinitePostnikovFiltration_bottom_isZero
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] (n : ℤ) (l : ℕ) :
    IsZero ((F.nativeRightDerivedFinitePostnikovFiltration X n a l).filtration.obj
      (⊥ : Fin (l + 1))) := by
  rw [nativeRightDerivedFinitePostnikovFiltration_obj]
  simpa using F.nativeRightDerivedPostnikovFilteredObject_isZero X a n a le_rfl

/-- **Full upper endpoint from the total degree.** If $a+l>n$, the last image
inclusion is an isomorphism onto the actual $H^n(R^+F(X))$ target.

Source: derived here. -/
theorem nativeRightDerivedFinitePostnikovFiltration_top_isIso
    (X : DerivedCategory.Plus C) (n a : ℤ) (l : ℕ) (hn : n < a + l) :
    IsIso ((F.nativeRightDerivedFinitePostnikovFiltration X n a l).filtration.ι.app
      (⊤ : Fin (l + 1))) := by
  rw [nativeRightDerivedFinitePostnikovFiltration_ι]
  simpa using F.nativeRightDerivedPostnikovFilteredObject_ι_isIso X n (a + l) hn

/-- **Finite exhaustion of ordinary right-derived homology.** A window with
$a+l>n$ exhibits the original target $H^n(R^+F(X))$ as the colimit of its finite
Postnikov image diagram. A lower bound $a$ additionally gives its zero first term.

Source: derived here. -/
def nativeRightDerivedFinitePostnikovIsColimit
    (X : DerivedCategory.Plus C) (n a : ℤ) (l : ℕ) (hn : n < a + l) :
    IsColimit (Filtration.fullTopCocone
      (F.nativeRightDerivedFinitePostnikovFiltration X n a l).filtration) := by
  letI := F.nativeRightDerivedFinitePostnikovFiltration_top_isIso X n a l hn
  exact Filtration.fullTopCoconeIsColimit _

/-- **Original input map on the finite colimit.** The finite Postnikov colimit
map induced by any input morphism is its actual ordinary right-derived homology map.

Source: derived here. -/
theorem nativeRightDerivedFinitePostnikovMap_colimit {X Y : DerivedCategory.Plus C}
    (f : X ⟶ Y) (n a : ℤ) (l : ℕ) (hn : n < a + l) :
    (F.nativeRightDerivedFinitePostnikovIsColimit X n a l hn).desc
        { pt := (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj Y)
          ι := (F.nativeRightDerivedFinitePostnikovMap f n a l).natTrans ≫
            (F.nativeRightDerivedFinitePostnikovFiltration Y n a l).filtration.ι } =
      (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) := by
  letI := F.nativeRightDerivedFinitePostnikovFiltration_top_isIso X n a l hn
  exact Filtration.fullTopCocone_filteredMap_desc (F.nativeRightDerivedFinitePostnikovMap f n a l)

/-- **Canonical finite upper cut.** The length $\max(n-a+1,0)$ places the last
cut strictly above $n$, including when the total degree lies below the lower cut.

Source: derived here. -/
theorem finitePostnikovCanonicalCut_bound (n a : ℤ) :
    n < a + ((n - a + 1).toNat : ℤ) := by omega

/-- **Canonical finite Postnikov filtration.** In total degree $n$, use the
consecutive cuts from $a$ through $a+\max(n-a+1,0)$. Its underlying object is
the same ordinary $H^n(R^+F(X))$, with no chosen upper window supplied.

Source: derived here. -/
def nativeRightDerivedCanonicalPostnikovFiltration
    (X : DerivedCategory.Plus C) (n a : ℤ) :
    FilteredObject D (Fin ((n - a + 1).toNat + 1)) :=
  F.nativeRightDerivedFinitePostnikovFiltration X n a (n - a + 1).toNat

/-- **Zero first canonical cut.** A lower bound $a$ of the original input makes
the first term of the canonical finite filtration zero.

Source: derived here. -/
theorem nativeRightDerivedCanonicalPostnikovFiltration_bottom_isZero
    (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] (n : ℤ) :
    IsZero ((F.nativeRightDerivedCanonicalPostnikovFiltration X n a).filtration.obj
      (⊥ : Fin ((n - a + 1).toNat + 1))) :=
  F.nativeRightDerivedFinitePostnikovFiltration_bottom_isZero X a n _

/-- **Full last canonical cut.** The last inclusion of the canonical finite
filtration is an isomorphism onto the actual ordinary right-derived homology.

Source: derived here. -/
instance nativeRightDerivedCanonicalPostnikovFiltration_top_isIso
    (X : DerivedCategory.Plus C) (n a : ℤ) :
    IsIso ((F.nativeRightDerivedCanonicalPostnikovFiltration X n a).filtration.ι.app
      (⊤ : Fin ((n - a + 1).toNat + 1))) :=
  F.nativeRightDerivedFinitePostnikovFiltration_top_isIso X n a _
    (finitePostnikovCanonicalCut_bound n a)

/-- **Canonical finite exhaustion.** The actual ordinary right-derived homology
is the colimit of its canonical finite Postnikov image diagram. If the original
input is bounded below by $a$, the same finite filtration also starts at zero.

Source: derived here. -/
def nativeRightDerivedCanonicalPostnikovIsColimit
    (X : DerivedCategory.Plus C) (n a : ℤ) :
    IsColimit (Filtration.fullTopCocone
      (F.nativeRightDerivedCanonicalPostnikovFiltration X n a).filtration) :=
  Filtration.fullTopCoconeIsColimit _

end CategoryTheory.Functor
