/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.MapFunctorComposition
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Additive coefficient composition for actual homotopy equivalences

Fix a complex shape $c$ and additive coefficient functors $F:\mathcal C\to\mathcal D$,
$G:\mathcal D\to\mathcal E$, with $\mathcal E$ abelian. An actual homotopy equivalence
$e:K\simeq L$ has mapped equivalences under successive and composite transport.
The componentwise comparison $\mu_K:G_*(F_*(K))\cong(GF)_*(K)$ intertwines both
original forward and reverse chain maps.

Conjugating by $\mu_K,\mu_L$ gives the same composite-coefficient maps, and the
induced homology maps agree in every degree. These are raw complex laws: they
require additivity of the coefficient functors, not exactness.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v u' v' u'' v'' uι

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable {ι : Type uι} (c : ComplexShape ι)
variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
variable {K L : HomologicalComplex C c} (e : HomotopyEquiv K L)

/-- For additive coefficient functors $F,G$, an actual homotopy equivalence $e:K\simeq L$
and componentwise composition comparisons $\mu_K,\mu_L$, forward maps satisfy
$\mu_LG_*(F_*(e))=(GF)_*(e)\mu_K$.

Source: derived here.
-/
theorem mappedHomotopyEquiv_comp_hom :
    (G.mapHomotopyEquiv (F.mapHomotopyEquiv e)).hom ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app L =
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app K ≫
        ((F ⋙ G).mapHomotopyEquiv e).hom :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.naturality e.hom

/-- For additive coefficient functors $F,G$ and an actual homotopy equivalence $e:K\simeq L$,
the reverse maps satisfy $\mu_KG_*(F_*(e^{-1}))=(GF)_*(e^{-1})\mu_L$ under the
componentwise composition comparisons.

Source: derived here.
-/
theorem mappedHomotopyEquiv_comp_inv :
    (G.mapHomotopyEquiv (F.mapHomotopyEquiv e)).inv ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app K =
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app L ≫
        ((F ⋙ G).mapHomotopyEquiv e).inv :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.naturality e.inv

/-- For additive coefficient functors and an actual homotopy equivalence, the forward
map after successive coefficient transport conjugates to the actual forward map
of composite transport: $\mu_LG_*(F_*(e))\mu_K^{-1}=(GF)_*(e)$.

Source: derived here.
-/
theorem mappedHomotopyEquiv_comp_conjugate_hom :
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).inv.app K ≫
        (G.mapHomotopyEquiv (F.mapHomotopyEquiv e)).hom ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app L =
      ((F ⋙ G).mapHomotopyEquiv e).hom := by
  rw [mappedHomotopyEquiv_comp_hom]
  exact Iso.inv_hom_id_assoc
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K) _

/-- For additive coefficient functors and an actual homotopy equivalence, the reverse
map after successive coefficient transport conjugates to the actual reverse map
of composite transport: $\mu_KG_*(F_*(e^{-1}))\mu_L^{-1}=(GF)_*(e^{-1})$.

Source: derived here.
-/
theorem mappedHomotopyEquiv_comp_conjugate_inv :
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).inv.app L ≫
        (G.mapHomotopyEquiv (F.mapHomotopyEquiv e)).inv ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app K =
      ((F ⋙ G).mapHomotopyEquiv e).inv := by
  rw [mappedHomotopyEquiv_comp_inv]
  exact Iso.inv_hom_id_assoc
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app L) _

/-- For additive coefficient functors with abelian target and an actual homotopy
equivalence, the conjugated forward map of successive transport and the forward
map of composite transport induce the same homology map in every degree.

Source: derived here.
-/
theorem mappedHomotopyEquiv_comp_homology (i : ι) :
    (homologyFunctor E c i).map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).inv.app K ≫
          (G.mapHomotopyEquiv (F.mapHomotopyEquiv e)).hom ≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app L) =
      (homologyFunctor E c i).map ((F ⋙ G).mapHomotopyEquiv e).hom :=
  congrArg (homologyFunctor E c i).map (mappedHomotopyEquiv_comp_conjugate_hom c F G e)

end HomologicalComplex
