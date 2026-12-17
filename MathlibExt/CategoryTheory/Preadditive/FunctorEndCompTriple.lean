/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Preadditive.FunctorEnd
public import Mathlib.Algebra.Ring.CompTypeclasses

/-!
# Computed endomorphism-ring composition for semilinear transport

For additive functors $F:\mathcal C\to\mathcal D$, $G:\mathcal D\to\mathcal E$ between
preadditive categories, their existing endomorphism-ring maps satisfy
$\operatorname{End}(GF)=\operatorname{End}(G)\operatorname{End}(F)$ at every object.
This equality computes the ring-homomorphism composition constraint needed to compose
semilinear maps over the original functor-induced ring maps.

Source: derived here.
-/

@[expose] public section

open CategoryTheory

universe u v u' v' u'' v''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {E : Type u''} [Category.{v''} E] [Preadditive E]
variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

/-- **The computed semilinear composition constraint.**
Let $F:\mathcal C\to\mathcal D$, $G:\mathcal D\to\mathcal E$ be additive functors
between preadditive categories, and let $X\in\mathcal C$.
For additive functors
between preadditive categories, the original endomorphism-ring maps at $X$ form
a composition triple with the original map of the composite functor.

Source: derived here.
-/
theorem mapEndRingHomCompTriple (X : C) :
    RingHomCompTriple (F.mapEndRingHom X) (G.mapEndRingHom (F.obj X))
      ((F ⋙ G).mapEndRingHom X) :=
  ⟨(Functor.mapEndRingHom_comp F G X).symm⟩

end CategoryTheory.Functor
