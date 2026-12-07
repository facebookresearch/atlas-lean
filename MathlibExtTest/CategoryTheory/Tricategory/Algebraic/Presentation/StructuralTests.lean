/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Presentation.Structural

/-!
# Typed interface checks for the opposite structural comparisons

On the opposite structure `TriDual.Op T` of a `TricategoryStruct` on `T`:
precomposition is the source postcomposition pseudofunctor and postcomposition is
the source precomposition pseudofunctor; the composition identity comparison is
the source comparison at swapped factors, as an equation and heterogeneously; and
the left and right whiskering compositors, together with their identity
comparisons, exchange with the source right and left ones.
-/

namespace CategoryTheory.TricategoryStruct

open Category Bicategory Pseudofunctor

universe x w v u

variable {T : Type u} [S : TricategoryStruct.{x, w, v, u} T]
variable {a b c : T}

/-- Complete Op precomposition is the actual source postcomposition PF. -/
example (a : T) (h : b ⟶ c) :
    @TricategoryStruct.preComp (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) h (TriDual.Op.of a) =
      @TricategoryStruct.postComp T S a b c h :=
  preComp_op a h

/-- Complete Op postcomposition is the actual source precomposition PF. -/
example (f : a ⟶ b) (c : T) :
    @TricategoryStruct.postComp (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a) f =
      @TricategoryStruct.preComp T S a b f c :=
  postComp_op f c

/-- The Op composition identity comparison is the source comparison at swapped factors. -/
example (f : a ⟶ b) (g : b ⟶ c) :
    (@TricategoryStruct.comp' (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a)).mapId (g, f) =
      (@TricategoryStruct.comp' T S a b c).mapId (f, g) :=
  mapId_op f g

/-- The same composition identity comparison, heterogeneously. -/
example (f : a ⟶ b) (g : b ⟶ c) :
    HEq ((@TricategoryStruct.comp' (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a)).mapId (g, f))
      ((@TricategoryStruct.comp' T S a b c).mapId (f, g)) :=
  heq_of_eq (mapId_op f g)

/-- The Op left compositor is the source right compositor. -/
example {p q r : a ⟶ b} (eta : p ⟶ q) (theta : q ⟶ r) (h : b ⟶ c) :
    @TricategoryStruct.whiskerLeftComp (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a) h p q r eta theta =
      @TricategoryStruct.whiskerRightComp T S a b c p q r eta theta h :=
  whiskerLeftComp_op eta theta h

/-- The Op right compositor is the source left compositor. -/
example (f : a ⟶ b) {p q r : b ⟶ c} (eta : p ⟶ q) (theta : q ⟶ r) :
    @TricategoryStruct.whiskerRightComp (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a) p q r eta theta f =
      @TricategoryStruct.whiskerLeftComp T S a b c f p q r eta theta :=
  whiskerRightComp_op f eta theta

/-- Op left-whiskering's identity comparison is the source right-whiskering comparison. -/
example (f : a ⟶ b) (g : b ⟶ c) :
    @TricategoryStruct.whiskerLeftId (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a) g f =
      @TricategoryStruct.whiskerRightId T S a b c f g :=
  whiskerLeftId_op f g

/-- Op right-whiskering's identity comparison is the source left-whiskering comparison. -/
example (f : a ⟶ b) (g : b ⟶ c) :
    @TricategoryStruct.whiskerRightId (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a) g f =
      @TricategoryStruct.whiskerLeftId T S a b c f g :=
  whiskerRightId_op f g

end CategoryTheory.TricategoryStruct
