/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Adjunction.SectionsComparison
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Constant sheaves and sections under pullback

Let `G : C ⥤ D` be a continuous functor between sites which preserves a terminal
object, and let `L` be an actual left adjoint of its sheaf pushforward. Then `L`
carries constant sheaves to constant sheaves: both functors are left adjoint to evaluation at the image terminal
object. The inverse of this canonical constant comparison induces the map from
global sections to global sections after pullback, through the native mates
correspondence. The map is defined from the adjunctions, without a prescribed
sections comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC uD vD uA vA

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD}
  [Category.{vC} C] [Category.{vD} D]
  (G : C ⥤ D) (A : Type uA) [Category.{vA} A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [G.IsContinuous J K] [HasWeakSheafify J A] [HasWeakSheafify K A]
  [PreservesLimit (Functor.empty.{0} C) G]
  (L : Sheaf J A ⥤ Sheaf K A)
  (adj : L ⊣ G.sheafPushforwardContinuous A J K)
  {T : C} (hT : IsTerminal T)

/-- An actual left adjoint of sheaf pushforward carries constants to constants,
by uniqueness of the left adjoint to sections at the image terminal object. -/
def sheafPullbackConstantIso :
    constantSheaf J A ⋙ L ≅ constantSheaf K A :=
  ((constantSheafAdj J A hT).comp
    adj).leftAdjointUniq
      (constantSheafAdj K A (hT.isTerminalObj G))

variable [HasGlobalSectionsFunctor J A] [HasGlobalSectionsFunctor K A]

/-- Pullback induces a map on global sections from its canonical constant-sheaf
comparison. This uses only the constant/global-sections adjunctions. -/
def sheafPullbackGlobalSectionsMap :
    Sheaf.Γ J A ⟶ L ⋙ Sheaf.Γ K A :=
  (constantSheafΓAdj J A).sectionsComparison (constantSheafΓAdj K A)
    (L) (sheafPullbackConstantIso G A J K L adj hT).inv

/-- The actual counit transpose of the pullback map on global sections. -/
@[reassoc]
theorem sheafPullbackGlobalSectionsMap_counit (F : Sheaf J A) :
    (constantSheaf K A).map ((sheafPullbackGlobalSectionsMap G A J K L adj hT).app F) ≫
        (constantSheafΓAdj K A).counit.app ((L).obj F) =
      (sheafPullbackConstantIso G A J K L adj hT).inv.app ((Sheaf.Γ J A).obj F) ≫
        (L).map ((constantSheafΓAdj J A).counit.app F) :=
  (constantSheafΓAdj J A).sectionsComparison_counit (constantSheafΓAdj K A)
    (L) (sheafPullbackConstantIso G A J K L adj hT).inv F

/-- The unit transpose uses the literal inverse constant-sheaf comparison. -/
@[reassoc]
theorem sheafPullbackGlobalSectionsMap_unit (B : A) :
    (constantSheafΓAdj J A).unit.app B ≫
        (sheafPullbackGlobalSectionsMap G A J K L adj hT).app ((constantSheaf J A).obj B) =
      (constantSheafΓAdj K A).unit.app B ≫
        (Sheaf.Γ K A).map ((sheafPullbackConstantIso G A J K L adj hT).inv.app B) :=
  (constantSheafΓAdj J A).sectionsComparison_unit (constantSheafΓAdj K A)
    (L) (sheafPullbackConstantIso G A J K L adj hT).inv B

/-- The component is the native transpose of the inverse constant comparison
followed by the image of the source global-sections counit. -/
theorem sheafPullbackGlobalSectionsMap_app (F : Sheaf J A) :
    (sheafPullbackGlobalSectionsMap G A J K L adj hT).app F =
      (constantSheafΓAdj K A).homEquiv ((Sheaf.Γ J A).obj F)
        ((L).obj F)
        ((sheafPullbackConstantIso G A J K L adj hT).inv.app ((Sheaf.Γ J A).obj F) ≫
          (L).map ((constantSheafΓAdj J A).counit.app F)) :=
  (constantSheafΓAdj J A).sectionsComparison_app (constantSheafΓAdj K A)
    (L) (sheafPullbackConstantIso G A J K L adj hT).inv F

end CategoryTheory.Functor
