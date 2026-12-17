/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
**The native constant--colimit and constant--limit adjunctions give two-copy coordinates.**

Let $J$ be the discrete category on $\operatorname{Fin}2$, and let $C$
have $J$-indexed limits and colimits. Native adjunction composition gives
$(\operatorname{const}_J\,\operatorname{colim})\dashv
(\operatorname{const}_J\,\operatorname{lim})$.

The original left Hom coordinate at $i$ is precomposition by the $i$th
colimit inclusion. The original right coordinate is postcomposition by the
$i$th limit projection. In a preadditive category, their Kronecker insertions
and projections give matrix units without a replacement biproduct model.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.FiniteCopy

universe u v

/-- **The original discrete two-index category.**

Let $J$ be the discrete category on the two original indices $0,1$.

Source: derived here.
-/
abbrev J := Discrete (Fin 2)

variable (C : Type u) [Category.{v} C] [HasLimitsOfShape J C] [HasColimitsOfShape J C]

/-- **The native coproduct of two constant copies.**

The left copy functor sends $X$ to the colimit of its constant $J$-diagram.
Its maps are the original constant-diagram colimit maps.

Source: derived here.
-/
def left : C ⥤ C := (Functor.const J : C ⥤ J ⥤ C) ⋙ colim

/-- **The native product of two constant copies.**

The right copy functor sends $Y$ to the limit of its constant $J$-diagram.
Its maps are the original constant-diagram limit maps.

Source: derived here.
-/
def right : C ⥤ C := (Functor.const J : C ⥤ J ⥤ C) ⋙ lim

/-- **The existing native adjunctions compose to the two-copy adjunction.**

Compose $\operatorname{const}_J\dashv\operatorname{lim}$ and
$\operatorname{colim}\dashv\operatorname{const}_J$. The left and right
functors are the original colimit and limit copy functors above.

Source: derived here.
-/
def adjunction : left C ⊣ right C := (constLimAdj J C).comp (colimConstAdj J C)

/-- **The original left copy inclusion.**

For $i\in\operatorname{Fin}2$, the map $\iota_i:X\to L(X)$ is the
native $i$th inclusion of the constant-diagram colimit.

Source: derived here.
-/
def leftι (X : C) (i : Fin 2) : X ⟶ (left C).obj X :=
  colimit.ι ((Functor.const J : C ⥤ J ⥤ C).obj X) ⟨i⟩

/-- **The original right copy projection.**

For $i\in\operatorname{Fin}2$, the map $p_i:R(Y)\to Y$ is the
native $i$th projection of the constant-diagram limit.

Source: derived here.
-/
def rightπ (Y : C) (i : Fin 2) : (right C).obj Y ⟶ Y :=
  limit.π ((Functor.const J : C ⥤ J ⥤ C).obj Y) ⟨i⟩

/-- **The native copy adjunction has the original row and column coordinates.**

For $f:L(X)\to Y$ and index $i$, the $i$th projection of its native
adjoint is $f\circ\iota_i$. This is the actual component of the two
native Hom-equivalence constructors.

Source: derived here.
-/
theorem homEquiv_coordinate {X Y : C} (f : (left C).obj X ⟶ Y) (i : Fin 2) :
    (adjunction C).homEquiv X Y f ≫ rightπ C Y i = leftι C X i ≫ f := by
  simp only [adjunction, Adjunction.comp_homEquiv, constLimAdj, colimConstAdj,
    Adjunction.mk'_homEquiv, Equiv.trans_apply, rightπ, leftι, limit.lift_π]
  rfl

section Preadditive

variable [Preadditive C]

/-- **Additivity of the original left copy functor.**

The constant functor is additive, and the native colimit functor is additive
as the left adjoint of that additive right adjoint. Their composition is additive.

Source: derived here.
-/
instance left_additive : (left C).Additive := by
  letI : (Functor.const J : C ⥤ J ⥤ C).Additive :=
    { map_add := fun {X Y} {f g} => by
        apply NatTrans.ext
        funext j
        rfl }
  letI : (colim : (J ⥤ C) ⥤ C).Additive := (colimConstAdj J C).left_adjoint_additive
  change ((Functor.const J : C ⥤ J ⥤ C) ⋙ (colim : (J ⥤ C) ⥤ C)).Additive
  infer_instance

/-- **Additivity of the original right copy functor.**

The native limit functor is additive as the right adjoint of the additive
constant functor. Its composition with the constant functor is additive.

Source: derived here.
-/
instance right_additive : (right C).Additive := by
  letI : (Functor.const J : C ⥤ J ⥤ C).Additive :=
    { map_add := fun {X Y} {f g} => by
        apply NatTrans.ext
        funext j
        rfl }
  letI : (lim : (J ⥤ C) ⥤ C).Additive := (constLimAdj J C).right_adjoint_additive
  change ((Functor.const J : C ⥤ J ⥤ C) ⋙ (lim : (J ⥤ C) ⥤ C)).Additive
  infer_instance

/-- **Kronecker projection of the original colimit copy.**

The map $q_i:L(X)\to X$ is the native colimit descent with component
$\operatorname{id}_X$ at $i$ and zero at the other original index.

Source: derived here.
-/
def leftπ (X : C) (i : Fin 2) : (left C).obj X ⟶ X :=
  colimit.desc ((Functor.const J : C ⥤ J ⥤ C).obj X)
    ⟨X, Discrete.natTrans (fun j => if j.as = i then 𝟙 X else 0)⟩

/-- **Kronecker insertion into the original limit copy.**

The map $u_i:Y\to R(Y)$ is the native limit lift with component
$\operatorname{id}_Y$ at $i$ and zero at the other original index.

Source: derived here.
-/
def rightι (Y : C) (i : Fin 2) : Y ⟶ (right C).obj Y :=
  limit.lift ((Functor.const J : C ⥤ J ⥤ C).obj Y)
    ⟨Y, Discrete.natTrans (fun j => if j.as = i then 𝟙 Y else 0)⟩

/-- **Original colimit inclusion--projection coordinate.**

The composite $q_j\circ\iota_i$ is identity when $i=j$ and zero otherwise.

Source: derived here.
-/
theorem leftι_leftπ (X : C) (i j : Fin 2) :
    leftι C X i ≫ leftπ C X j = if i = j then 𝟙 X else 0 := by
  rw [leftι, leftπ, colimit.ι_desc]
  rfl

/-- **Original limit insertion--projection coordinate.**

The composite $p_j\circ u_i$ is identity when $j=i$ and zero otherwise.

Source: derived here.
-/
theorem rightι_rightπ (Y : C) (i j : Fin 2) :
    rightι C Y i ≫ rightπ C Y j = if j = i then 𝟙 Y else 0 := by
  rw [rightι, rightπ, limit.lift_π]
  rfl

/-- **Naturality of the original left copy inclusion.**

For $f:X\to Y$, the copy map carries $\iota_i$ to $\iota_i$ followed by $f$.

Source: derived here.
-/
@[reassoc]
theorem leftι_naturality {X Y : C} (f : X ⟶ Y) (i : Fin 2) :
    leftι C X i ≫ (left C).map f = f ≫ leftι C Y i :=
  colimit.ι_map ((Functor.const J : C ⥤ J ⥤ C).map f) ⟨i⟩

/-- **Naturality of the original right copy projection.**

For $f:X\to Y$, projecting the right copy map equals projecting first and then $f$.

Source: derived here.
-/
@[reassoc]
theorem rightπ_naturality {X Y : C} (f : X ⟶ Y) (i : Fin 2) :
    (right C).map f ≫ rightπ C Y i = rightπ C X i ≫ f :=
  limit.map_π ((Functor.const J : C ⥤ J ⥤ C).map f) ⟨i⟩

/-- **Naturality of the original left Kronecker projection.**

For $f:X\to Y$, the left copy map followed by $q_i$ equals
$f$ preceded by the original $q_i$. The proof reads every original colimit inclusion.

Source: derived here.
-/
@[reassoc]
theorem leftπ_naturality {X Y : C} (f : X ⟶ Y) (i : Fin 2) :
    (left C).map f ≫ leftπ C Y i = leftπ C X i ≫ f := by
  apply colimit.hom_ext
  intro k
  change leftι C X k.as ≫ ((left C).map f ≫ leftπ C Y i) =
    leftι C X k.as ≫ (leftπ C X i ≫ f)
  calc
    _ = (leftι C X k.as ≫ (left C).map f) ≫ leftπ C Y i := (Category.assoc _ _ _).symm
    _ = (f ≫ leftι C Y k.as) ≫ leftπ C Y i := by rw [leftι_naturality]
    _ = f ≫ (leftι C Y k.as ≫ leftπ C Y i) := Category.assoc _ _ _
    _ = f ≫ (if k.as = i then 𝟙 Y else 0) := by rw [leftι_leftπ]
    _ = (if k.as = i then 𝟙 X else 0) ≫ f := by
      by_cases h : k.as = i <;> simp only [h, if_pos, if_neg, Category.comp_id,
        Category.id_comp, comp_zero, zero_comp]
    _ = (leftι C X k.as ≫ leftπ C X i) ≫ f := by rw [leftι_leftπ]
    _ = _ := Category.assoc _ _ _

/-- **Naturality of the original right Kronecker insertion.**

For $f:X\to Y$, inserting into the original $i$th copy then applying
the right copy map equals $f$ followed by the original $i$th insertion.

Source: derived here.
-/
@[reassoc]
theorem rightι_naturality {X Y : C} (f : X ⟶ Y) (i : Fin 2) :
    rightι C X i ≫ (right C).map f = f ≫ rightι C Y i := by
  apply limit.hom_ext
  intro k
  change (rightι C X i ≫ (right C).map f) ≫ rightπ C Y k.as =
    (f ≫ rightι C Y i) ≫ rightπ C Y k.as
  calc
    _ = rightι C X i ≫ ((right C).map f ≫ rightπ C Y k.as) := Category.assoc _ _ _
    _ = rightι C X i ≫ (rightπ C X k.as ≫ f) := by rw [rightπ_naturality]
    _ = (rightι C X i ≫ rightπ C X k.as) ≫ f := (Category.assoc _ _ _).symm
    _ = (if k.as = i then 𝟙 X else 0) ≫ f := by rw [rightι_rightπ]
    _ = f ≫ (if k.as = i then 𝟙 Y else 0) := by
      by_cases h : k.as = i <;> simp only [h, if_pos, if_neg, Category.comp_id,
        Category.id_comp, comp_zero, zero_comp]
    _ = f ≫ (rightι C Y i ≫ rightπ C Y k.as) := by rw [rightι_rightπ]
    _ = _ := (Category.assoc _ _ _).symm

/-- **The original copy counit reads the corresponding product coordinate.**

For $Y\in C$ and index $i$, the copy counit after the original $i$th
coproduct inclusion of $R(Y)$ is the original $i$th product projection.

Source: derived here.
-/
theorem leftι_counit (Y : C) (i : Fin 2) :
    leftι C ((right C).obj Y) i ≫ (adjunction C).counit.app Y = rightπ C Y i := by
  have hc : (adjunction C).homEquiv ((right C).obj Y) Y ((adjunction C).counit.app Y) =
      𝟙 ((right C).obj Y) := by
    apply ((adjunction C).homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    simp only [Adjunction.homEquiv_counit, Functor.map_id, Category.id_comp]
  have h := homEquiv_coordinate C ((adjunction C).counit.app Y) i
  rw [hc, Category.id_comp] at h
  exact h.symm

end Preadditive

end CategoryTheory.FiniteCopy
