/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Adjunction.FiniteCopyAdjunction
public import MathlibExt.CategoryTheory.Adjunction.ConjugateHomNaturality

/-!
**Matrix units on the original finite copies have transposed native mates.**

In a preadditive category with the original two-copy colimit and limit,
the left-copy matrix unit $E_{ij}$ is $\iota_i\circ q_j$.
Its native conjugate is the right-copy map $u_j\circ p_i$, the transposed
matrix unit on the original product coordinates.

The proof uses native unit/counit conjugacy and the actual copy-coordinate
reader. Composition is the original Kronecker matrix product, with the
reversed order required by native conjugation. No expected mate equation or
replacement biproduct isomorphism is supplied as a premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.FiniteCopy

universe u v

variable (C : Type u) [Category.{v} C] [Preadditive C]
  [HasLimitsOfShape J C] [HasColimitsOfShape J C]

/-- **The left-copy matrix unit on the original coproduct.**

For original indices $i,j$, the natural transformation $E_{ij}:L\to L$
has component $\iota_i\circ q_j$, sending copy $j$ to copy $i$.

Source: derived here.
-/
def leftMatrixUnit (i j : Fin 2) : left C ⟶ left C where
  app X := leftπ C X j ≫ leftι C X i
  naturality {X Y} f := by
    calc
      _ = ((left C).map f ≫ leftπ C Y j) ≫ leftι C Y i := (Category.assoc _ _ _).symm
      _ = (leftπ C X j ≫ f) ≫ leftι C Y i := by rw [leftπ_naturality]
      _ = leftπ C X j ≫ (f ≫ leftι C Y i) := Category.assoc _ _ _
      _ = leftπ C X j ≫ (leftι C X i ≫ (left C).map f) := by rw [← leftι_naturality]
      _ = _ := (Category.assoc _ _ _).symm

/-- **The transposed right-copy matrix unit on the original product.**

For original indices $i,j$, the natural transformation $E_{ij}^{\vee}:R\to R$
has component $u_j\circ p_i$, sending product coordinate $i$ to coordinate $j$.

Source: derived here.
-/
def rightMatrixUnit (i j : Fin 2) : right C ⟶ right C where
  app X := rightπ C X i ≫ rightι C X j
  naturality {X Y} f := by
    calc
      _ = ((right C).map f ≫ rightπ C Y i) ≫ rightι C Y j := (Category.assoc _ _ _).symm
      _ = (rightπ C X i ≫ f) ≫ rightι C Y j := by rw [rightπ_naturality]
      _ = rightπ C X i ≫ (f ≫ rightι C Y j) := Category.assoc _ _ _
      _ = rightπ C X i ≫ (rightι C X j ≫ (right C).map f) := by rw [← rightι_naturality]
      _ = _ := (Category.assoc _ _ _).symm

/-- **Original inclusion coordinate of the left matrix unit.**

The left unit $E_{ij}$ takes the original copy-$k$ inclusion to the
copy-$i$ inclusion when $k=j$, and to zero otherwise.

Source: derived here.
-/
theorem leftι_matrixUnit (X : C) (i j k : Fin 2) :
    leftι C X k ≫ (leftMatrixUnit C i j).app X =
      (if k = j then 𝟙 X else 0) ≫ leftι C X i := by
  change leftι C X k ≫ (leftπ C X j ≫ leftι C X i) = _
  rw [← Category.assoc, leftι_leftπ]

/-- **Original projection coordinate of the right matrix unit.**

The transposed right unit $E_{ij}^{\vee}$ has its copy-$k$ output equal
to the original $p_i$ when $k=j$, and zero otherwise.

Source: derived here.
-/
theorem rightMatrixUnit_rightπ (Y : C) (i j k : Fin 2) :
    (rightMatrixUnit C i j).app Y ≫ rightπ C Y k =
      rightπ C Y i ≫ (if k = j then 𝟙 Y else 0) := by
  change (rightπ C Y i ≫ rightι C Y j) ≫ rightπ C Y k = _
  rw [Category.assoc, rightι_rightπ]

/-- **The native matrix mate is the original transposed product map.**

For every $i,j$, native conjugation of $E_{ij}:L\to L$ is precisely
$E_{ij}^{\vee}:R\to R$. The proof reads the original counit equation
at every original copy coordinate.

Source: derived here.
-/
theorem conjugateEquiv_leftMatrixUnit (i j : Fin 2) :
    conjugateEquiv (adjunction C) (adjunction C) (leftMatrixUnit C i j) =
      rightMatrixUnit C i j := by
  apply NatTrans.ext
  funext Y
  apply limit.hom_ext
  intro k
  change (conjugateEquiv (adjunction C) (adjunction C) (leftMatrixUnit C i j)).app Y ≫
      rightπ C Y k.as = (rightMatrixUnit C i j).app Y ≫ rightπ C Y k.as
  calc
    _ = (conjugateEquiv (adjunction C) (adjunction C) (leftMatrixUnit C i j)).app Y ≫
        (leftι C ((right C).obj Y) k.as ≫ (adjunction C).counit.app Y) := by rw [leftι_counit]
    _ = (leftι C ((right C).obj Y) k.as ≫
        (left C).map ((conjugateEquiv (adjunction C) (adjunction C)
          (leftMatrixUnit C i j)).app Y)) ≫ (adjunction C).counit.app Y := by
      rw [leftι_naturality, Category.assoc]
    _ = leftι C ((right C).obj Y) k.as ≫
        ((left C).map ((conjugateEquiv (adjunction C) (adjunction C)
          (leftMatrixUnit C i j)).app Y) ≫ (adjunction C).counit.app Y) := Category.assoc _ _ _
    _ = leftι C ((right C).obj Y) k.as ≫
        ((leftMatrixUnit C i j).app ((right C).obj Y) ≫ (adjunction C).counit.app Y) := by
      rw [conjugateEquiv_counit]
    _ = (leftι C ((right C).obj Y) k.as ≫ leftπ C ((right C).obj Y) j) ≫
        (leftι C ((right C).obj Y) i ≫ (adjunction C).counit.app Y) := by
      change _ = _
      simp only [leftMatrixUnit, Category.assoc]
    _ = (if k.as = j then 𝟙 ((right C).obj Y) else 0) ≫ rightπ C Y i := by
      rw [leftι_leftπ, leftι_counit]
    _ = rightπ C Y i ≫ (if k.as = j then 𝟙 Y else 0) := by
      by_cases h : k.as = j <;> simp only [h, if_pos, if_neg, Category.id_comp,
        Category.comp_id, comp_zero, zero_comp]
    _ = _ := (rightMatrixUnit_rightπ C Y i j k.as).symm

/-- **Ordered multiplication of the original left matrix units.**

The successive operations $E_{ij}$ then $E_{kl}$ have value $E_{kj}$
when $i=l$, and zero otherwise, in the original coproduct coordinates.

Source: derived here.
-/
theorem leftMatrixUnit_comp (i j k l : Fin 2) :
    leftMatrixUnit C i j ≫ leftMatrixUnit C k l =
      if i = l then leftMatrixUnit C k j else 0 := by
  apply NatTrans.ext
  funext X
  by_cases h : i = l
  · rw [if_pos h, NatTrans.comp_app]
    subst l
    change (leftπ C X j ≫ leftι C X i) ≫ (leftπ C X i ≫ leftι C X k) =
      leftπ C X j ≫ leftι C X k
    calc
      _ = leftπ C X j ≫ (leftι C X i ≫ leftπ C X i) ≫ leftι C X k := by
        simp only [Category.assoc]
      _ = _ := by rw [leftι_leftπ, if_pos rfl, Category.id_comp]
  · rw [if_neg h, NatTrans.comp_app, NatTrans.zero_app]
    change (leftπ C X j ≫ leftι C X i) ≫ (leftπ C X l ≫ leftι C X k) = 0
    calc
      _ = leftπ C X j ≫ (leftι C X i ≫ leftπ C X l) ≫ leftι C X k := by
        simp only [Category.assoc]
      _ = _ := by rw [leftι_leftπ, if_neg h, zero_comp, comp_zero]

/-- **Native conjugation retains the reversed matrix multiplication order.**

Conjugating $E_{kl}\circ E_{ij}$ gives $E_{ij}^{\vee}\circ E_{kl}^{\vee}$,
as a consequence of the native conjugate-composition law and the proven actual mates.

Source: derived here.
-/
theorem conjugateEquiv_matrixUnit_comp (i j k l : Fin 2) :
    conjugateEquiv (adjunction C) (adjunction C)
      (leftMatrixUnit C i j ≫ leftMatrixUnit C k l) =
      rightMatrixUnit C k l ≫ rightMatrixUnit C i j := by
  rw [← conjugateEquiv_comp, conjugateEquiv_leftMatrixUnit, conjugateEquiv_leftMatrixUnit]

end CategoryTheory.FiniteCopy
