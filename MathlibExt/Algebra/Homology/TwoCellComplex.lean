/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Tactic.FinCases

/-!
# Two-cell complexes and their original differential

The interval with vertices $0,1$ has one arrow $0\to1$. A morphism $d:X\to Y$ in
an additive category therefore defines a complex without any condition on $d^2$.
Morphisms are the actual commuting squares, and extension by zero places the two cells
in integer degrees $0,1$.

Source: derived here.
-/

@[expose] public section

noncomputable section

open scoped Classical

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.TwoCell

/-- **The two-vertex interval.** Its only related pair is $0\to1$.

Source: derived here.
-/
def shape : ComplexShape (Fin 2) where
  Rel i j := i = 0 ∧ j = 1
  next_eq h h' := h.2.trans h'.2.symm
  prev_eq h h' := h.1.trans h'.1.symm

@[simp] lemma shape_rel (i j : Fin 2) : shape.Rel i j ↔ i = 0 ∧ j = 1 := Iff.rfl

@[simp] lemma next_zero : shape.next 0 = 1 := shape.next_eq' ⟨rfl, rfl⟩

@[simp] lemma next_one : shape.next 1 = 1 :=
  shape.next_eq_self' 1 (by intro i h; exact (by decide : (1 : Fin 2) ≠ 0) h.1)

@[simp] lemma prev_zero : shape.prev 0 = 0 :=
  shape.prev_eq_self' 0 (by intro i h; exact (by decide : (0 : Fin 2) ≠ 1) h.2)

@[simp] lemma prev_one : shape.prev 1 = 0 := shape.prev_eq' ⟨rfl, rfl⟩

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **A two-cell complex with constant object.** For $d:X\to X$, the sole differential
is $d$ from vertex $0$ to vertex $1$; all other differential components are zero.

Source: derived here.
-/
def constant (X : C) (d : X ⟶ X) : HomologicalComplex C shape where
  X _ := X
  d i j := if shape.Rel i j then d else 0
  shape i j h := if_neg h
  d_comp_d' i j k hij hjk := by
    exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (hij.2.symm.trans hjk.1))

@[simp] lemma constant_X (X : C) (d : X ⟶ X) (i : Fin 2) :
    (constant X d).X i = X := rfl

@[simp] lemma constant_d_zero_one (X : C) (d : X ⟶ X) :
    (constant X d).d 0 1 = d := if_pos ⟨rfl, rfl⟩

@[simp] lemma constant_d_zero_zero (X : C) (d : X ⟶ X) :
    (constant X d).d 0 0 = 0 := if_neg (by simp)

@[simp] lemma constant_d_one_zero (X : C) (d : X ⟶ X) :
    (constant X d).d 1 0 = 0 := if_neg (by simp)

@[simp] lemma constant_d_one_one (X : C) (d : X ⟶ X) :
    (constant X d).d 1 1 = 0 := if_neg (by simp)

/-- **The constant two-cell map.** A commuting equation $d_Xf=fd_Y$ gives the map with
both components equal to $f$.

Source: derived here.
-/
def map {X Y : C} {dX : X ⟶ X} {dY : Y ⟶ Y} (f : X ⟶ Y)
    (hf : dX ≫ f = f ≫ dY) : constant X dX ⟶ constant Y dY where
  f _ := f
  comm' i j hij := by
    simpa only [constant, if_pos hij] using hf.symm

@[simp] lemma map_f {X Y : C} {dX : X ⟶ X} {dY : Y ⟶ Y} (f : X ⟶ Y)
    (hf : dX ≫ f = f ≫ dY) (i : Fin 2) : (map f hf).f i = f := rfl

@[simp] lemma map_id (X : C) (d : X ⟶ X) :
    map (𝟙 X) (by simp) = 𝟙 (constant X d) := by ext i; rfl

@[simp] lemma map_comp {X Y Z : C} {dX : X ⟶ X} {dY : Y ⟶ Y} {dZ : Z ⟶ Z}
    (f : X ⟶ Y) (hf : dX ≫ f = f ≫ dY)
    (g : Y ⟶ Z) (hg : dY ≫ g = g ≫ dZ) :
    map (f ≫ g) (by rw [← Category.assoc, hf, Category.assoc, hg, ← Category.assoc]) =
      map f hf ≫ map g hg := by ext i; rfl

/-- **The identity contraction of the original differential.** The component
$h_{1,0}=1_X$ and the other components zero give $dh+hd=d$ at both vertices.
Thus the two-cell endomorphism with component $d$ is homotopic to zero.

Source: derived here.
-/
def differentialNullHomotopy (X : C) (d : X ⟶ X) :
    Homotopy (map d rfl) 0 where
  hom i j := if shape.Rel j i then 𝟙 X else 0
  zero i j hij := if_neg hij
  comm i := by
    fin_cases i <;>
      simp [dNext, prevD, next_zero, next_one, prev_zero, prev_one, constant, shape]

/-- **Vanishing of the differential action in homology.** The map with component $d$
acts by zero on both homology objects of the two-cell complex.

Source: derived here.
-/
lemma homologyMap_differential (X : C) (d : X ⟶ X) (i : Fin 2)
    [(constant X d).HasHomology i] :
    homologyMap (map d rfl) i = 0 := by
  simpa using (differentialNullHomotopy X d).homologyMap_eq i

/-- **Integer placement of the interval.** The vertices are embedded in $\mathbb Z$
as the integers $0,1$, with the same differential direction.

Source: derived here.
-/
def integerEmbedding : shape.Embedding (ComplexShape.up ℤ) :=
  ComplexShape.Embedding.mk' shape (ComplexShape.up ℤ) (fun i => (i.val : ℤ))
    (by intro i j hij; apply Fin.ext; exact_mod_cast hij)
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)

variable [HasZeroObject C]

/-- **The finite integer cochain complex.** Extend the original interval by zero;
its only possibly nonzero terms occur in degrees $0,1$.

Source: derived here.
-/
def cochain (X : C) (d : X ⟶ X) : CochainComplex C ℤ :=
  (constant X d).extend integerEmbedding

/-- **The original finite support.** For $n\ne0,1$, the integer extension has zero
term in degree $n$.

Source: derived here.
-/
lemma cochain_isZero (X : C) (d : X ⟶ X) (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    IsZero ((cochain X d).X n) := by
  apply (constant X d).isZero_extend_X integerEmbedding n
  intro i
  fin_cases i
  · exact Ne.symm h0
  · exact Ne.symm h1

/-- **The original homology chart.** The homology of the integer extension in vertex
$i$ is canonically the homology of the same two-cell complex at $i$.

Source: derived here.
-/
def cochainHomologyIso (X : C) (d : X ⟶ X) (i : Fin 2)
    [(constant X d).HasHomology i] :
    (cochain X d).homology (i.val : ℤ) ≅ (constant X d).homology i :=
  (constant X d).extendHomologyIso integerEmbedding rfl

end HomologicalComplex.TwoCell
