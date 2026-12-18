/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Kernels of a split disk augmentation

Let `C` be a preadditive category with binary biproducts, let `g : X ⟶ Y`,
and let `Z` be any object. The map from `X ⊞ (Y ⊞ Z)` to `Y` with matrix
`(g, 1, 0)` has an explicit section and an explicit kernel with object `X ⊞ Z`.
Its kernel inclusion has matrix `(x,z) ↦ (x,(-g x,z))`.

The kernel is proved by its universal property. This calculation applies in
each degree of a disk augmentation once its differential and projection have
been supplied. It makes the kernel objects explicit without an assumption that
an epimorphism onto an injective object splits.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- **The split augmentation map.**

**Hypotheses.** In a preadditive category `C` with binary biproducts, take
objects `X,Y,Z` and an arbitrary morphism `g : X ⟶ Y`.

The map \(a_g : X \oplus (Y \oplus Z) \to Y\) has matrix
\((g,1,0)\). The object and morphism universes of `C` are independent.

Source: derived here. -/
def splitDiskAugmentation {X Y : C} (g : X ⟶ Y) (Z : C) :
    X ⊞ (Y ⊞ Z) ⟶ Y :=
  biprod.desc g biprod.fst

/-- **The kernel inclusion of the augmentation.**

**Hypotheses.** In a preadditive category `C` with binary biproducts, take
objects `X,Y,Z` and `g : X ⟶ Y`. Let `a_g` be the augmentation `(g,1,0)`.

The inclusion \(k_g : X \oplus Z \to X \oplus (Y \oplus Z)\)
has matrix \((x,z) \mapsto (x,(-gx,z))\). Its source is the actual
kernel object constructed below.

Source: derived here. -/
def splitDiskAugmentationKernelι {X Y : C} (g : X ⟶ Y) (Z : C) :
    X ⊞ Z ⟶ X ⊞ (Y ⊞ Z) :=
  biprod.lift biprod.fst (biprod.lift (-(biprod.fst ≫ g)) biprod.snd)

/-- **The kernel matrix is killed by the augmentation.**

**Hypotheses.** In a preadditive category `C` with binary biproducts, take
`g : X ⟶ Y` and an object `Z`. For the matrices `k_g` and `a_g` above,
the composite \(a_g \circ k_g : X \oplus Z \to Y\) is zero.

Source: derived here. -/
@[simp]
theorem splitDiskAugmentationKernelι_comp {X Y : C} (g : X ⟶ Y) (Z : C) :
    splitDiskAugmentationKernelι g Z ≫ splitDiskAugmentation g Z = 0 := by
  simp [splitDiskAugmentationKernelι, splitDiskAugmentation]

/-- **The explicit matrix has the kernel universal property.**

**Hypotheses.** Let `C` be preadditive with binary biproducts, let
`g : X ⟶ Y`, and let `Z : C`. Define `a_g=(g,1,0)` and
`k_g(x,z)=(x,(-gx,z))` using the canonical biproduct maps.

The fork \(X \oplus Z \xrightarrow{k_g} X \oplus(Y \oplus Z)\)
is a kernel of \(a_g\). In particular the kernel is constructed, and
is not supplied as an isomorphism hypothesis.

Source: derived here. -/
def splitDiskAugmentationIsKernel {X Y : C} (g : X ⟶ Y) (Z : C) :
    IsLimit (KernelFork.ofι (splitDiskAugmentationKernelι g Z)
      (splitDiskAugmentationKernelι_comp g Z)) := by
  refine Fork.IsLimit.mk _
    (fun s => biprod.lift (s.ι ≫ biprod.fst)
      (s.ι ≫ biprod.snd ≫ biprod.snd)) ?_ ?_
  · intro s
    apply biprod.hom_ext
    · simp [splitDiskAugmentationKernelι, Category.assoc]
    · apply biprod.hom_ext
      · let a : s.pt ⟶ Y :=
          s.ι ≫ (biprod.fst : X ⊞ (Y ⊞ Z) ⟶ X) ≫ g
        let b : s.pt ⟶ Y :=
          s.ι ≫ (biprod.snd : X ⊞ (Y ⊞ Z) ⟶ Y ⊞ Z) ≫ biprod.fst
        have h : a + b = 0 := by
          simpa [a, b, splitDiskAugmentation, Category.assoc] using s.condition
        have he : -a = b := by
          calc
            -a = -a + 0 := (add_zero _).symm
            _ = -a + (a + b) := congrArg (fun t => -a + t) h.symm
            _ = b := by rw [← add_assoc, neg_add_cancel, zero_add]
        simpa [a, b, splitDiskAugmentationKernelι, Category.assoc] using he
      · simp [splitDiskAugmentationKernelι, Category.assoc]
  · intro s m hm
    apply biprod.hom_ext
    · have h := congrArg
        (fun t => t ≫ (biprod.fst : X ⊞ (Y ⊞ Z) ⟶ X)) hm
      simpa [splitDiskAugmentationKernelι, Category.assoc] using h
    · have h := congrArg
        (fun t => t ≫ (biprod.snd : X ⊞ (Y ⊞ Z) ⟶ Y ⊞ Z) ≫ biprod.snd) hm
      simpa [splitDiskAugmentationKernelι, Category.assoc] using h

/-- **The augmentation is split surjective.**

**Hypotheses.** In a preadditive category `C` with binary biproducts, take
`g : X ⟶ Y` and `Z : C`. The augmentation
\(a_g : X \oplus(Y \oplus Z) \to Y\) is an epimorphism.

The proof uses the actual section \(y \mapsto (0,(y,0))\), given by
the two biproduct inclusions. It does not use injectivity of `Y`.

Source: derived here. -/
theorem epi_splitDiskAugmentation {X Y : C} (g : X ⟶ Y) (Z : C) :
    Epi (splitDiskAugmentation g Z) := by
  let s : Y ⟶ X ⊞ (Y ⊞ Z) :=
    (biprod.inl : Y ⟶ Y ⊞ Z) ≫ biprod.inr
  have hs : s ≫ splitDiskAugmentation g Z = 𝟙 Y := by
    simp [s, splitDiskAugmentation, Category.assoc]
  constructor
  intro V a b h
  calc
    a = (𝟙 Y) ≫ a := (Category.id_comp a).symm
    _ = (s ≫ splitDiskAugmentation g Z) ≫ a :=
      congrArg (fun t : Y ⟶ Y => t ≫ a) hs.symm
    _ = s ≫ (splitDiskAugmentation g Z ≫ a) := Category.assoc _ _ _
    _ = s ≫ (splitDiskAugmentation g Z ≫ b) := congrArg (fun t => s ≫ t) h
    _ = (s ≫ splitDiskAugmentation g Z) ≫ b := (Category.assoc _ _ _).symm
    _ = b := by rw [hs, Category.id_comp]

/-- **The canonical section of a disk augmentation.**

**Hypotheses.** Let `C` be preadditive with binary biproducts, take
`g : X ⟶ Y`, and let `Z : C`. The augmentation has matrix `(g,1,0)`.

Its section \(s_g : Y \to X \oplus(Y \oplus Z)\) is the actual
map \(y \mapsto (0,(y,0))\). It uses the two canonical inclusions.

Source: derived here. -/
def splitDiskAugmentationSection {X Y : C} (_g : X ⟶ Y) (Z : C) :
    Y ⟶ X ⊞ (Y ⊞ Z) :=
  (biprod.inl : Y ⟶ Y ⊞ Z) ≫ biprod.inr

/-- **The canonical section recovers the target.**

**Hypotheses.** In a preadditive category `C` with binary biproducts, take
`g : X ⟶ Y` and `Z : C`. Let `a_g=(g,1,0)` and let `s_g` be the canonical
section `y ↦ (0,(y,0))`.

The actual composite \(a_g \circ s_g : Y \to Y\) is
\(\operatorname{id}_Y\), so the splitting can be reused degree by degree.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem splitDiskAugmentationSection_comp {X Y : C} (g : X ⟶ Y) (Z : C) :
    splitDiskAugmentationSection g Z ≫ splitDiskAugmentation g Z = 𝟙 Y := by
  simp [splitDiskAugmentationSection, splitDiskAugmentation, Category.assoc]

end CategoryTheory.Limits
