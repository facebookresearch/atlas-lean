/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import MathlibExt.Algebra.Homology.KInjective.Triangles
public import MathlibExt.CategoryTheory.Limits.Shapes.SplitDiskAugmentationKernel
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import MathlibExt.CategoryTheory.Limits.Shapes.KernelOfSplitBlockMap

/-!
# Contractible path augmentations of cochain models

For a cochain map `g : I ⟶ J`, add the contractible path
`mappingCone (𝟙 (J⟦-1⟧))` to its source. The path projection is the actual
third map of the native cone triangle, followed by shift cancellation. Its
first component has the native negative sign.

The cone map induced by the strict square `(g⟦-1⟧', 𝟙)` combines with the
negative boundary of `mappingCone (g⟦-1⟧')` to give a canonical kernel
candidate. The native third-map equation proves that this candidate is killed
by the augmentation. The original source-model map is retained through the
first biproduct inclusion and its composite is the original comparison.

All complexes are indexed by the integers. The carrier and morphism universes
of the preadditive category are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

section Construction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

private def pathShiftCancel :
    shiftFunctor (CochainComplex C ℤ) (-1 : ℤ) ⋙
      shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ≅ 𝟭 (CochainComplex C ℤ) :=
  shiftFunctorCompIsoId (CochainComplex C ℤ) (-1 : ℤ) (1 : ℤ) (by decide)

/-- **The actual contractible path of the target model.**

**Hypotheses.** Let `C` be a preadditive category with binary biproducts and independent
carrier and morphism universes, and let `J : CochainComplex C ℤ` be arbitrary.

The path is \(P(J)=\operatorname{Cone}(\operatorname{id}_{J[-1]})\).
Its terms identify with \(J^n\oplus J^{n-1}\), with the actual cone
differential. The contracting homotopy is supplied below.

Source: derived here. -/
def injectiveModelPath (J : CochainComplex C ℤ) : CochainComplex C ℤ :=
  mappingCone (𝟙 (J⟦(-1 : ℤ)⟧))

/-- **The canonical contracting homotopy of the path.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and let `J : CochainComplex C ℤ`. Set
\(P(J)=\operatorname{Cone}(\operatorname{id}_{J[-1]})\).

The actual native identity-cone contraction gives
\(\operatorname{id}_{P(J)}\simeq 0\), with no bound on the degrees of `J`.

Source: derived here. -/
def injectiveModelPathContractingHomotopy (J : CochainComplex C ℤ) :
    Homotopy (𝟙 (injectiveModelPath J)) 0 :=
  mappingCone.homotopyToZeroOfId (J⟦(-1 : ℤ)⟧)

/-- **The signed path projection.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and let `J : CochainComplex C ℤ`.
Let \(\epsilon_J:J[-1][1]\cong J\) be the native shift cancellation.

The projection \(p_J:P(J)\to J\) is the actual third cone-triangle map
followed by \(\epsilon_J\). The native third map is negative first; its
sign is retained in this definition.

Source: derived here. -/
def injectiveModelPathProjection (J : CochainComplex C ℤ) :
    injectiveModelPath J ⟶ J :=
  (mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃ ≫
    ((pathShiftCancel (C := C)).app J).hom

private def pathBoundary {I J : CochainComplex C ℤ} (g : I ⟶ J) :
    mappingCone (g⟦(-1 : ℤ)⟧') ⟶ I :=
  (mappingCone.triangle (g⟦(-1 : ℤ)⟧')).mor₃ ≫
    ((pathShiftCancel (C := C)).app I).hom

private def pathConeMap {I J : CochainComplex C ℤ} (g : I ⟶ J) :
    mappingCone (g⟦(-1 : ℤ)⟧') ⟶ injectiveModelPath J :=
  mappingCone.map (g⟦(-1 : ℤ)⟧') (𝟙 (J⟦(-1 : ℤ)⟧))
    (g⟦(-1 : ℤ)⟧') (𝟙 (J⟦(-1 : ℤ)⟧)) (by simp)

/-- **The path augmentation of an actual comparison.**

**Hypotheses.** In a preadditive category `C` with binary biproducts, take integer-indexed cochain
complexes `I,J` and an actual cochain map `g : I ⟶ J`. Let `P(J)` and
`p_J` be the contractible path and signed projection above.

The augmented comparison is
\(f_g=(g,p_J):I\oplus P(J)\to J\). Neither a replacement existence
theorem nor a splitting of `g` is used in the construction.

Source: derived here. -/
def injectiveModelFibration {I J : CochainComplex C ℤ} (g : I ⟶ J) :
    I ⊞ injectiveModelPath J ⟶ J :=
  biprod.desc g (injectiveModelPathProjection J)

/-- **The canonical signed cone map into the augmentation.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and let `g : I ⟶ J` be a cochain map.
Set \(C_g=\operatorname{Cone}(g[-1])\). Let \(b_g:C_g\to I\) be
its third triangle map followed by native shift cancellation, and let
\(m_g:C_g\to P(J)\) be the native cone map of the strict square
\((g[-1],\operatorname{id}_{J[-1]})\).

The candidate \(\kappa_g=(-b_g,m_g):C_g\to I\oplus P(J)\) uses
the negative of the actual boundary. Its composite with `f_g` is zero below.

Source: derived here. -/
def injectiveModelKernelCandidate {I J : CochainComplex C ℤ} (g : I ⟶ J) :
    mappingCone (g⟦(-1 : ℤ)⟧') ⟶ I ⊞ injectiveModelPath J :=
  biprod.lift (-pathBoundary g) (pathConeMap g)

/-- **The candidate is killed by the actual augmented comparison.**

**Hypotheses.** In a preadditive category `C` with binary biproducts, let `g : I ⟶ J` be an actual
cochain map. Define `P(J),p_J,f_g,b_g,m_g,κ_g` as above from the native
cone triangles, strict cone map and shift cancellation.

The equation \(f_g\circ\kappa_g=0:C_g\to J\) follows from the
native third-map identity \(p_J\circ m_g=g\circ b_g\). Both signs
and the original map `g` are retained.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem injectiveModelKernelCandidate_comp {I J : CochainComplex C ℤ}
    (g : I ⟶ J) :
    injectiveModelKernelCandidate g ≫ injectiveModelFibration g = 0 := by
  have hm : pathConeMap g ≫
      (mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃ =
      (mappingCone.triangle (g⟦(-1 : ℤ)⟧')).mor₃ ≫
        (g⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧' := by
    change mappingCone.map (g⟦(-1 : ℤ)⟧') (𝟙 (J⟦(-1 : ℤ)⟧))
        (g⟦(-1 : ℤ)⟧') (𝟙 (J⟦(-1 : ℤ)⟧)) _ ≫ _ = _
    rw [mappingCone.map_eq_mapOfHomotopy]
    exact mappingCone.triangleMapOfHomotopy_comm₃ (Homotopy.ofEq (by simp))
  have hn : (g⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫
      ((pathShiftCancel (C := C)).app J).hom =
      ((pathShiftCancel (C := C)).app I).hom ≫ g :=
    (pathShiftCancel (C := C)).hom.naturality g
  have hp : pathConeMap g ≫ injectiveModelPathProjection J =
      pathBoundary g ≫ g := by
    change pathConeMap g ≫
        ((mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃ ≫
          ((pathShiftCancel (C := C)).app J).hom) = _
    calc
      _ = (pathConeMap g ≫
          (mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃) ≫
          ((pathShiftCancel (C := C)).app J).hom := (Category.assoc _ _ _).symm
      _ = ((mappingCone.triangle (g⟦(-1 : ℤ)⟧')).mor₃ ≫
          (g⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧') ≫
          ((pathShiftCancel (C := C)).app J).hom :=
        congrArg (fun t => t ≫ ((pathShiftCancel (C := C)).app J).hom) hm
      _ = (mappingCone.triangle (g⟦(-1 : ℤ)⟧')).mor₃ ≫
          ((g⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫
            ((pathShiftCancel (C := C)).app J).hom) := Category.assoc _ _ _
      _ = (mappingCone.triangle (g⟦(-1 : ℤ)⟧')).mor₃ ≫
          (((pathShiftCancel (C := C)).app I).hom ≫ g) :=
        congrArg (fun t => (mappingCone.triangle (g⟦(-1 : ℤ)⟧')).mor₃ ≫ t) hn
      _ = pathBoundary g ≫ g := (Category.assoc _ _ _).symm
  have hz : (-pathBoundary g) ≫ g +
      pathConeMap g ≫ injectiveModelPathProjection J = 0 := by
    rw [hp, Preadditive.neg_comp, neg_add_cancel]
  simpa [injectiveModelKernelCandidate, injectiveModelFibration] using hz

/-- **The original source-model map in the augmentation.**

**Hypotheses.** Let `C` be preadditive with binary biproducts, let `K,I,J` be cochain complexes, and
let `u : K ⟶ I` be an actual source-model map. The augmented source is
\(I\oplus P(J)\).

Its source-model map is \(u^+=(u,0):K\to I\oplus P(J)\), using
the first native biproduct inclusion.

Source: derived here. -/
def injectiveModelAugmentedUnit {K I : CochainComplex C ℤ}
    (u : K ⟶ I) (J : CochainComplex C ℤ) :
    K ⟶ I ⊞ injectiveModelPath J :=
  u ≫ biprod.inl

/-- **The augmentation preserves the actual source comparison.**

**Hypotheses.** In a preadditive category `C` with binary biproducts, let `u : K ⟶ I` and
`g : I ⟶ J` be actual cochain maps. Define `u⁺=(u,0)` and `f_g=(g,p_J)`
using the contractible path construction above.

The exact equation \(f_g\circ u^+=g\circ u:K\to J\) holds before
any localization or homotopy quotient is applied.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem injectiveModelAugmentedUnit_comp {K I J : CochainComplex C ℤ}
    (u : K ⟶ I) (g : I ⟶ J) :
    injectiveModelAugmentedUnit u J ≫ injectiveModelFibration g = u ≫ g := by
  simp [injectiveModelAugmentedUnit, injectiveModelFibration, Category.assoc]

/-- **Adding the actual path is a homotopy equivalence.**

**Hypotheses.** Let `C` be preadditive with binary biproducts, and let
`I,J : CochainComplex C ℤ`. Set
\(P(J)=\operatorname{Cone}(\operatorname{id}_{J[-1]})\).

The actual pair
\(I\xrightarrow{\mathrm{inl}}I\oplus P(J)\xrightarrow{\mathrm{fst}}I\)
is a homotopy equivalence. Its second identity homotopy is constructed from
the native contraction of `P(J)` and the biproduct identity.

Source: derived here. -/
def injectiveModelAugmentationHomotopyEquiv (I J : CochainComplex C ℤ) :
    HomotopyEquiv I (I ⊞ injectiveModelPath J) := by
  let E := I ⊞ injectiveModelPath J
  have hz : Homotopy (0 : E ⟶ E)
      ((biprod.snd : E ⟶ injectiveModelPath J) ≫ biprod.inr) := by
    simpa only [Category.comp_id, comp_zero, zero_comp, Category.assoc] using
      (((injectiveModelPathContractingHomotopy J).compLeft
        (biprod.snd : E ⟶ injectiveModelPath J)).compRight
        (biprod.inr : injectiveModelPath J ⟶ E)).symm
  have he : Homotopy ((biprod.fst : E ⟶ I) ≫ biprod.inl) (𝟙 E) := by
    have h := (Homotopy.ofEq (rfl :
      (biprod.fst : E ⟶ I) ≫ biprod.inl =
        (biprod.fst : E ⟶ I) ≫ biprod.inl)).add hz
    simpa only [add_zero, biprod.total] using h
  exact {
    hom := biprod.inl
    inv := biprod.fst
    homotopyHomInvId := Homotopy.ofEq (by simp)
    homotopyInvHomId := he
  }

private def pathFirstTermIso (J : CochainComplex C ℤ) (q : ℤ) :
    (J⟦(-1 : ℤ)⟧).X (q + 1) ≅ J.X q :=
  ((J⟦(-1 : ℤ)⟧).shiftFunctorObjXIso 1 q (q + 1) rfl).symm ≪≫
    (HomologicalComplex.eval C (.up ℤ) q).mapIso
      ((pathShiftCancel (C := C)).app J)

private def pathFirstTermInjection (J : CochainComplex C ℤ) (q : ℤ) :
    J.X q ⟶ (injectiveModelPath J).X q :=
  (pathFirstTermIso J q).inv ≫
    (mappingCone.inl (𝟙 (J⟦(-1 : ℤ)⟧))).v (q + 1) q (by simp [add_assoc])

private theorem pathFirstTermInjection_comp (J : CochainComplex C ℤ) (q : ℤ) :
    pathFirstTermInjection J q ≫ (injectiveModelPathProjection J).f q =
      -(𝟙 (J.X q)) := by
  have h : (mappingCone.inl (𝟙 (J⟦(-1 : ℤ)⟧))).v
      (q + 1) q (by simp [add_assoc]) ≫
      (injectiveModelPathProjection J).f q = -(pathFirstTermIso J q).hom := by
    change (mappingCone.inl (𝟙 (J⟦(-1 : ℤ)⟧))).v
        (q + 1) q (by simp [add_assoc]) ≫
        ((mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃.f q ≫
          ((pathShiftCancel (C := C)).app J).hom.f q) = _
    rw [← Category.assoc, mappingCone.inl_v_triangle_mor₃_f, Preadditive.neg_comp]
    rfl
  dsimp [pathFirstTermInjection]
  rw [Category.assoc, h, Preadditive.comp_neg]
  simp

private theorem pathInr_comp (J : CochainComplex C ℤ) (q : ℤ) :
    (mappingCone.inr (𝟙 (J⟦(-1 : ℤ)⟧))).f q ≫
      (injectiveModelPathProjection J).f q = 0 := by
  change (mappingCone.inr (𝟙 (J⟦(-1 : ℤ)⟧))).f q ≫
      ((mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃.f q ≫
        ((pathShiftCancel (C := C)).app J).hom.f q) = 0
  rw [← Category.assoc, mappingCone.inr_f_triangle_mor₃_f, zero_comp]

private def augmentationTermMap (I J : CochainComplex C ℤ) (q : ℤ) :
    I.X q ⊞ (J.X q ⊞ (J⟦(-1 : ℤ)⟧).X q) ⟶
      (I ⊞ injectiveModelPath J).X q :=
  biprod.desc ((biprod.inl : I ⟶ I ⊞ injectiveModelPath J).f q)
    (biprod.desc (pathFirstTermInjection J q)
        ((mappingCone.inr (𝟙 (J⟦(-1 : ℤ)⟧))).f q) ≫
      (biprod.inr : injectiveModelPath J ⟶ I ⊞ injectiveModelPath J).f q)

private theorem augmentationTermMap_comp {I J : CochainComplex C ℤ}
    (g : I ⟶ J) (q : ℤ) :
    augmentationTermMap I J q ≫ (injectiveModelFibration g).f q =
      -splitDiskAugmentation (-g.f q) ((J⟦(-1 : ℤ)⟧).X q) := by
  have hi : (biprod.inl : I ⟶ I ⊞ injectiveModelPath J).f q ≫
      (injectiveModelFibration g).f q = g.f q := by
    exact congrArg (fun t : I ⟶ J => t.f q)
      (show (biprod.inl : I ⟶ I ⊞ injectiveModelPath J) ≫
        injectiveModelFibration g = g by simp [injectiveModelFibration])
  have hp : (biprod.inr : injectiveModelPath J ⟶ I ⊞ injectiveModelPath J).f q ≫
      (injectiveModelFibration g).f q = (injectiveModelPathProjection J).f q := by
    exact congrArg (fun t : injectiveModelPath J ⟶ J => t.f q)
      (show (biprod.inr : injectiveModelPath J ⟶ I ⊞ injectiveModelPath J) ≫
        injectiveModelFibration g = injectiveModelPathProjection J by
        simp [injectiveModelFibration])
  apply biprod.hom_ext'
  · simp [augmentationTermMap, splitDiskAugmentation, Category.assoc, hi]
  · apply biprod.hom_ext'
    · simp [augmentationTermMap, splitDiskAugmentation, Category.assoc, hp,
        pathFirstTermInjection_comp]
    · simp [augmentationTermMap, splitDiskAugmentation, Category.assoc, hp, pathInr_comp]

/-- **The actual section of every augmented comparison component.**

**Hypotheses.** Let `C` be preadditive with binary biproducts, let
`g : I ⟶ J` be an integer-indexed cochain map, and let `q : ℤ`. Define
\(P(J)=\operatorname{Cone}(\operatorname{id}_{J[-1]})\) and
\(f_g=(g,p_J):I\oplus P(J)\to J\) using the actual negative boundary.

The section \(s_{g,q}:J^q\to(I\oplus P(J))^q\) transports the
canonical split-disk section through the actual shift-cancellation basis.
The outer negative sign compensates for the native negative first projection.

Source: derived here. -/
def injectiveModelFibrationSection {I J : CochainComplex C ℤ}
    (g : I ⟶ J) (q : ℤ) : J.X q ⟶ (I ⊞ injectiveModelPath J).X q :=
  -(splitDiskAugmentationSection (-g.f q) ((J⟦(-1 : ℤ)⟧).X q) ≫
    augmentationTermMap I J q)

/-- **The actual degreewise section recovers the target component.**

**Hypotheses.** Let `C` be preadditive with binary biproducts, let
`g : I ⟶ J` be a cochain map, and let `q : ℤ`. Let `f_g` and `s_{g,q}`
be the path augmentation and actual section constructed above.

The equation \((f_g)^q\circ s_{g,q}=\operatorname{id}_{J^q}\)
holds in `C`. The family consists of degreewise sections; it does not specify
a cochain-map section of `f_g`.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem injectiveModelFibrationSection_comp {I J : CochainComplex C ℤ}
    (g : I ⟶ J) (q : ℤ) :
    injectiveModelFibrationSection g q ≫ (injectiveModelFibration g).f q = 𝟙 (J.X q) := by
  dsimp [injectiveModelFibrationSection]
  rw [Preadditive.neg_comp, Category.assoc, augmentationTermMap_comp, Preadditive.comp_neg]
  simp

/-- **Every augmented comparison is degreewise surjective.**

**Hypotheses.** In a preadditive category `C` with binary biproducts, take an
actual cochain map `g : I ⟶ J`. Let `f_g=(g,p_J)` be its path augmentation.

For every integer degree \(q\), the actual morphism
\((f_g)^q:(I\oplus P(J))^q\to J^q\) is an epimorphism. Its proof
uses the constructed section `s_{g,q}` in `C`.

Source: derived here. -/
theorem injectiveModelFibration_degreewise_epi {I J : CochainComplex C ℤ}
    (g : I ⟶ J) : ∀ q : ℤ, Epi ((injectiveModelFibration g).f q) := by
  intro q
  constructor
  intro V a b h
  simpa only [← Category.assoc, injectiveModelFibrationSection_comp, Category.id_comp] using
    congrArg (fun t => injectiveModelFibrationSection g q ≫ t) h
private def pointBiprodIso {X Y X' Y' : C} (e : X ≅ X') (f : Y ≅ Y') :
    X ⊞ Y ≅ X' ⊞ Y' where
  hom := biprod.map e.hom f.hom
  inv := biprod.map e.inv f.inv
  hom_inv_id := by apply biprod.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by apply biprod.hom_ext <;> simp [Category.assoc]

private def evaluationBiprodIso (I L : CochainComplex C ℤ) (q : ℤ) :
    (I ⊞ L).X q ≅ I.X q ⊞ L.X q := by
  let E := I ⊞ L
  have h₁₁ : (biprod.inl : I ⟶ E).f q ≫ (biprod.fst : E ⟶ I).f q = 𝟙 (I.X q) :=
    congrArg (fun t : I ⟶ I => t.f q)
      (show (biprod.inl : I ⟶ E) ≫ biprod.fst = 𝟙 I by simp)
  have h₁₂ : (biprod.inl : I ⟶ E).f q ≫ (biprod.snd : E ⟶ L).f q = 0 :=
    congrArg (fun t : I ⟶ L => t.f q)
      (show (biprod.inl : I ⟶ E) ≫ biprod.snd = 0 by simp)
  have h₂₁ : (biprod.inr : L ⟶ E).f q ≫ (biprod.fst : E ⟶ I).f q = 0 :=
    congrArg (fun t : L ⟶ I => t.f q)
      (show (biprod.inr : L ⟶ E) ≫ biprod.fst = 0 by simp)
  have h₂₂ : (biprod.inr : L ⟶ E).f q ≫ (biprod.snd : E ⟶ L).f q = 𝟙 (L.X q) :=
    congrArg (fun t : L ⟶ L => t.f q)
      (show (biprod.inr : L ⟶ E) ≫ biprod.snd = 𝟙 L by simp)
  refine {
    hom := biprod.lift ((biprod.fst : E ⟶ I).f q) ((biprod.snd : E ⟶ L).f q)
    inv := biprod.desc ((biprod.inl : I ⟶ E).f q) ((biprod.inr : L ⟶ E).f q)
    hom_inv_id := ?_
    inv_hom_id := ?_
  }
  · rw [biprod.lift_desc]
    exact congrArg (fun t : E ⟶ E => t.f q)
      (show (biprod.fst : E ⟶ I) ≫ biprod.inl +
        (biprod.snd : E ⟶ L) ≫ biprod.inr = 𝟙 E from biprod.total)
  · apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
      simp [Category.assoc, h₁₁, h₁₂, h₂₁, h₂₂]

private def coneTermIso {K L : CochainComplex C ℤ} (φ : K ⟶ L) (q : ℤ) :
    (mappingCone φ).X q ≅ K.X (q + 1) ⊞ L.X q :=
  homotopyCofiber.XIsoBiprod φ q (q + 1) rfl

@[reassoc (attr := simp)]
private theorem coneTermIso_inl {K L : CochainComplex C ℤ} (φ : K ⟶ L) (q : ℤ) :
    biprod.inl ≫ (coneTermIso φ q).inv =
      (mappingCone.inl φ).v (q + 1) q (by simp [add_assoc]) := by
  simpa [coneTermIso, mappingCone.inl] using
    homotopyCofiber.inl_XIsoBiprod_inv φ (q + 1) q rfl

@[reassoc (attr := simp)]
private theorem coneTermIso_inr {K L : CochainComplex C ℤ} (φ : K ⟶ L) (q : ℤ) :
    biprod.inr ≫ (coneTermIso φ q).inv = (mappingCone.inr φ).f q := by
  simpa [coneTermIso, mappingCone.inr] using
    homotopyCofiber.inr_XIsoBiprod_inv φ (q + 1) q rfl

@[reassoc (attr := simp)]
private theorem coneTermIso_inr_hom {K L : CochainComplex C ℤ}
    (φ : K ⟶ L) (q : ℤ) :
    (mappingCone.inr φ).f q ≫ (coneTermIso φ q).hom = biprod.inr := by
  simpa [coneTermIso, mappingCone.inr] using
    homotopyCofiber.inrX_XIsoBiprod_hom φ (q + 1) q rfl

private theorem pathBoundary_inl {I J : CochainComplex C ℤ} (g : I ⟶ J) (q : ℤ) :
    (mappingCone.inl (g⟦(-1 : ℤ)⟧')).v (q + 1) q (by simp [add_assoc]) ≫
      (pathBoundary g).f q = -(pathFirstTermIso I q).hom := by
  change (mappingCone.inl (g⟦(-1 : ℤ)⟧')).v (q + 1) q (by simp [add_assoc]) ≫
      ((mappingCone.triangle (g⟦(-1 : ℤ)⟧')).mor₃.f q ≫
        ((pathShiftCancel (C := C)).app I).hom.f q) = _
  rw [← Category.assoc, mappingCone.inl_v_triangle_mor₃_f, Preadditive.neg_comp]
  rfl

private theorem pathBoundary_inr {I J : CochainComplex C ℤ} (g : I ⟶ J) :
    mappingCone.inr (g⟦(-1 : ℤ)⟧') ≫ pathBoundary g = 0 := by
  dsimp [pathBoundary]
  rw [← Category.assoc, mappingCone.inr_triangleδ, zero_comp]

private theorem pathConeMap_inr {I J : CochainComplex C ℤ} (g : I ⟶ J) :
    mappingCone.inr (g⟦(-1 : ℤ)⟧') ≫ pathConeMap g =
      mappingCone.inr (𝟙 (J⟦(-1 : ℤ)⟧)) := by
  dsimp [pathConeMap]
  rw [mappingCone.map_eq_mapOfHomotopy]
  simpa only [Category.id_comp] using
    mappingCone.triangleMapOfHomotopy_comm₂ (Homotopy.ofEq (by simp))

private def kernelCoordinateTransport {K X Y K' X' : C}
    (f : X ⟶ Y) (k : K ⟶ X) (hk : k ≫ f = 0)
    (h : IsLimit (KernelFork.ofι k hk)) (eK : K' ≅ K) (eX : X' ≅ X) :
    IsLimit (KernelFork.ofι (eK.hom ≫ k ≫ eX.inv)
      (show (eK.hom ≫ k ≫ eX.inv) ≫ (eX.hom ≫ f) = 0 by
        simp [Category.assoc, hk])) := by
  refine Fork.IsLimit.mk _
    (fun s => h.lift (KernelFork.ofι (s.ι ≫ eX.hom)
      (by simpa [Category.assoc] using s.condition)) ≫ eK.inv) ?_ ?_
  · intro s
    simp [Category.assoc, Fork.IsLimit.lift_ι]
  · intro s l hl
    apply (cancel_mono eK.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply Fork.IsLimit.hom_ext h
    rw [Fork.IsLimit.lift_ι]
    simpa [Category.assoc] using congrArg (fun v => v ≫ eX.hom) hl

/-- **The actual cone candidate is a kernel in every degree.**

**Hypotheses.** Let `C` be preadditive with binary biproducts, let
`g : I ⟶ J` be an integer-indexed cochain map, and let `q : ℤ`. Define
\(P(J)=\operatorname{Cone}(\operatorname{id}_{J[-1]})\),
\(f_g=(g,p_J)\), and the actual candidate
\(\kappa_g=(-b_g,m_g):\operatorname{Cone}(g[-1])\to I\oplus P(J)\).

The degreewise fork with inclusion \(\kappa_g^q\) is a kernel of
\(f_g^q\). The proof uses the actual shift and cone coordinate Isos,
keeps the off-diagonal component of `m_g`, and applies the explicit block
kernel universal property. No kernel Isomorphism is supplied as data.

Source: derived here. -/
def injectiveModelKernelCandidate_isKernel_component
    {I J : CochainComplex C ℤ} (g : I ⟶ J) (q : ℤ) :
    IsLimit (KernelFork.ofι ((injectiveModelKernelCandidate g).f q)
      (show (injectiveModelKernelCandidate g).f q ≫
          (injectiveModelFibration g).f q = 0 from
        congrArg (fun v : mappingCone (g⟦(-1 : ℤ)⟧') ⟶ J => v.f q)
          (injectiveModelKernelCandidate_comp g))) := by
  let A := (I⟦(-1 : ℤ)⟧).X (q + 1)
  let B := (J⟦(-1 : ℤ)⟧).X (q + 1)
  let Z := (J⟦(-1 : ℤ)⟧).X q
  let S := coneTermIso (g⟦(-1 : ℤ)⟧') q
  let P := coneTermIso (𝟙 (J⟦(-1 : ℤ)⟧)) q
  let T := evaluationBiprodIso I (injectiveModelPath J) q ≪≫
    pointBiprodIso (Iso.refl (I.X q)) P
  let eA := pathFirstTermIso I q
  let eB := pathFirstTermIso J q
  let m : A ⊞ Z ⟶ B ⊞ Z := S.inv ≫ (pathConeMap g).f q ≫ P.hom
  let k : A ⊞ Z ⟶ I.X q ⊞ (B ⊞ Z) := biprod.lift (biprod.fst ≫ eA.hom) m
  let f : I.X q ⊞ (B ⊞ Z) ⟶ J.X q := biprod.desc (g.f q) (-(biprod.fst ≫ eB.hom))
  have hb : S.inv ≫ (-pathBoundary g).f q = biprod.fst ≫ eA.hom := by
    have hn : (mappingCone.inr (g⟦(-1 : ℤ)⟧')).f q ≫
        (-pathBoundary g).f q = 0 := by
      exact congrArg (fun v : J⟦(-1 : ℤ)⟧ ⟶ I => v.f q)
        (show mappingCone.inr (g⟦(-1 : ℤ)⟧') ≫ (-pathBoundary g) = 0 by
          rw [Preadditive.comp_neg, pathBoundary_inr, neg_zero])
    apply biprod.hom_ext'
    · simp [S, eA, Category.assoc, Preadditive.comp_neg, pathBoundary_inl]
    · simp [S, Category.assoc, hn]
  have hp : P.inv ≫ (injectiveModelPathProjection J).f q =
      -(biprod.fst ≫ eB.hom) := by
    have hc : (mappingCone.inl (𝟙 (J⟦(-1 : ℤ)⟧))).v
        (q + 1) q (by simp [add_assoc]) ≫
        (injectiveModelPathProjection J).f q = -eB.hom := by
      apply (cancel_epi eB.inv).mp
      simpa [eB, pathFirstTermInjection, Category.assoc, Preadditive.comp_neg] using
        pathFirstTermInjection_comp J q
    apply biprod.hom_ext'
    · simpa [P, Category.assoc, Preadditive.comp_neg] using hc
    · simp [P, Category.assoc, Preadditive.comp_neg, pathInr_comp]
  have hm : (biprod.inr : Z ⟶ A ⊞ Z) ≫ m = biprod.inr := by
    have h := congrArg
      (fun v : J⟦(-1 : ℤ)⟧ ⟶ injectiveModelPath J => v.f q) (pathConeMap_inr g)
    calc
      _ = ((mappingCone.inr (g⟦(-1 : ℤ)⟧')).f q ≫ (pathConeMap g).f q) ≫ P.hom := by
        simp [m, S, Category.assoc]
      _ = (mappingCone.inr (𝟙 (J⟦(-1 : ℤ)⟧))).f q ≫ P.hom :=
        congrArg (fun v => v ≫ P.hom) h
      _ = biprod.inr := coneTermIso_inr_hom (𝟙 (J⟦(-1 : ℤ)⟧)) q
  have hi : (biprod.inl : I ⟶ I ⊞ injectiveModelPath J).f q ≫
      (injectiveModelFibration g).f q = g.f q :=
    congrArg (fun v : I ⟶ J => v.f q)
      (show (biprod.inl : I ⟶ I ⊞ injectiveModelPath J) ≫
        injectiveModelFibration g = g by simp [injectiveModelFibration])
  have hr : (biprod.inr : injectiveModelPath J ⟶ I ⊞ injectiveModelPath J).f q ≫
      (injectiveModelFibration g).f q = (injectiveModelPathProjection J).f q :=
    congrArg (fun v : injectiveModelPath J ⟶ J => v.f q)
      (show (biprod.inr : injectiveModelPath J ⟶ I ⊞ injectiveModelPath J) ≫
        injectiveModelFibration g = injectiveModelPathProjection J by
        simp [injectiveModelFibration])
  have hf : T.inv ≫ (injectiveModelFibration g).f q = f := by
    apply biprod.hom_ext'
    · simp [T, evaluationBiprodIso, pointBiprodIso, f, Category.assoc, hi]
    · simp [T, evaluationBiprodIso, pointBiprodIso, f, Category.assoc, hr, hp]
  have hfst : (injectiveModelKernelCandidate g).f q ≫
      (biprod.fst : I ⊞ injectiveModelPath J ⟶ I).f q = (-pathBoundary g).f q :=
    congrArg (fun v : mappingCone (g⟦(-1 : ℤ)⟧') ⟶ I => v.f q)
      (show injectiveModelKernelCandidate g ≫ biprod.fst = -pathBoundary g by
        simp [injectiveModelKernelCandidate])
  have hsnd : (injectiveModelKernelCandidate g).f q ≫
      (biprod.snd : I ⊞ injectiveModelPath J ⟶ injectiveModelPath J).f q =
      (pathConeMap g).f q :=
    congrArg (fun v : mappingCone (g⟦(-1 : ℤ)⟧') ⟶ injectiveModelPath J => v.f q)
      (show injectiveModelKernelCandidate g ≫ biprod.snd = pathConeMap g by
        simp [injectiveModelKernelCandidate])
  have hk : S.inv ≫ (injectiveModelKernelCandidate g).f q ≫ T.hom = k := by
    apply biprod.hom_ext
    · simp [T, evaluationBiprodIso, pointBiprodIso, k, Category.assoc, hfst, hb]
    · simp [T, evaluationBiprodIso, pointBiprodIso, k, m, Category.assoc, hsnd]
  have hcomp : (injectiveModelKernelCandidate g).f q ≫
      (injectiveModelFibration g).f q = 0 :=
    congrArg (fun v : mappingCone (g⟦(-1 : ℤ)⟧') ⟶ J => v.f q)
      (injectiveModelKernelCandidate_comp g)
  have hzero : k ≫ f = 0 := by
    rw [← hk, ← hf]
    simp [Category.assoc, hcomp]
  have hK := kernelOfSplitBlockMap eA eB (g.f q) m hm hzero
  have hk' : (injectiveModelKernelCandidate g).f q = S.hom ≫ k ≫ T.inv := by
    apply (cancel_epi S.inv).mp
    apply (cancel_mono T.hom).mp
    simpa [Category.assoc] using hk
  have hf' : (injectiveModelFibration g).f q = T.hom ≫ f := by
    apply (cancel_epi T.inv).mp
    simpa [Category.assoc] using hf
  simpa only [← hk', ← hf'] using kernelCoordinateTransport f k hzero hK S T
private theorem shiftedTerms_injective (L : CochainComplex C ℤ)
    [∀ q : ℤ, Injective (L.X q)] :
    ∀ q : ℤ, Injective ((L⟦(-1 : ℤ)⟧).X q) := by
  intro q
  exact Injective.of_iso (L.shiftFunctorObjXIso (-1) q (q + (-1)) rfl).symm
    (inferInstance : Injective (L.X (q + (-1))))

/-- **The actual path has injective terms.**

**Hypotheses.** Let `C` be preadditive with binary biproducts, let
`J : CochainComplex C ℤ`, and assume that every term `J.X q` is injective.
The actual path is \(P(J)=\operatorname{Cone}(\operatorname{id}_{J[-1]})\).

For every integer degree \(q\), the object \(P(J)^q\) is injective.
The proof uses its actual binary-biproduct term Iso and the native shift
term Isos; it does not assume injectivity of the constructed path.

Source: derived here. -/
theorem injectiveModelPath_term_injective (J : CochainComplex C ℤ)
    [∀ q : ℤ, Injective (J.X q)] (q : ℤ) :
    Injective ((injectiveModelPath J).X q) := by
  letI : ∀ r : ℤ, Injective ((J⟦(-1 : ℤ)⟧).X r) := shiftedTerms_injective J
  exact Injective.of_iso (coneTermIso (𝟙 (J⟦(-1 : ℤ)⟧)) q).symm inferInstance

/-- **The actual augmented model has injective terms.**

**Hypotheses.** Let `C` be preadditive with binary biproducts, let `I,J`
be integer-indexed cochain complexes, and assume all their terms are injective.
Set \(P(J)=\operatorname{Cone}(\operatorname{id}_{J[-1]})\).

Each actual term \((I\oplus P(J))^q\) is injective. The proof transports
binary-biproduct injectivity through the evaluated biproduct Iso.

Source: derived here. -/
theorem injectiveModelFibration_source_term_injective (I J : CochainComplex C ℤ)
    [∀ q : ℤ, Injective (I.X q)] [∀ q : ℤ, Injective (J.X q)] (q : ℤ) :
    Injective ((I ⊞ injectiveModelPath J).X q) := by
  letI : Injective ((injectiveModelPath J).X q) := injectiveModelPath_term_injective J q
  exact Injective.of_iso (evaluationBiprodIso I (injectiveModelPath J) q).symm inferInstance

end Construction

section KernelIdentification

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [HasLimitsOfShape WalkingParallelPair C]

private theorem kernelCandidate_component_comp {I J : CochainComplex C ℤ}
    (g : I ⟶ J) (q : ℤ) :
    ((injectiveModelKernelCandidate g).f q) ≫ (injectiveModelFibration g).f q = 0 := by
  exact congrArg (fun v : mappingCone (g⟦(-1 : ℤ)⟧') ⟶ J => v.f q)
    (injectiveModelKernelCandidate_comp g)

private def pointCanonicalKernelIso {I J : CochainComplex C ℤ}
    (g : I ⟶ J) (q : ℤ)
    (h : IsLimit (KernelFork.ofι ((injectiveModelKernelCandidate g).f q)
      (kernelCandidate_component_comp g q))) :
    (mappingCone (g⟦(-1 : ℤ)⟧')).X q ≅ kernel ((injectiveModelFibration g).f q) where
  hom := kernel.lift ((injectiveModelFibration g).f q)
    ((injectiveModelKernelCandidate g).f q) (kernelCandidate_component_comp g q)
  inv := h.lift (KernelFork.ofι (kernel.ι ((injectiveModelFibration g).f q))
    (kernel.condition ((injectiveModelFibration g).f q)))
  hom_inv_id := by
    apply Fork.IsLimit.hom_ext h
    simp [Category.assoc, Fork.IsLimit.lift_ι, kernel.lift_ι]
  inv_hom_id := by
    apply kernel.hom_ext
    simp [Category.assoc, Fork.IsLimit.lift_ι, kernel.lift_ι]

private def canonicalKernelIsoOfComputedPointKernels
    {I J : CochainComplex C ℤ} (g : I ⟶ J)
    (hpoint : ∀ q : ℤ, IsLimit (KernelFork.ofι ((injectiveModelKernelCandidate g).f q)
      (kernelCandidate_component_comp g q))) :
    kernel (injectiveModelFibration g) ≅ mappingCone (g⟦(-1 : ℤ)⟧') := by
  let l : mappingCone (g⟦(-1 : ℤ)⟧') ⟶ kernel (injectiveModelFibration g) :=
    kernel.lift (injectiveModelFibration g) (injectiveModelKernelCandidate g)
      (injectiveModelKernelCandidate_comp g)
  letI : ∀ q : ℤ, IsIso (l.f q) := by
    intro q
    let V := HomologicalComplex.eval C (.up ℤ) q
    let e₀ := pointCanonicalKernelIso g q (hpoint q)
    let ψ := PreservesKernel.iso V (injectiveModelFibration g)
    let e : (mappingCone (g⟦(-1 : ℤ)⟧')).X q ≅
        (kernel (injectiveModelFibration g)).X q := e₀ ≪≫ ψ.symm
    have he : e.hom ≫ (kernel.ι (injectiveModelFibration g)).f q =
        ((injectiveModelKernelCandidate g).f q) := by
      change (e₀.hom ≫ ψ.inv) ≫ V.map (kernel.ι (injectiveModelFibration g)) = _
      rw [Category.assoc, PreservesKernel.iso_inv_ι]
      exact kernel.lift_ι ((injectiveModelFibration g).f q)
        ((injectiveModelKernelCandidate g).f q) (kernelCandidate_component_comp g q)
    have hl : l.f q ≫ (kernel.ι (injectiveModelFibration g)).f q =
        ((injectiveModelKernelCandidate g).f q) := by
      exact congrArg
        (fun v : mappingCone (g⟦(-1 : ℤ)⟧') ⟶ I ⊞ injectiveModelPath J => v.f q)
        (kernel.lift_ι (injectiveModelFibration g) (injectiveModelKernelCandidate g)
          (injectiveModelKernelCandidate_comp g))
    have hEq : e.hom = l.f q := by
      apply (cancel_mono ψ.hom).mp
      apply (cancel_mono (kernel.ι (V.map (injectiveModelFibration g)))).mp
      simp only [ψ, Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι]
      exact he.trans hl.symm
    rw [← hEq]
    infer_instance
  letI : IsIso l := HomologicalComplex.isIso_of_components l
  exact (asIso l).symm

/-- **The actual canonical kernel is the shifted comparison cone.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and limits of
parallel-pair diagrams, and let `g : I ⟶ J` be an actual
integer-indexed cochain map. Define the contractible path `P(J)`, the
augmentation \(f_g=(g,p_J)\), and its actual signed cone candidate `κ_g`.

The computed degreewise kernel, native evaluation preserving kernels, and
the native component-Iso criterion construct the Isomorphism
\(\ker(f_g)\cong\operatorname{Cone}(g)[-1]\). Its construction uses
the original candidate map and kernel lift, with no kernel-Iso input.

Source: derived here. -/
def injectiveModelFibrationKernelIso {I J : CochainComplex C ℤ} (g : I ⟶ J) :
    kernel (injectiveModelFibration g) ≅ (mappingCone g)⟦(-1 : ℤ)⟧ :=
  canonicalKernelIsoOfComputedPointKernels g
      (fun q => injectiveModelKernelCandidate_isKernel_component g q) ≪≫
    (mappingCone.shiftIso g (-1)).symm

/-- **The actual canonical kernel has injective terms.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and limits of
parallel-pair diagrams, let `g : I ⟶ J` be a cochain map,
and assume all terms of `I` and `J` are injective. Define the actual path
augmentation \(f_g=(g,p_J)\).

For every integer degree \(q\), the actual object \(\ker(f_g)^q\)
is injective. The proof uses the constructed canonical kernel Iso and the
binary-biproduct terms of the actual shifted comparison cone.

Source: derived here. -/
theorem injectiveModelFibration_kernel_term_injective {I J : CochainComplex C ℤ}
    (g : I ⟶ J) [∀ q : ℤ, Injective (I.X q)] [∀ q : ℤ, Injective (J.X q)] (q : ℤ) :
    Injective ((kernel (injectiveModelFibration g)).X q) := by
  letI : ∀ r : ℤ, Injective ((I⟦(-1 : ℤ)⟧).X r) := shiftedTerms_injective I
  letI : ∀ r : ℤ, Injective ((J⟦(-1 : ℤ)⟧).X r) := shiftedTerms_injective J
  have hc : Injective ((mappingCone (g⟦(-1 : ℤ)⟧')).X q) :=
    Injective.of_iso (coneTermIso (g⟦(-1 : ℤ)⟧') q).symm inferInstance
  exact Injective.of_iso
    ((HomologicalComplex.eval C (.up ℤ) q).mapIso
      (canonicalKernelIsoOfComputedPointKernels g
        (fun r => injectiveModelKernelCandidate_isKernel_component g r)).symm) hc

end KernelIdentification

section AbelianConsequences

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem augmentationInl_quasiIso (I J : CochainComplex C ℤ) :
    QuasiIso (biprod.inl : I ⟶ I ⊞ injectiveModelPath J) := by
  let e := injectiveModelAugmentationHomotopyEquiv I J
  apply (mem_quasiIso_iff _).mp
  exact (homotopyEquivalences_le_quasiIso C (.up ℤ)) _ ⟨e, rfl⟩

/-- **The actual augmented source map preserves quasi-isomorphisms.**

**Hypotheses.** Let `C` be abelian, let `K,I,J` be integer-indexed cochain
complexes, and let `u : K ⟶ I` be a quasi-isomorphism. Define
\(P(J)=\operatorname{Cone}(\operatorname{id}_{J[-1]})\) and
\(u^+=(u,0):K\to I\oplus P(J)\).

The actual map \(u^+\) is a quasi-isomorphism. Its proof uses the
constructed homotopy equivalence of the first biproduct inclusion.

Source: derived here. -/
theorem injectiveModelAugmentedUnit_quasiIso {K I : CochainComplex C ℤ}
    (u : K ⟶ I) [QuasiIso u] (J : CochainComplex C ℤ) :
    QuasiIso (injectiveModelAugmentedUnit u J) := by
  letI : QuasiIso (biprod.inl : I ⟶ I ⊞ injectiveModelPath J) :=
    augmentationInl_quasiIso I J
  change QuasiIso (u ≫ (biprod.inl : I ⟶ I ⊞ injectiveModelPath J))
  infer_instance

/-- **The augmented model remains K-injective.**

**Hypotheses.** Let `C` be abelian, let `I,J : CochainComplex C ℤ`, and
assume that the chosen source model `I` is K-injective. The target model `J`
is arbitrary. Set \(P(J)=\operatorname{Cone}(\operatorname{id}_{J[-1]})\).

The actual augmented model \(I\oplus P(J)\) is K-injective, by the
constructed homotopy equivalence with `I`. No product-exactness hypothesis is
used in this conclusion.

Source: derived here. -/
theorem injectiveModelFibration_source_isKInjective
    (I J : CochainComplex C ℤ) [I.IsKInjective] :
    (I ⊞ injectiveModelPath J).IsKInjective :=
  (injectiveModelAugmentationHomotopyEquiv I J).isKInjective

/-- **The actual comparison kernel is K-injective.**

**Hypotheses.** Let `C` be abelian, let `I,J : CochainComplex C ℤ` be
K-injective, and let `g : I ⟶ J` be an arbitrary actual cochain map.
Define \(f_g=(g,p_J):I\oplus P(J)\to J\) from the contractible path.

The actual canonical object \(\ker(f_g)\) is K-injective. This follows
from the constructed kernel Iso, native cone closure and native shift closure.
No product-exactness or splitting of `g` is assumed.

Source: derived here. -/
theorem injectiveModelFibration_kernel_isKInjective {I J : CochainComplex C ℤ}
    (g : I ⟶ J) [I.IsKInjective] [J.IsKInjective] :
    (kernel (injectiveModelFibration g)).IsKInjective := by
  letI : (mappingCone g).IsKInjective := isKInjective_mappingCone g
  exact isKInjective_of_iso (injectiveModelFibrationKernelIso g).symm

end AbelianConsequences

end CochainComplex
