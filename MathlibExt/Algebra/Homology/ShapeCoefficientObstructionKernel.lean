/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.ShapeCoefficientAdditiveEquivalence
public import MathlibExt.Algebra.Homology.ShapeCoefficientUniversality
public import Mathlib.Tactic.Abel

/-!
# The intrinsic kernel of coefficient extraction

For an arbitrary complex shape, coefficient extraction and the actual additive
family map split the group of transformations between mapped-complex functors.
The complementary summand consists of transformations with zero extracted
coefficients. Self-loops can make this summand nonzero.

A surjective, edge-preserving change of vertices detects vanishing coefficients.
No reconstruction of every transformation from its coefficients is assumed.
-/

@[expose] public noncomputable section

open HomologicalComplex

namespace CategoryTheory.NatTrans

universe uC vC uD vD uι uκ

variable {C : Type uC} {D : Type uD}
  [Category.{vC} C] [Category.{vD} D]
  [HasZeroMorphisms C] [Preadditive D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  {ι : Type uι}

/-- Actual coefficient extraction as an additive homomorphism.

Let C have zero morphisms, let D be preadditive, and let F,G : C ⥤ D preserve
zero morphisms. For any shape c on ι, write A_c for the subgroup of families
a : ι → (F ⟶ G) satisfying a_i = a_j whenever c.Rel i j. Then
E_c : (F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) →+ A_c
sends θ to the family i ↦ shapeCoefficient c θ i.

Hypotheses: only the displayed category, zero-morphism and additive structures.
Source: derived here from the actual constant-complex tests and edge agreement.
-/
def shapeCoefficientExtractionAddMonoidHom (c : ComplexShape ι) :
    (F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) →+
      ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c) where
  toFun θ := ⟨fun i => shapeCoefficient c θ i,
    fun i j hij => shapeCoefficient_eq_of_edge c θ hij⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    apply NatTrans.ext
    funext X
    rfl
  map_add' θ ψ := by
    apply Subtype.ext
    funext i
    apply NatTrans.ext
    funext X
    rfl

/-- Extraction is a left inverse to the actual additive family map.

In the preceding context, let R_c : A_c →+ (H_F^c ⟶ H_G^c) be
compatibleShapeCoefficientAddMonoidHom c, with H_F^c = F.mapHomologicalComplex c.
For each actual compatible family a : A_c, the typed identity is E_c(R_c(a)) = a.

Hypotheses: the same structures; c may have self-loops or disconnected vertices.
Source: the component reader of mapHomologicalComplexFamily.
-/
@[simp]
theorem shapeCoefficientExtraction_family (c : ComplexShape ι)
    (a : ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c)) :
    shapeCoefficientExtractionAddMonoidHom c
        (compatibleShapeCoefficientAddMonoidHom c a) = a := by
  apply Subtype.ext
  funext i
  exact shapeCoefficient_mapHomologicalComplexFamily c a.val a.property i

/-- The intrinsic subgroup of transformations with zero extracted coefficients.

For C,D,F,G,c as above, K_c is the subgroup of H_F^c ⟶ H_G^c defined by
θ ∈ K_c iff E_c(θ) = 0. Thus its membership refers to actual constant-complex
coefficient tests, without any supplied comparison isomorphism.

Hypotheses: the displayed weak source context and preadditive target.
Source: the kernel calculation for the constructed extraction homomorphism.
-/
def shapeCoefficientObstructionSubgroup (c : ComplexShape ι) :
    AddSubgroup (F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) where
  carrier := {θ | shapeCoefficientExtractionAddMonoidHom c θ = 0}
  zero_mem' := (shapeCoefficientExtractionAddMonoidHom c).map_zero
  add_mem' := by
    intro θ ψ hθ hψ
    change shapeCoefficientExtractionAddMonoidHom c (θ + ψ) = 0
    rw [map_add, hθ, hψ, add_zero]
  neg_mem' := by
    intro θ hθ
    change shapeCoefficientExtractionAddMonoidHom c (-θ) = 0
    rw [map_neg, hθ, neg_zero]

/-- Membership is exactly the vanishing of every actual extracted coefficient.

With θ : H_F^c ⟶ H_G^c in the stated C,D,F,G,c context, the result is
θ ∈ K_c ↔ ∀ i : ι, shapeCoefficient c θ i = 0 : F ⟶ G.

Hypotheses: no shape-connectivity or self-loop exclusion.
Source: equality of the underlying compatible coefficient families.
-/
theorem shapeCoefficientObstruction_mem_iff (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) :
    θ ∈ shapeCoefficientObstructionSubgroup c ↔
      ∀ i : ι, shapeCoefficient c θ i = 0 := by
  change shapeCoefficientExtractionAddMonoidHom c θ = 0 ↔ _
  constructor
  · intro h i
    exact congrArg
      (fun a : ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c) =>
        (a : ι → (F ⟶ G)) i) h
  · intro h
    apply Subtype.ext
    funext i
    exact h i

/-- The intrinsic kernel also equals the zero locus of the actual projection.

For θ : H_F^c ⟶ H_G^c, let π_c(θ) = shapeCoefficientProjection c θ.
Then θ ∈ K_c ↔ π_c(θ) = 0. The implication back to coefficient vanishing
uses the earned identity E_c R_c = id, rather than a reconstruction assumption.

Hypotheses: C,D,F,G,c as above, with arbitrary c.
Source: the actual coefficient extraction and family-map splitting.
-/
theorem shapeCoefficientObstruction_projection_iff (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) :
    θ ∈ shapeCoefficientObstructionSubgroup c ↔
      shapeCoefficientProjection c θ = 0 := by
  constructor
  · intro h
    change compatibleShapeCoefficientAddMonoidHom c
      (shapeCoefficientExtractionAddMonoidHom c θ) = 0
    change shapeCoefficientExtractionAddMonoidHom c θ = 0 at h
    rw [h, map_zero]
  · intro h
    change shapeCoefficientExtractionAddMonoidHom c θ = 0
    have hE := congrArg (shapeCoefficientExtractionAddMonoidHom c) h
    change shapeCoefficientExtractionAddMonoidHom c
        (compatibleShapeCoefficientAddMonoidHom c
          (shapeCoefficientExtractionAddMonoidHom c θ)) =
      shapeCoefficientExtractionAddMonoidHom c 0 at hE
    rw [shapeCoefficientExtraction_family, map_zero] at hE
    exact hE

/-- The actual remainder θ − π_c(θ) belongs to the intrinsic obstruction kernel.

For θ : H_F^c ⟶ H_G^c in the preceding context, this constructs an element
κ_c(θ) : K_c whose underlying transformation is θ − shapeCoefficientProjection c θ.
Its vanishing coefficients follow from E_c R_c = id.

Hypotheses: arbitrary c; no expected decomposition or output isomorphism.
Source: derived here from the constructed additive extraction homomorphism.
-/
def shapeCoefficientRemainder (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) :
    ↥(shapeCoefficientObstructionSubgroup (F := F) (G := G) c) :=
  ⟨θ - shapeCoefficientProjection c θ, by
    change shapeCoefficientExtractionAddMonoidHom c
      (θ - compatibleShapeCoefficientAddMonoidHom c
        (shapeCoefficientExtractionAddMonoidHom c θ)) = 0
    rw [map_sub, shapeCoefficientExtraction_family, sub_self]⟩

/-- The actual additive decomposition into coefficients and their obstruction.

For C,D,F,G and arbitrary c as above, the constructed additive equivalence is
(H_F^c ⟶ H_G^c) ≃+ A_c × K_c. Its forward map is θ ↦ (E_c(θ), κ_c(θ));
its inverse sends (a,k) to R_c(a) + k.val. In particular, the second summand
retains precisely the information killed by the coefficient tests.

Hypotheses: no self-loop exclusion, connectedness, fullness or desired equivalence.
Source: the earned left inverse E_c R_c = id and the explicit remainder.
-/
def shapeCoefficientObstructionDecomposition (c : ComplexShape ι) :
    (F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) ≃+
      ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c) ×
        ↥(shapeCoefficientObstructionSubgroup (F := F) (G := G) c) := by
  let E := shapeCoefficientExtractionAddMonoidHom (F := F) (G := G) c
  let R := compatibleShapeCoefficientAddMonoidHom (F := F) (G := G) c
  exact {
    toEquiv := {
      toFun := fun θ => (E θ, shapeCoefficientRemainder c θ)
      invFun := fun z => R z.1 + z.2.val
      left_inv := by
        intro θ
        change R (E θ) + (θ - R (E θ)) = θ
        abel
      right_inv := by
        rintro ⟨a, k⟩
        have hk : E k.val = 0 := k.property
        have hE : E (R a + k.val) = a := by
          rw [map_add, shapeCoefficientExtraction_family, hk, add_zero]
        apply Prod.ext
        · exact hE
        · apply Subtype.ext
          change (R a + k.val) - R (E (R a + k.val)) = k.val
          rw [hE]
          abel }
    map_add' := by
      intro θ ψ
      apply Prod.ext
      · exact E.map_add θ ψ
      · apply Subtype.ext
        change (θ + ψ) - R (E (θ + ψ)) =
          (θ - R (E θ)) + (ψ - R (E ψ))
        rw [map_add, map_add]
        abel }

/-- Forward computation for the constructed additive decomposition.

With θ : H_F^c ⟶ H_G^c and A_c,K_c as above, the exact typed pair is
shapeCoefficientObstructionDecomposition c θ = (E_c(θ), κ_c(θ)) : A_c × K_c.

Hypotheses: the preceding arbitrary-shape additive context.
Source: the explicit forward map of the constructed equivalence.
-/
theorem shapeCoefficientObstructionDecomposition_apply (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) :
    shapeCoefficientObstructionDecomposition c θ =
      (shapeCoefficientExtractionAddMonoidHom c θ, shapeCoefficientRemainder c θ) :=
  rfl

/-- Inverse computation preserves the actual compatible family and remainder.

For a : A_c and k : K_c, the typed inverse formula is
(shapeCoefficientObstructionDecomposition c).symm (a,k) = R_c(a) + k.val
as a transformation H_F^c ⟶ H_G^c.

Hypotheses: the same arbitrary-shape additive context.
Source: the explicit inverse map of the constructed equivalence.
-/
theorem shapeCoefficientObstructionDecomposition_symm_apply (c : ComplexShape ι)
    (a : ↥(compatibleShapeCoefficientSubgroup (F := F) (G := G) c))
    (k : ↥(shapeCoefficientObstructionSubgroup (F := F) (G := G) c)) :
    (shapeCoefficientObstructionDecomposition c).symm (a, k) =
      compatibleShapeCoefficientAddMonoidHom c a + k.val :=
  rfl

variable {κ : Type uκ}

/-- A local change of vertices detects exactly the coefficients in its image.

Let c on ι and c' on κ be arbitrary shapes, and let f : ι → κ actually preserve
edges. For θ : H_F^{c'} ⟶ H_G^{c'}, its coefficient pullback belongs to K_c iff
shapeCoefficient c' θ (f i) = 0 for every i : ι. This tests the image of f only.

Hypotheses: actual edge preservation hf; no surjectivity or reconstruction premise.
Source: the original family-map reader for pullbackShapeCoefficient.
-/
theorem shapeCoefficientObstruction_pullback_iff
    (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') :
    pullbackShapeCoefficient c c' f hf θ ∈ shapeCoefficientObstructionSubgroup c ↔
      ∀ i : ι, shapeCoefficient c' θ (f i) = 0 := by
  have hcomp (i : ι) :
      shapeCoefficient c (pullbackShapeCoefficient c c' f hf θ) i =
        shapeCoefficient c' θ (f i) := by
    exact shapeCoefficient_mapHomologicalComplexFamily c _ _ i
  rw [shapeCoefficientObstruction_mem_iff]
  constructor
  · intro h i
    exact (hcomp i).symm.trans (h i)
  · intro h i
    exact (hcomp i).trans (h i)

/-- Surjective vertex change detects vanishing of the entire coefficient family.

In the same C,D,F,G,c,c',f context, assume the actual function f : ι → κ is
surjective as well as edge preserving. Then the typed equivalence is
pullbackShapeCoefficient c c' f hf θ ∈ K_c ↔ θ ∈ K_{c'}.

Hypotheses: actual surjectivity hs; no equivalence or fullness of a shape-change functor.
Source: the local image criterion and a supplied preimage for every vertex.
-/
theorem shapeCoefficientObstruction_pullback_iff_of_surjective
    (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (hs : Function.Surjective f)
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') :
    pullbackShapeCoefficient c c' f hf θ ∈ shapeCoefficientObstructionSubgroup c ↔
      θ ∈ shapeCoefficientObstructionSubgroup c' := by
  rw [shapeCoefficientObstruction_pullback_iff, shapeCoefficientObstruction_mem_iff]
  constructor
  · intro h j
    rcases hs j with ⟨i, rfl⟩
    exact h i
  · intro h i
    exact h (f i)

/-- The actual nilpotent integer-loop differential lies in the obstruction subgroup.

Take C = D = ModuleCat.{0} ℤ, F = G = 𝟭 C, and the singleton Unit loop shape.
The differential transformation has zero coefficients on every constant-complex test,
so this constructs k_loop : K_loop. On the actual module ℤ × ℤ, the witness
complex has differential N(x,y) = (y,0), with N² = 0.

Hypotheses: the concrete displayed module category and loop shape only.
Source: the original loop differential and its actual constant-complex components.
-/
def integerLoopCoefficientObstruction :
    ↥(shapeCoefficientObstructionSubgroup
      (F := 𝟭 (ModuleCat.{0} ℤ)) (G := 𝟭 (ModuleCat.{0} ℤ))
      ComplexShape.singletonLoopCoefficientShape) :=
  ⟨loopDifferentialCoefficient (C := ModuleCat.{0} ℤ), by
    change shapeCoefficientExtractionAddMonoidHom
      ComplexShape.singletonLoopCoefficientShape
      (loopDifferentialCoefficient (C := ModuleCat.{0} ℤ)) = 0
    apply Subtype.ext
    funext i
    apply NatTrans.ext
    funext M
    rfl⟩

/-- The obstruction summand is genuinely nonzero for the singleton integer loop.

In the preceding concrete ModuleCat.{0} ℤ identity-reader context, the typed result
is integerLoopCoefficientObstruction ≠ 0 : K_loop. Its underlying differential
sends (0,1) to (1,0), so the additive decomposition cannot discard this summand.

Hypotheses: the actual nilpotent-loop complex, with no expected nonzero coefficient.
Source: loopDifferentialCoefficient_integer_ne_zero and the explicit kernel element.
-/
theorem integerLoopCoefficientObstruction_ne_zero :
    integerLoopCoefficientObstruction ≠ 0 := by
  intro h
  apply loopDifferentialCoefficient_integer_ne_zero
  exact congrArg Subtype.val h

end CategoryTheory.NatTrans
