/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.DerivedGroundCoefficients
public import MathlibExt.Algebra.Homology.MixedComplex.OfBoundaryHomotopy
public import MathlibExt.Algebra.Homology.ResolvedCoefficientComplexComparison
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.ConnesBoundary
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.UnitalComparison
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricNormalizationNaturality
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricNormalizationHomotopy
public import MathlibExt.Algebra.Homology.Hochschild.AdjacentBarResolution

/-!
# Regular Connes models with resolved ground coefficients

The regular algebra complex carries the existing Connes boundary. Unital algebra
maps are mixed-complex maps, so arbitrary ground coefficient maps act on its
actual resolved SBI sequence. Ground projectivity of the algebra earns flatness
of its word modules and finite Connes diagonals. The coefficients need not be flat.

For commutative algebras, the existing normalization homotopy identifies resolved
ordinary homology with the normalized model. The inclusion and boundary maps are
transported through this computed comparison. This does not define a Connes
operator for an arbitrary coefficient bimodule.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

namespace MixedComplex

/-- Projective underlying terms give projective terms in every finite Connes
 diagonal, by the existing characterized cells and native projective lifting. -/
theorem connesTotal_term_projective {C : Type u} [Category.{v} C] [Abelian C]
    (K : MixedComplex C) [∀ n, Projective (K.underlying.X n)] (n : ℕ) :
    Projective (K.connesTotal.X n) := by
  let B := K.connesBicomplex
  letI (p q : ℕ) : Projective ((B.X p).X q) := by
    by_cases h : p ≤ q
    · exact Projective.of_iso (K.connesDoubleData.objIso p q h).symm inferInstance
    · exact (K.connesDoubleData.isZero p q (by omega)).projective
  let J := (ComplexShape.π (.down ℕ) (.down ℕ) (.down ℕ)) ⁻¹' {n}
  let X (j : J) := (B.X j.val.1).X j.val.2
  change Projective (∐ X)
  refine ⟨?_⟩
  intro Z Y f e he
  refine ⟨Sigma.desc (fun j => Projective.factorThru (Sigma.ι X j ≫ f) e), ?_⟩
  apply Sigma.hom_ext
  intro j
  rw [Sigma.ι_desc_assoc, Projective.factorThru_comp]

end MixedComplex

namespace ModuleCat.Algebra.Hochschild.GroundCyclic

open MixedComplex
open ModuleCat

variable (k : Type u) [CommRing k]
  (A : Type (max u v)) [CommRing A] [Algebra k A]

attribute [local instance] Module.oppositeOfCommutingAction
  Module.oppositeOfCommutingAction_actionsComm Module.oppositeOfCommutingAction_smulComm
  Module.oppositeOfCommutingAction_isScalarTower

/-- The actual regular Hochschild complex and its existing Connes boundary. -/
def regularMixed : MixedComplex (ModuleCat.{max u v} k) :=
  MixedComplex.ofBoundaryHomotopy (NonUnital.bComplex k A)
    (NonUnital.connesBoundaryHomotopy k A) (by
      intro n
      simpa only [NonUnital.connesBoundaryHomotopy_hom] using
        NonUnital.connesBoundary_square k A n)

@[simp]
theorem regularMixed_B (n : ℕ) :
    (regularMixed k A).B n = NonUnital.connesBoundary k A n :=
  NonUnital.connesBoundaryHomotopy_hom k A n

/-- The regular nonunital-coordinate complex agrees with the symmetric unital
Hochschild complex. Both coordinate maps are literally identity maps. -/
def regularHochschildIso :
    (regularMixed k A).underlying ≅ Symmetric.chainComplex k A A :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    change j + 1 = i at hij
    subst i
    rw [Category.id_comp, Category.comp_id, NonUnital.bComplex_d,
      ChainComplex.of_d, boundary_eq_sum]
    apply Finset.sum_congr rfl
    intro t ht
    congr 1
    have hl : NonUnitalAlgHom.lmul k A =
        (Algebra.lsmul k k A (A := A)).toNonUnitalAlgHom := by ext a m; rfl
    have hr : NonUnital.regularRight (k := k) (A := A) =
        (Algebra.lsmul k k A (A := Aᵐᵒᵖ)).toNonUnitalAlgHom := by
      ext a m
      change m * a.unop = a.unop * m
      exact mul_comm _ _
    dsimp only [NonUnital.regularFace]
    rw [hl, hr]
    exact NonUnital.face_eq_unital (k := k) (B := A) (M := A) j t)

@[simp]
theorem regularHochschildIso_hom_f (n : ℕ) :
    (regularHochschildIso k A).hom.f n = 𝟙 _ := rfl

@[simp]
theorem regularHochschildIso_inv_f (n : ℕ) :
    (regularHochschildIso k A).inv.f n = 𝟙 _ := rfl

/-- The normalization comparison is the native raw-coordinate isomorphism
 followed by the existing symmetric normalization homotopy equivalence. -/
def regularNormalizationEquiv :
    HomotopyEquiv (regularMixed k A).underlying (Symmetric.normalizedChainComplex k A A) :=
  (HomotopyEquiv.ofIso (regularHochschildIso k A)).trans
    (Symmetric.normalizationHomotopyEquiv k A A)

variable {A} {B : Type (max u v)} [CommRing B] [Algebra k B]

/-- A unital algebra map acts through the canonical symmetric coefficient map
and preserves the actual Connes boundary. -/
def regularMap (g : A →ₐ[k] B) : regularMixed k A ⟶ regularMixed k B where
  underlying := (regularHochschildIso k A).hom ≫
    Symmetric.coefficientChainMap.{u, max u v, max u v, v} g g.toLinearMap
      (fun a m => g.map_mul a m) ≫ (regularHochschildIso k B).inv
  comm_B' n := by
    apply ModuleCat.hom_ext
    simp only [HomologicalComplex.comp_f, regularHochschildIso_hom_f,
      regularHochschildIso_inv_f, Category.id_comp, Category.comp_id,
      Symmetric.coefficientChainMap_f, ModuleCat.hom_ofHom, ModuleCat.hom_comp,
      regularMixed_B]
    exact (NonUnital.connesBoundary_naturality g.toNonUnitalAlgHom g.map_one n).symm

/-- The algebra map changes every factor of the actual regular tensor word. -/
theorem regularMap_f_tprod (g : A →ₐ[k] B) (n : ℕ) (a : A) (x : Fin n → A) :
    ((regularMap k g).underlying.f n).hom (a ⊗ₜ[k] PiTensorProduct.tprod k x) =
      g a ⊗ₜ[k] PiTensorProduct.tprod k (fun i => g (x i)) := by
  simp only [regularMap, HomologicalComplex.comp_f, regularHochschildIso_hom_f,
    regularHochschildIso_inv_f, Category.id_comp, Category.comp_id,
    Symmetric.coefficientChainMap_f, ModuleCat.hom_ofHom]
  exact linearMap_tprod g.toNonUnitalAlgHom g.toLinearMap n a x

/-- The normalized algebra map is the public normalized coefficient map of
 the same actual regular coefficient transformation. -/
def regularNormalizedMap (g : A →ₐ[k] B) :
    Symmetric.normalizedChainComplex k A A ⟶ Symmetric.normalizedChainComplex k B B :=
  Symmetric.normalizedCoefficientMap.{u, max u v, max u v, v} g g.toLinearMap
    (fun a m => g.map_mul a m)

/-- The actual algebra map preserves the normalization projection strictly. -/
@[reassoc]
theorem regularNormalization_naturality (g : A →ₐ[k] B) :
    (regularMap k g).underlying ≫ (regularNormalizationEquiv k B).hom =
      (regularNormalizationEquiv k A).hom ≫ regularNormalizedMap k g := by
  dsimp only [regularMap, regularNormalizationEquiv, HomotopyEquiv.trans,
    HomotopyEquiv.ofIso, Symmetric.normalizationHomotopyEquiv_hom]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← Symmetric.normalizationProjection_coefficientMap]
  rfl

/-- Resolve any ground coefficient in the normalized regular complex. -/
def normalizedModel (M : ModuleCat.{max u w} k) :
    ChainComplex (ModuleCat.{max u v w} k) ℕ :=
  ResolvedCoefficientTensor.model k (Symmetric.normalizedChainComplex k A A) M

/-- Normalization computes the same resolved ordinary homology, without
 flatness assumptions on the algebra or coefficient module. -/
def normalizedHomologyIso (M : ModuleCat.{max u w} k) (n : ℕ) :
    (DerivedGroundCoefficients.ordinaryModel k (regularMixed k A) M).homology n ≅
      (normalizedModel k M).homology n :=
  ResolvedCoefficientTensor.complexHomologyIso k (regularNormalizationEquiv k A) M n

/-- The normalized base-change map uses the actual normalized algebra map and
 the actual native coefficient-resolution lift. -/
def normalizedBaseChange (g : A →ₐ[k] B)
    {M N : ModuleCat.{max u w} k} (f : M ⟶ N) (n : ℕ) :
    (normalizedModel k (A := A) M).homology n ⟶
      (normalizedModel k (A := B) N).homology n :=
  ResolvedCoefficientTensor.baseChange k (regularNormalizedMap k g) f n

/-- Derived normalization commutes with simultaneous actual algebra and ground
 coefficient changes; the comparison is earned by the existing homotopy. -/
@[reassoc]
theorem normalizedHomologyIso_baseChange (g : A →ₐ[k] B)
    {M N : ModuleCat.{max u w} k} (f : M ⟶ N) (n : ℕ) :
    ResolvedCoefficientTensor.baseChange k (regularMap k g).underlying f n ≫
        (normalizedHomologyIso k (A := B) N n).hom =
      (normalizedHomologyIso k (A := A) M n).hom ≫ normalizedBaseChange k g f n :=
  ResolvedCoefficientTensor.complexHomologyIso_baseChange k
    (regularNormalizationEquiv k A) (regularNormalizationEquiv k B)
    (regularMap k g).underlying (regularNormalizedMap k g)
    (regularNormalization_naturality k g) f n

variable (A) [Module.Projective k A]

/-- Ground projectivity earns projectivity of the actual regular words. -/
instance regularMixed_term_projective (n : ℕ) :
    Projective ((regularMixed k A).underlying.X n) := by
  letI := AdjacentBar.tensorPower_projective k A n
  change Projective (ModuleCat.of k (A ⊗[k] TensorPower k n A))
  infer_instance

/-- Ground projectivity earns the flat underlying terms required by the
 resolved-to-ordinary coefficient comparison. -/
instance regularMixed_term_flat (n : ℕ) :
    Module.Flat k ((regularMixed k A).underlying.X n) := by infer_instance

/-- Every term of the actual Connes total is ground-projective. -/
instance regularConnes_term_projective (n : ℕ) :
    Projective ((regularMixed k A).connesTotal.X n) :=
  MixedComplex.connesTotal_term_projective (regularMixed k A) n

/-- Finite Connes diagonals are flat independently of the ground coefficient. -/
instance regularConnes_term_flat (n : ℕ) :
    Module.Flat k ((regularMixed k A).connesTotal.X n) := by
  letI : Module.Projective k ((regularMixed k A).connesTotal.X n) := inferInstance
  infer_instance

/-- The normalized inclusion comes from the actual resolved SBI inclusion
through the computed normalization comparison. -/
def normalizedI (M : ModuleCat.{max u w} k) (n : ℕ) :
    (normalizedModel k M).homology n ⟶
      (DerivedGroundCoefficients.cyclicModel k (regularMixed k A) M).homology n :=
  (normalizedHomologyIso k M n).inv ≫
    (DerivedGroundCoefficients.diagram k (regularMixed k A) M).I n

/-- The normalized boundary is the actual resolved SBI boundary followed by
 the computed normalized ordinary-homology comparison. -/
def normalizedB (M : ModuleCat.{max u w} k) (n : ℕ) :
    (DerivedGroundCoefficients.cyclicModel k (regularMixed k A) M).homology n ⟶
      (normalizedModel k M).homology (n + 1) :=
  (DerivedGroundCoefficients.diagram k (regularMixed k A) M).B n ≫
    (normalizedHomologyIso k M (n + 1)).hom

variable {A} [Module.Projective k B]

/-- The normalized inclusion commutes with actual algebra and coefficient
 change in the canonical resolved cyclic model. -/
@[reassoc]
theorem normalizedI_naturality (g : A →ₐ[k] B)
    {M N : ModuleCat.{max u w} k} (f : M ⟶ N) (n : ℕ) :
    normalizedBaseChange k g f n ≫ normalizedI k B N n =
      normalizedI k A M n ≫
        (DerivedGroundCoefficients.map k f (regularMap k g)).hcMap n := by
  apply (cancel_epi (normalizedHomologyIso k (A := A) M n).hom).1
  dsimp only [normalizedI]
  rw [← Category.assoc, ← normalizedHomologyIso_baseChange,
    Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
    Iso.hom_inv_id_assoc, ← DerivedGroundCoefficients.map_hMap]
  exact (DerivedGroundCoefficients.map k f (regularMap k g)).I_naturality n

/-- The normalized SBI boundary commutes with the same actual coefficient and
 algebra maps. No cyclic structure on an arbitrary bimodule is asserted. -/
@[reassoc]
theorem normalizedB_naturality (g : A →ₐ[k] B)
    {M N : ModuleCat.{max u w} k} (f : M ⟶ N) (n : ℕ) :
    (DerivedGroundCoefficients.map k f (regularMap k g)).hcMap n ≫ normalizedB k B N n =
      normalizedB k A M n ≫ normalizedBaseChange k g f (n + 1) := by
  dsimp only [normalizedB]
  rw [← Category.assoc, ← (DerivedGroundCoefficients.map k f (regularMap k g)).B_naturality,
    Category.assoc, DerivedGroundCoefficients.map_hMap,
    normalizedHomologyIso_baseChange]

end ModuleCat.Algebra.Hochschild.GroundCyclic
