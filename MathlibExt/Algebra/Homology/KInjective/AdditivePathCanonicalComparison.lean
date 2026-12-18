/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.KInjective.AdditivePathComparison
public import MathlibExt.Algebra.Homology.KInjective.AdditivePathKernelCoefficients
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Canonical additive comparisons of path augmentations and their kernels

The native binary-biproduct comparison and the original additive path comparison give
an actual isomorphism of augmented models. Its original fibration equation then gives
the native canonical kernel isomorphism under preservation of the displayed kernel.

The preservation input concerns that actual map only; no global exactness or
K-injectivity-preservation conclusion is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  {I J : CochainComplex C ℤ}

private theorem additivePathCochainReader_additive (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex (.up ℤ)).Additive := by
  constructor
  intro X Y f g
  ext q
  exact F.map_add (f.f q) (g.f q)

/-- Let independently universe-indexed `C,D` be preadditive with binary biproducts,
`F : C ⥤ D` additive, `H_F` its actual cochain reader, and `I,J` arbitrary complexes.
The native binary comparison followed by the actual path comparison gives
\(E_F:H_F(I\boxplus P(J))\xrightarrow{\sim}H_F(I)\boxplus P(H_F(J))\).
Its second factor is the constructed `additiveMappedPathIso`; no model Iso is an input.

Source: constructed here from the native `mapBiprod` and binary `biprod.mapIso`. -/
def additiveMappedPathAugmentationIso (F : C ⥤ D) [F.Additive]
    (I J : CochainComplex C ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).obj (I ⊞ injectiveModelPath J) ≅
      (F.mapHomologicalComplex (.up ℤ)).obj I ⊞
        injectiveModelPath ((F.mapHomologicalComplex (.up ℤ)).obj J) := by
  letI : (F.mapHomologicalComplex (.up ℤ)).Additive := additivePathCochainReader_additive F
  exact (F.mapHomologicalComplex (.up ℤ)).mapBiprod I (injectiveModelPath J) ≪≫
    biprod.mapIso (Iso.refl _) (additiveMappedPathIso F J)

private theorem additiveMappedPathAugmentationIso_inl (F : C ⥤ D) [F.Additive]
    (I J : CochainComplex C ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).map
        (biprod.inl : I ⟶ I ⊞ injectiveModelPath J) ≫
      (additiveMappedPathAugmentationIso F I J).hom = biprod.inl := by
  let H := F.mapHomologicalComplex (.up ℤ)
  letI : H.Additive := additivePathCochainReader_additive F
  let b := H.mapBiprod I (injectiveModelPath J)
  let a := additiveMappedPathIso F J
  have hbi : H.map (biprod.inl : I ⟶ I ⊞ injectiveModelPath J) ≫ b.hom = biprod.inl := by
    apply (cancel_mono b.inv).1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [b]
    rw [CategoryTheory.Functor.mapBiprod_inv]
    simp
  change H.map (biprod.inl : I ⟶ I ⊞ injectiveModelPath J) ≫
    (b.hom ≫ biprod.map (𝟙 _) a.hom) = biprod.inl
  calc
    H.map (biprod.inl : I ⟶ I ⊞ injectiveModelPath J) ≫
        (b.hom ≫ biprod.map (𝟙 _) a.hom) =
      (H.map (biprod.inl : I ⟶ I ⊞ injectiveModelPath J) ≫ b.hom) ≫
        biprod.map (𝟙 _) a.hom := (Category.assoc _ _ _).symm
    _ = biprod.inl ≫ biprod.map (𝟙 _) a.hom :=
      congrArg (fun t => t ≫ biprod.map (𝟙 _) a.hom) hbi
    _ = biprod.inl := by simp

private theorem additiveMappedPathAugmentationIso_inr (F : C ⥤ D) [F.Additive]
    (I J : CochainComplex C ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).map
        (biprod.inr : injectiveModelPath J ⟶ I ⊞ injectiveModelPath J) ≫
      (additiveMappedPathAugmentationIso F I J).hom =
        (additiveMappedPathIso F J).hom ≫ biprod.inr := by
  let H := F.mapHomologicalComplex (.up ℤ)
  letI : H.Additive := additivePathCochainReader_additive F
  let b := H.mapBiprod I (injectiveModelPath J)
  let a := additiveMappedPathIso F J
  have hbi : H.map (biprod.inr : injectiveModelPath J ⟶ I ⊞ injectiveModelPath J) ≫
      b.hom = biprod.inr := by
    apply (cancel_mono b.inv).1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [b]
    rw [CategoryTheory.Functor.mapBiprod_inv]
    simp
  change H.map (biprod.inr : injectiveModelPath J ⟶ I ⊞ injectiveModelPath J) ≫
    (b.hom ≫ biprod.map (𝟙 _) a.hom) = a.hom ≫ biprod.inr
  calc
    H.map (biprod.inr : injectiveModelPath J ⟶ I ⊞ injectiveModelPath J) ≫
        (b.hom ≫ biprod.map (𝟙 _) a.hom) =
      (H.map (biprod.inr : injectiveModelPath J ⟶ I ⊞ injectiveModelPath J) ≫ b.hom) ≫
        biprod.map (𝟙 _) a.hom := (Category.assoc _ _ _).symm
    _ = biprod.inr ≫ biprod.map (𝟙 _) a.hom :=
      congrArg (fun t => t ≫ biprod.map (𝟙 _) a.hom) hbi
    _ = a.hom ≫ biprod.inr := by simp

/-- Let independently universe-indexed `C,D` be preadditive with binary biproducts,
`F` additive, `H_F` its actual cochain reader, and `g : I ⟶ J` any unbounded cochain map.
For `f_g=[g,p_J]` and `f_{H_F(g)}=[H_F(g),p_{H_F(J)}]`, the actual augmented-model
comparison retains the original fibration map:
\(E_F.\mathrm{hom}\,;\,f_{H_F(g)}=H_F(f_g)\)
as maps `H_F(I ⊞ P(J)) ⟶ H_F(J)`.

Source: derived here from the native binary comparison and original path projection. -/
theorem additiveMappedPathAugmentationIso_fibration (F : C ⥤ D) [F.Additive] (g : I ⟶ J) :
    (additiveMappedPathAugmentationIso F I J).hom ≫
        injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g) =
      (F.mapHomologicalComplex (.up ℤ)).map (injectiveModelFibration g) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  letI : H.Additive := additivePathCochainReader_additive F
  let b := H.mapBiprod I (injectiveModelPath J)
  let a := additiveMappedPathIso F J
  change (b.hom ≫ biprod.map (𝟙 _) a.hom) ≫ injectiveModelFibration (H.map g) =
    H.map (injectiveModelFibration g)
  calc
    (b.hom ≫ biprod.map (𝟙 _) a.hom) ≫ injectiveModelFibration (H.map g) =
      b.hom ≫ (biprod.map (𝟙 _) a.hom ≫ injectiveModelFibration (H.map g)) :=
        Category.assoc _ _ _
    _ = b.hom ≫ biprod.desc (H.map g)
        (a.hom ≫ injectiveModelPathProjection (H.obj J)) := by
      congr 1
      apply biprod.hom_ext' <;> simp [injectiveModelFibration, Category.assoc]
    _ = b.hom ≫ biprod.desc (H.map g) (H.map (injectiveModelPathProjection J)) :=
      congrArg (fun t => b.hom ≫ biprod.desc (H.map g) t)
        (additiveMappedPathIso_projection F J)
    _ = H.map (biprod.desc g (injectiveModelPathProjection J)) := by
      apply CategoryTheory.Limits.biprod.mapBiprod_hom_desc
    _ = H.map (injectiveModelFibration g) := rfl

/-- Let independently universe-indexed `C,D` be preadditive with binary biproducts,
`F : C ⥤ D` additive, `H_F` its cochain reader, and `g : I ⟶ J` arbitrary. Assume the
actual kernels of `f_g`, `H_F(f_g)`, and `f_{H_F(g)}` exist, and `H_F` preserves the
displayed kernel diagram `parallelPair f_g 0`. The native preserved-kernel Iso and the
earned augmented-model Iso construct
\(M_F:H_F(\ker f_g)\xrightarrow{\sim}\ker f_{H_F(g)}\).
Only preservation of this actual map is an input; no comparison Iso or global exactness
is supplied.

Source: constructed here with native `PreservesKernel.iso` and `kernel.mapIso`. -/
def additiveMappedPathCanonicalKernelIso (F : C ⥤ D) [F.Additive] (g : I ⟶ J)
    [HasKernel (injectiveModelFibration g)]
    [HasKernel ((F.mapHomologicalComplex (.up ℤ)).map (injectiveModelFibration g))]
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))]
    [PreservesLimit (parallelPair (injectiveModelFibration g) 0)
      (F.mapHomologicalComplex (.up ℤ))] :
    (F.mapHomologicalComplex (.up ℤ)).obj (kernel (injectiveModelFibration g)) ≅
      kernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  letI : H.Additive := additivePathCochainReader_additive F
  exact PreservesKernel.iso H (injectiveModelFibration g) ≪≫
    kernel.mapIso (H.map (injectiveModelFibration g)) (injectiveModelFibration (H.map g))
      (additiveMappedPathAugmentationIso F I J) (Iso.refl (H.obj J)) (by
        simp only [Iso.refl_hom, Category.comp_id]
        exact (additiveMappedPathAugmentationIso_fibration F g).symm)

/-- In the preceding independently universe-indexed preadditive/binary-biproduct
setting, assume only the three displayed actual kernels and preservation of the
original kernel diagram by `H_F`. With canonical inclusions `ι_g` and `ι_{H_F(g)}` and
the earned augmented-model Iso `E_F`, the constructed canonical comparison satisfies
\(M_F.\mathrm{hom}\,;\,\iota_{H_F(g)}=H_F(\iota_g)\,;\,E_F.\mathrm{hom}\)
as maps `H_F(ker f_g) ⟶ H_F(I) ⊞ P(H_F(J))`.

Source: derived here from native preserved-kernel and kernel-map characteristics. -/
theorem additiveMappedPathCanonicalKernelIso_ι (F : C ⥤ D) [F.Additive] (g : I ⟶ J)
    [HasKernel (injectiveModelFibration g)]
    [HasKernel ((F.mapHomologicalComplex (.up ℤ)).map (injectiveModelFibration g))]
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))]
    [PreservesLimit (parallelPair (injectiveModelFibration g) 0)
      (F.mapHomologicalComplex (.up ℤ))] :
    (additiveMappedPathCanonicalKernelIso F g).hom ≫
        kernel.ι (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)) =
      (F.mapHomologicalComplex (.up ℤ)).map (kernel.ι (injectiveModelFibration g)) ≫
        (additiveMappedPathAugmentationIso F I J).hom := by
  let H := F.mapHomologicalComplex (.up ℤ)
  letI : H.Additive := additivePathCochainReader_additive F
  let E := additiveMappedPathAugmentationIso F I J
  let S := PreservesKernel.iso H (injectiveModelFibration g)
  let Q := kernel.mapIso (H.map (injectiveModelFibration g)) (injectiveModelFibration (H.map g))
    E (Iso.refl (H.obj J)) (by
      simp only [Iso.refl_hom, Category.comp_id]
      exact (additiveMappedPathAugmentationIso_fibration F g).symm)
  have hS : S.hom ≫ kernel.ι (H.map (injectiveModelFibration g)) =
      H.map (kernel.ι (injectiveModelFibration g)) := by
    dsimp only [S]
    rw [PreservesKernel.iso_hom]
    apply kernelComparison_comp_ι
  have hQ : Q.hom ≫ kernel.ι (injectiveModelFibration (H.map g)) =
      kernel.ι (H.map (injectiveModelFibration g)) ≫ E.hom := by
    dsimp only [Q]
    change kernel.map (H.map (injectiveModelFibration g))
        (injectiveModelFibration (H.map g)) E.hom (𝟙 _) _ ≫
      kernel.ι (injectiveModelFibration (H.map g)) =
        kernel.ι (H.map (injectiveModelFibration g)) ≫ E.hom
    simp [kernel.map]
  change (S.hom ≫ Q.hom) ≫ kernel.ι (injectiveModelFibration (H.map g)) =
    H.map (kernel.ι (injectiveModelFibration g)) ≫ E.hom
  calc
    (S.hom ≫ Q.hom) ≫ kernel.ι (injectiveModelFibration (H.map g)) =
      S.hom ≫ (Q.hom ≫ kernel.ι (injectiveModelFibration (H.map g))) := Category.assoc _ _ _
    _ = S.hom ≫ (kernel.ι (H.map (injectiveModelFibration g)) ≫ E.hom) :=
      congrArg (fun t => S.hom ≫ t) hQ
    _ = (S.hom ≫ kernel.ι (H.map (injectiveModelFibration g))) ≫ E.hom :=
      (Category.assoc _ _ _).symm
    _ = H.map (kernel.ι (injectiveModelFibration g)) ≫ E.hom :=
      congrArg (fun t => t ≫ E.hom) hS

/-- Let independently universe-indexed `C,D` be preadditive with binary biproducts,
`F,F' : C ⥤ D` additive, `H,H'` their actual cochain readers, and `θ : H ⟶ H'`.
For any complexes `I,J`, let `E_F,E_F'` be the constructed augmented-model Isos and
`M_θ(J)` the actual transported path coefficient. Their original coefficient rectangle is
\(\theta_{I\boxplus P(J)}\,;\,E_{F'}.\mathrm{hom}=E_F.\mathrm{hom}\,;
(\theta_I\boxplus M_\theta(J))\)
as maps `H(I ⊞ P(J)) ⟶ H'(I) ⊞ P(H'(J))`. The proof uses naturality on the two original
inclusions and the actual definition of `M_θ`, with no invertibility input.

Source: derived here from native binary comparisons and original coefficient transport. -/
theorem additiveMappedPathAugmentationIso_coefficient
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (I J : CochainComplex C ℤ) :
    θ.app (I ⊞ injectiveModelPath J) ≫ (additiveMappedPathAugmentationIso F' I J).hom =
      (additiveMappedPathAugmentationIso F I J).hom ≫
        biprod.map (θ.app I) (additivePathCoefficientMap F F' θ J) := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let H' := F'.mapHomologicalComplex (.up ℤ)
  letI : H.Additive := additivePathCochainReader_additive F
  let B := I ⊞ injectiveModelPath J
  let i := (biprod.inl : I ⟶ B)
  let j := (biprod.inr : injectiveModelPath J ⟶ B)
  let b := H.mapBiprod I (injectiveModelPath J)
  let E := additiveMappedPathAugmentationIso F I J
  let E' := additiveMappedPathAugmentationIso F' I J
  let a := additiveMappedPathIso F J
  let a' := additiveMappedPathIso F' J
  let M := additivePathCoefficientMap F F' θ J
  let Δ := biprod.map (θ.app I) M
  let L := θ.app B ≫ E'.hom
  let R := E.hom ≫ Δ
  let βI := (biprod.inl : H.obj I ⟶ H.obj I ⊞ H.obj (injectiveModelPath J))
  let βJ := (biprod.inr : H.obj (injectiveModelPath J) ⟶
    H.obj I ⊞ H.obj (injectiveModelPath J))
  let ι₀ := (biprod.inl : H.obj I ⟶ H.obj I ⊞ injectiveModelPath (H.obj J))
  let ι₁ := (biprod.inl : H'.obj I ⟶ H'.obj I ⊞ injectiveModelPath (H'.obj J))
  let η₀ := (biprod.inr : injectiveModelPath (H.obj J) ⟶
    H.obj I ⊞ injectiveModelPath (H.obj J))
  let η₁ := (biprod.inr : injectiveModelPath (H'.obj J) ⟶
    H'.obj I ⊞ injectiveModelPath (H'.obj J))
  have hi : βI ≫ b.inv = H.map i := by
    dsimp only [βI, b, i]
    rw [CategoryTheory.Functor.mapBiprod_inv]
    simp
  have hj : βJ ≫ b.inv = H.map j := by
    dsimp only [βJ, b, j]
    rw [CategoryTheory.Functor.mapBiprod_inv]
    simp
  have hEI : H.map i ≫ E.hom = ι₀ := additiveMappedPathAugmentationIso_inl F I J
  have hEI' : H'.map i ≫ E'.hom = ι₁ := additiveMappedPathAugmentationIso_inl F' I J
  have hEJ : H.map j ≫ E.hom = a.hom ≫ η₀ :=
    additiveMappedPathAugmentationIso_inr F I J
  have hEJ' : H'.map j ≫ E'.hom = a'.hom ≫ η₁ :=
    additiveMappedPathAugmentationIso_inr F' I J
  have hΔI : ι₀ ≫ Δ = θ.app I ≫ ι₁ := by simp [ι₀, ι₁, Δ]
  have hΔJ : η₀ ≫ Δ = M ≫ η₁ := by simp [η₀, η₁, Δ]
  have hcoef : a.hom ≫ M = θ.app (injectiveModelPath J) ≫ a'.hom := by
    simp [M, additivePathCoefficientMap, Category.assoc]
  have hLI : H.map i ≫ L = H.map i ≫ R := by
    calc
      H.map i ≫ L = (H.map i ≫ θ.app B) ≫ E'.hom := (Category.assoc _ _ _).symm
      _ = (θ.app I ≫ H'.map i) ≫ E'.hom :=
        congrArg (fun t => t ≫ E'.hom) (θ.naturality i)
      _ = θ.app I ≫ (H'.map i ≫ E'.hom) := Category.assoc _ _ _
      _ = θ.app I ≫ ι₁ := congrArg (fun t => θ.app I ≫ t) hEI'
      _ = ι₀ ≫ Δ := hΔI.symm
      _ = (H.map i ≫ E.hom) ≫ Δ := (congrArg (fun t => t ≫ Δ) hEI).symm
      _ = H.map i ≫ R := Category.assoc _ _ _
  have hLJ : H.map j ≫ L = H.map j ≫ R := by
    calc
      H.map j ≫ L = (H.map j ≫ θ.app B) ≫ E'.hom := (Category.assoc _ _ _).symm
      _ = (θ.app (injectiveModelPath J) ≫ H'.map j) ≫ E'.hom :=
        congrArg (fun t => t ≫ E'.hom) (θ.naturality j)
      _ = θ.app (injectiveModelPath J) ≫ (H'.map j ≫ E'.hom) := Category.assoc _ _ _
      _ = θ.app (injectiveModelPath J) ≫ (a'.hom ≫ η₁) :=
        congrArg (fun t => θ.app (injectiveModelPath J) ≫ t) hEJ'
      _ = (θ.app (injectiveModelPath J) ≫ a'.hom) ≫ η₁ := (Category.assoc _ _ _).symm
      _ = (a.hom ≫ M) ≫ η₁ := (congrArg (fun t => t ≫ η₁) hcoef).symm
      _ = a.hom ≫ (M ≫ η₁) := Category.assoc _ _ _
      _ = a.hom ≫ (η₀ ≫ Δ) := (congrArg (fun t => a.hom ≫ t) hΔJ).symm
      _ = (a.hom ≫ η₀) ≫ Δ := (Category.assoc _ _ _).symm
      _ = (H.map j ≫ E.hom) ≫ Δ := (congrArg (fun t => t ≫ Δ) hEJ).symm
      _ = H.map j ≫ R := Category.assoc _ _ _
  change L = R
  apply (cancel_epi b.inv).1
  apply biprod.hom_ext'
  · calc
      βI ≫ (b.inv ≫ L) = (βI ≫ b.inv) ≫ L := (Category.assoc _ _ _).symm
      _ = H.map i ≫ L := congrArg (fun t => t ≫ L) hi
      _ = H.map i ≫ R := hLI
      _ = (βI ≫ b.inv) ≫ R := (congrArg (fun t => t ≫ R) hi).symm
      _ = βI ≫ (b.inv ≫ R) := Category.assoc _ _ _
  · calc
      βJ ≫ (b.inv ≫ L) = (βJ ≫ b.inv) ≫ L := (Category.assoc _ _ _).symm
      _ = H.map j ≫ L := congrArg (fun t => t ≫ L) hj
      _ = H.map j ≫ R := hLJ
      _ = (βJ ≫ b.inv) ≫ R := (congrArg (fun t => t ≫ R) hj).symm
      _ = βJ ≫ (b.inv ≫ R) := Category.assoc _ _ _

/-- Let independently universe-indexed `C,D` be preadditive with binary biproducts,
`F,F'` additive, `H,H'` their actual cochain readers, `θ : H ⟶ H'`, and `g : I ⟶ J`
any unbounded map. Assume the five displayed actual kernels exist and both readers
preserve the original diagram `parallelPair f_g 0`. Let `M_F,M_F'` be the constructed
canonical kernel Isos and `k_{θ,g}` the actual augmented kernel coefficient map.
Their original coefficient rectangle is
\(M_F.\mathrm{hom}\,;\,k_{\theta,g}=\theta_{\ker f_g}\,;\,M_{F'}.\mathrm{hom}\)
as maps `H(ker f_g) ⟶ ker f_{H'(g)}`. Naturality is used at the actual original kernel
inclusion; no comparison equality or invertibility of `θ` is assumed.

Source: derived here from the original augmented coefficient and kernel characteristics. -/
theorem additiveMappedPathCanonicalKernelIso_coefficient
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (g : I ⟶ J)
    [HasKernel (injectiveModelFibration g)]
    [HasKernel ((F.mapHomologicalComplex (.up ℤ)).map (injectiveModelFibration g))]
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))]
    [HasKernel ((F'.mapHomologicalComplex (.up ℤ)).map (injectiveModelFibration g))]
    [HasKernel (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g))]
    [PreservesLimit (parallelPair (injectiveModelFibration g) 0)
      (F.mapHomologicalComplex (.up ℤ))]
    [PreservesLimit (parallelPair (injectiveModelFibration g) 0)
      (F'.mapHomologicalComplex (.up ℤ))] :
    (additiveMappedPathCanonicalKernelIso F g).hom ≫ additivePathKernelCoefficient F F' θ g =
      θ.app (kernel (injectiveModelFibration g)) ≫
        (additiveMappedPathCanonicalKernelIso F' g).hom := by
  let H := F.mapHomologicalComplex (.up ℤ)
  let H' := F'.mapHomologicalComplex (.up ℤ)
  let κ := kernel.ι (injectiveModelFibration g)
  let ι := kernel.ι (injectiveModelFibration (H.map g))
  let ι' := kernel.ι (injectiveModelFibration (H'.map g))
  let E := additiveMappedPathAugmentationIso F I J
  let E' := additiveMappedPathAugmentationIso F' I J
  let A := additivePathAugmentationCoefficient F F' θ g
  let k := additivePathKernelCoefficient F F' θ g
  let m := (additiveMappedPathCanonicalKernelIso F g).hom
  let m' := (additiveMappedPathCanonicalKernelIso F' g).hom
  have hm : m ≫ ι = H.map κ ≫ E.hom := additiveMappedPathCanonicalKernelIso_ι F g
  have hm' : m' ≫ ι' = H'.map κ ≫ E'.hom := additiveMappedPathCanonicalKernelIso_ι F' g
  have hk : k ≫ ι' = ι ≫ A.left := additivePathKernelCoefficient_ι F F' θ g
  have hE : E.hom ≫ A.left = θ.app (I ⊞ injectiveModelPath J) ≫ E'.hom :=
    (additiveMappedPathAugmentationIso_coefficient F F' θ I J).symm
  change m ≫ k = θ.app (kernel (injectiveModelFibration g)) ≫ m'
  apply (cancel_mono ι').1
  calc
    (m ≫ k) ≫ ι' = m ≫ (k ≫ ι') := Category.assoc _ _ _
    _ = m ≫ (ι ≫ A.left) := congrArg (fun t => m ≫ t) hk
    _ = (m ≫ ι) ≫ A.left := (Category.assoc _ _ _).symm
    _ = (H.map κ ≫ E.hom) ≫ A.left := congrArg (fun t => t ≫ A.left) hm
    _ = H.map κ ≫ (E.hom ≫ A.left) := Category.assoc _ _ _
    _ = H.map κ ≫ (θ.app (I ⊞ injectiveModelPath J) ≫ E'.hom) :=
      congrArg (fun t => H.map κ ≫ t) hE
    _ = (H.map κ ≫ θ.app (I ⊞ injectiveModelPath J)) ≫ E'.hom :=
      (Category.assoc _ _ _).symm
    _ = (θ.app (kernel (injectiveModelFibration g)) ≫ H'.map κ) ≫ E'.hom :=
      congrArg (fun t => t ≫ E'.hom) (θ.naturality κ)
    _ = θ.app (kernel (injectiveModelFibration g)) ≫ (H'.map κ ≫ E'.hom) :=
      Category.assoc _ _ _
    _ = θ.app (kernel (injectiveModelFibration g)) ≫ (m' ≫ ι') :=
      (congrArg (fun t => θ.app (kernel (injectiveModelFibration g)) ≫ t) hm').symm
    _ = (θ.app (kernel (injectiveModelFibration g)) ≫ m') ≫ ι' :=
      (Category.assoc _ _ _).symm

end CategoryTheory.Functor
