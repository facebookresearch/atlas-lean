/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.MultiplicationKernel
public import MathlibExt.AlgebraicGeometry.FiniteEtaleGroupSepClosed
public import MathlibExt.AlgebraicGeometry.GaloisConjugationTorsor
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.GrpKernelPair

/-!
# Multiplication by `n` is a Galois covering when it is finite étale

Let `A` be an abelian scheme over a field `k`, `K/k` a separably closed extension and `n_{A_K}`
multiplication by `n` on `A_K`.

* `multiplicationGaloisCovering_of_finite`: if `n_{A_K}` is étale, finite and surjective, then
  `MultiplicationGaloisCovering K A n` holds: the morphism `A_K × A_n(K) ⟶ A_K ×_{n, A_K, n} A_K`,
  `(y, a) ↦ (y, y + a)`, is an isomorphism.
* `finite_torsionPoints`: then `A_n(K)` is finite.

The proof follows the proof of item 1 of the page "Multiplication by n as a Galois covering": the
morphism is the isomorphism `A × A[n] ≅ A ×_A A` for the kernel of a homomorphism
(`CategoryTheory.Grp.kernelPairIso`, with the factors of the pullback swapped by
`pullbackSymmetry`), with the kernel `A[n]` (`multiplicationKernel`), finite
étale over `Spec K`, the constant scheme on its `K`-points
(`AlgebraicGeometry.Scheme.finiteEtaleIsoConstant`), which are the `n`-torsion points
(`multiplicationKernelPointsEquiv`). Finite coproducts of schemes are universal, so the fibres of
the index map `A_K ×_{n, A_K, n} A_K ⟶ A[n]`, `(y, y') ↦ y' - y`, over the points of `A[n]` make up
its source.

So the hypothesis `MultiplicationGaloisCovering` of the Galois conjugation of the class of
multiplication by `n` reduces, over a separably closed field, to `n_{A_K}` being finite, étale and
surjective (item 2 of the page "Isogenies of abelian schemes").
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

namespace AlgebraicGeometry.Scheme

universe u

-- The constant point `p` of the constant scheme is the coprojection of index `p`.
private lemma constantPoint_eq_homMk {S : Scheme.{u}} {P : Type u} (p : P) :
    constantPoint S P p = Over.homMk (Sigma.ι (fun _ : P ↦ S) p) (by simp [constant]) := by
  apply (constantHomEquiv S P (𝟙_ (Over S))).injective
  rw [constantPoint, Equiv.apply_symm_apply]
  ext x
  exact (constantIndex_ι p x).symm

end AlgebraicGeometry.Scheme

namespace MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

open MathlibExt.AlgebraicGeometry.AbelianSchemes
open _root_.AlgebraicGeometry

attribute [local instance] Functor.monObjObj

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
  (A : AbelianScheme (Spec (.of k))) (n : ℤ)

local notation "AK" => AbelianScheme.model (AbelianScheme.baseChange A (fieldMap k K))
local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ AK
local notation "A_[" n "]" => AddSubgroup.torsionBy (Additive (pt)) n

-- The shear isomorphism `(y, x) ↦ (y, y x)`: the kernel pair isomorphism of `n_{A_K}`, with the
-- factors of the pullback swapped.
private def shear :
    (A.baseChange (fieldMap k K)).model ⊗ multiplicationKernel K A n ≅
      pullback ((A.baseChange (fieldMap k K)).multiplication n)
        ((A.baseChange (fieldMap k K)).multiplication n) :=
  Grp.kernelPairIso (Grp.ofHom ((A.baseChange (fieldMap k K)).multiplication n)) ≪≫
    pullbackSymmetry _ _

private lemma shear_hom_fst :
    (shear K A n).hom ≫ pullback.fst _ _ = fst _ _ :=
  (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullbackSymmetry_hom_comp_fst _ _)).trans
      (Grp.kernelPairIso_hom_snd (Grp.ofHom ((A.baseChange (fieldMap k K)).multiplication n))))

private lemma shear_hom_snd :
    (shear K A n).hom ≫ pullback.snd _ _ = fst _ _ * (snd _ _ ≫ pullback.fst _ _) :=
  (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullbackSymmetry_hom_comp_snd _ _)).trans
      (Grp.kernelPairIso_hom_fst (Grp.ofHom ((A.baseChange (fieldMap k K)).multiplication n))))

-- The shear isomorphism on underlying schemes.
private def shearLeft :
    ((A.baseChange (fieldMap k K)).model ⊗ multiplicationKernel K A n).left ≅
      pullback ((A.baseChange (fieldMap k K)).multiplication n).left
        ((A.baseChange (fieldMap k K)).multiplication n).left :=
  (Over.forget _).mapIso (shear K A n) ≪≫ PreservesPullback.iso (Over.forget _) _ _

private lemma shearLeft_hom_fst :
    (shearLeft K A n).hom ≫ pullback.fst _ _ =
      (fst (A.baseChange (fieldMap k K)).model (multiplicationKernel K A n)).left := by
  rw [shearLeft, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  erw [PreservesPullback.iso_hom_fst]
  exact congrArg (fun φ ↦ Over.Hom.left φ) (shear_hom_fst K A n)

private lemma shearLeft_hom_snd :
    (shearLeft K A n).hom ≫ pullback.snd _ _ =
      (fst (A.baseChange (fieldMap k K)).model (multiplicationKernel K A n) *
        (snd _ _ ≫ pullback.fst _ _)).left := by
  rw [shearLeft, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  erw [PreservesPullback.iso_hom_snd]
  exact congrArg (fun φ ↦ Over.Hom.left φ) (shear_hom_snd K A n)

-- On the copy of `a`, the shear is `y ↦ (y, y + a)`.
private lemma lift_shearLeft (a : A_[n]) :
    (lift (𝟙 (A.baseChange (fieldMap k K)).model)
        (toUnit _ ≫ (multiplicationKernelPointsEquiv K A n).symm a)).left ≫ (shearLeft K A n).hom =
      pullback.lift (𝟙 _) (GrpObj.mulRight (Additive.toMul a.1)).hom.left
        ((Category.id_comp _).trans (mulRight_left_comp_multiplication K A n a).symm) := by
  apply pullback.hom_ext
  · rw [Category.assoc, shearLeft_hom_fst, ← Over.comp_left, lift_fst, pullback.lift_fst]
    rfl
  · rw [Category.assoc, shearLeft_hom_snd, ← Over.comp_left, comp_mul, lift_fst, lift_snd_assoc,
      Category.assoc, multiplicationKernelPointsEquiv_symm_comp_fst, pullback.lift_snd,
      GrpObj.mulRight_hom, ← Hom.mul_def]

-- The index map `A_K ×_{n} A_K ⟶ A[n]`, `(y, y') ↦ y' - y`.
private def kernelIndex :
    pullback ((A.baseChange (fieldMap k K)).multiplication n).left
        ((A.baseChange (fieldMap k K)).multiplication n).left ⟶
      (multiplicationKernel K A n).left :=
  (shearLeft K A n).inv ≫
    (snd (A.baseChange (fieldMap k K)).model (multiplicationKernel K A n)).left

-- The copy of `a` lies over the kernel point of `a`.
private lemma lift_kernelIndex (a : A_[n]) :
    pullback.lift (𝟙 _) (GrpObj.mulRight (Additive.toMul a.1)).hom.left
        ((Category.id_comp _).trans (mulRight_left_comp_multiplication K A n a).symm) ≫
        kernelIndex K A n =
      (A.baseChange (fieldMap k K)).model.hom ≫
        ((multiplicationKernelPointsEquiv K A n).symm a).left := by
  rw [← lift_shearLeft, kernelIndex, Category.assoc, Iso.hom_inv_id_assoc, ← Over.comp_left,
    lift_snd, Over.comp_left, Over.toUnit_left]

-- The index map followed by the structure morphism of `A[n]` is the structure morphism.
private lemma kernelIndex_hom :
    kernelIndex K A n ≫ (multiplicationKernel K A n).hom =
      pullback.fst _ _ ≫ (A.baseChange (fieldMap k K)).model.hom := by
  rw [kernelIndex, Category.assoc, Over.w, Over.tensorObj_hom, ← Over.fst_left,
    ← shearLeft_hom_fst, Category.assoc, Iso.inv_hom_id_assoc]

-- On the copy of `a`, the translation pairing is an isomorphism onto the fibre of the index map
-- over the kernel point of `a`.
private lemma isIso_lift_kernelIndex (a : A_[n]) :
    IsIso (pullback.lift (pullback.lift (𝟙 _) (GrpObj.mulRight (Additive.toMul a.1)).hom.left
        ((Category.id_comp _).trans (mulRight_left_comp_multiplication K A n a).symm))
      (A.baseChange (fieldMap k K)).model.hom (lift_kernelIndex K A n a) :
      (A.baseChange (fieldMap k K)).model.left ⟶
        pullback (kernelIndex K A n) ((multiplicationKernelPointsEquiv K A n).symm a).left) := by
  set c := (multiplicationKernelPointsEquiv K A n).symm a
  set L := lift (𝟙 (A.baseChange (fieldMap k K)).model) (toUnit _ ≫ c)
  have hsec : c.left ≫ (multiplicationKernel K A n).hom = 𝟙 _ := by
    rw [Over.w c, Over.tensorUnit_hom]
    rfl
  -- The second projection is the structure morphism.
  have h2 : (pullback.fst (kernelIndex K A n) c.left ≫ pullback.fst _ _) ≫
      (A.baseChange (fieldMap k K)).model.hom = pullback.snd (kernelIndex K A n) c.left := by
    rw [Category.assoc, ← kernelIndex_hom, ← Category.assoc, pullback.condition, Category.assoc,
      hsec, Category.comp_id]
  -- The first projection is determined by the shear.
  have h1 : (pullback.fst (kernelIndex K A n) c.left ≫ pullback.fst _ _) ≫ L.left =
      pullback.fst (kernelIndex K A n) c.left ≫ (shearLeft K A n).inv := by
    have hfst : (shearLeft K A n).inv ≫
        (fst (A.baseChange (fieldMap k K)).model (multiplicationKernel K A n)).left =
          pullback.fst _ _ := by
      rw [Iso.inv_comp_eq, shearLeft_hom_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, ← Over.fst_left, ← Over.comp_left, lift_fst, Over.id_left,
        Category.comp_id, Category.assoc, hfst]
    · rw [Category.assoc, ← Over.snd_left, ← Over.comp_left, lift_snd, Over.comp_left,
        Over.toUnit_left, ← Category.assoc, h2, ← pullback.condition, kernelIndex, Category.assoc]
  refine ⟨pullback.fst _ _ ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [pullback.lift_fst_assoc, pullback.lift_fst]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      refine Eq.trans ?_ (Category.id_comp _).symm
      rw [← lift_shearLeft, ← Category.assoc, h1, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd]
      exact h2.trans (Category.id_comp _).symm

section SepClosed

variable [IsSepClosed K] [Etale ((A.baseChange (fieldMap k K)).multiplication n).left]
  [IsFinite ((A.baseChange (fieldMap k K)).multiplication n).left]

-- The points of the constant scheme isomorphic to `A[n]`, as `n`-torsion points.
private def kernelIndexEquiv :
    Scheme.finiteEtalePoints (multiplicationKernel K A n) ≃ A_[n] :=
  (Scheme.pointsEquivOfIsoConstant (Scheme.finiteEtaleIsoConstant _)).trans
    (multiplicationKernelPointsEquiv K A n)

-- Over a separably closed field, `A_n(K)` is finite when `n_{A_K}` is finite étale.
instance finite_torsionPoints : Finite (A_[n]) :=
  Finite.of_equiv _ (kernelIndexEquiv K A n)

-- The kernel points of the `n`-torsion points make up `A[n]`.
private lemma isIso_sigmaDesc_kernelPoint :
    IsIso (Sigma.desc fun a : A_[n] ↦
      ((multiplicationKernelPointsEquiv K A n).symm a).left) := by
  set E := Scheme.finiteEtaleIsoConstant (multiplicationKernel K A n)
  have hp (a : A_[n]) : (multiplicationKernelPointsEquiv K A n).symm a =
      Scheme.constantPoint _ _ ((kernelIndexEquiv K A n).symm a) ≫ E.inv := by
    rw [Iso.eq_comp_inv, ← Scheme.pointsEquivOfIsoConstant_comp_hom]
    congr 1
    simp [kernelIndexEquiv, E]
  have hI : IsIso (Sigma.desc fun a : A_[n] ↦
      (Scheme.constantPoint (Spec (.of K)) _ ((kernelIndexEquiv K A n).symm a)).left) := by
    refine ⟨Sigma.desc (C := Scheme) (β := Scheme.finiteEtalePoints (multiplicationKernel K A n))
      (f := fun _ ↦ Spec (.of K))
      (fun p ↦ Sigma.ι (fun _ : A_[n] ↦ (𝟙_ (Over (Spec (.of K)))).left)
        (kernelIndexEquiv K A n p)), ?_, ?_⟩
    · refine Sigma.hom_ext _ _ fun a ↦ ?_
      erw [Sigma.ι_comp_desc_assoc]
      rw [Scheme.constantPoint_eq_homMk]
      erw [Sigma.ι_comp_desc]
      rw [Equiv.apply_symm_apply, Category.comp_id]
    · refine Sigma.hom_ext (f := fun _ : Scheme.finiteEtalePoints (multiplicationKernel K A n) ↦
        Spec (.of K)) _ _ fun p ↦ ?_
      erw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
      rw [Equiv.symm_apply_apply, Scheme.constantPoint_eq_homMk]
      exact (Category.comp_id _).symm
  have h : (Sigma.desc fun a : A_[n] ↦
      ((multiplicationKernelPointsEquiv K A n).symm a).left) =
      (Sigma.desc fun a : A_[n] ↦
        (Scheme.constantPoint (Spec (.of K)) _ ((kernelIndexEquiv K A n).symm a)).left) ≫
        E.inv.left := by
    refine Sigma.hom_ext _ _ fun a ↦ ?_
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, hp, Over.comp_left]
  have : IsIso E.inv.left := inferInstanceAs (IsIso ((Over.forget _).map E.inv))
  rw [h]
  infer_instance

end SepClosed

/-- **Multiplication by `n` is a Galois covering when it is finite étale and surjective.** Let `A`
be an abelian scheme over a field `k` and `K/k` a separably closed extension. If multiplication by
`n` on `A_K` is étale, finite and surjective, then it is a Galois covering with group `A_n(K)`
acting by translations (`MultiplicationGaloisCovering`): `(y, a) ↦ (y, y + a)` is an isomorphism
`A_K × A_n(K) ≅ A_K ×_{n, A_K, n} A_K`. -/
theorem multiplicationGaloisCovering_of_finite [IsSepClosed K]
    (he : Etale ((A.baseChange (fieldMap k K)).multiplication n).left)
    (hf : IsFinite ((A.baseChange (fieldMap k K)).multiplication n).left)
    (hs : Surjective ((A.baseChange (fieldMap k K)).multiplication n).left) :
    MultiplicationGaloisCovering K A n where
  etale := he
  surjective := hs
  isIso_translationPairing := by
    have hI := FinitaryPreExtensive.isIso_sigmaDesc_fst
      (fun a : A_[n] ↦ ((multiplicationKernelPointsEquiv K A n).symm a).left)
      (kernelIndex K A n) (isIso_sigmaDesc_kernelPoint K A n)
    have hc (a : A_[n]) := isIso_lift_kernelIndex K A n a
    have h : translationPairing K A n =
        (Sigma.mapIso fun a : A_[n] ↦ asIso (pullback.lift
          (pullback.lift (𝟙 _) (GrpObj.mulRight (Additive.toMul a.1)).hom.left
            ((Category.id_comp _).trans (mulRight_left_comp_multiplication K A n a).symm))
          (A.baseChange (fieldMap k K)).model.hom (lift_kernelIndex K A n a) :
          (A.baseChange (fieldMap k K)).model.left ⟶
            pullback (kernelIndex K A n)
              ((multiplicationKernelPointsEquiv K A n).symm a).left)).hom ≫
          Sigma.desc fun a ↦ pullback.fst (kernelIndex K A n)
            ((multiplicationKernelPointsEquiv K A n).symm a).left := by
      refine Sigma.hom_ext _ _ fun a ↦ ?_
      simp [translationPairing]
    rw [h]
    infer_instance

end MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators
