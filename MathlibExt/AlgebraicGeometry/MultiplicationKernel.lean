/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GaloisTorsionPoints

/-!
# The kernel of multiplication by `n` on an abelian scheme

Let `A` be an abelian scheme over a field `k`, `K/k` an extension, `A_K` the base change and
`n_{A_K}` multiplication by `n` on it.

* `multiplicationKernel`: the kernel `A[n]` of `n_{A_K}`, as a scheme over `Spec K`;
* `multiplicationKernelPointsEquiv`: the bijection between its `K`-points and the `n`-torsion
  points `A_n(K)` (Mathlib's `AddSubgroup.torsionBy`, denoted `A_[n]` in this file),
  `p ↦ p ≫ pullback.fst`, with inverse `a ↦ pullback.lift a (𝟙 _)`;
* when `n_{A_K}` is finite (respectively étale), so is `A[n]` over `Spec K`, as a base change of
  `n_{A_K}` along the unit section.

Multiplication by `n` is the `n`-th power of the identity in the commutative group of
endomorphisms (`AbelianScheme.multiplication`); the instance `isMonHom_multiplication`, proved
here, says that `n_{A_K}`, multiplication by `n` on the base change `A_K`
(`A.baseChange (fieldMap k K)`), is a homomorphism of group objects. So `A[n]`, the pullback of
`n_{A_K}` along the unit section, is the identity fibre `CategoryTheory.Grp.homKernel` of `n_{A_K}`
as a homomorphism of group objects, and `CategoryTheory.Grp.kernelPairIso` gives the isomorphism
`A_K ⊗ A[n] ≅ A_K ×_{n, A_K, n} A_K`, `(g, x) ↦ (g x, g)`, used towards item 1 of the page
"Multiplication by n as a Galois covering"; this file does not state that item.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

namespace CategoryTheory.GrpObj

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f]

omit [GrpObj G] [IsMonHom f] in
-- A morphism into the kernel composes with `f` to `1`.
lemma kernel_fst_comp {T : C} (x : T ⟶ pullback f (MonObj.one : 𝟙_ C ⟶ H)) :
    (x ≫ pullback.fst _ _) ≫ f = 1 := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, Hom.one_def,
    toUnit_unique (x ≫ pullback.snd _ _) (toUnit T)]

end CategoryTheory.GrpObj

namespace MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

open MathlibExt.AlgebraicGeometry.AbelianSchemes
open _root_.AlgebraicGeometry

attribute [local instance] Functor.monObjObj

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K]
  (A : AbelianScheme (Spec (.of k))) (n : ℤ)

local notation "AK" => AbelianScheme.model (AbelianScheme.baseChange A (fieldMap k K))
local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ AK
local notation "A_[" n "]" => AddSubgroup.torsionBy (Additive (pt)) n

-- Multiplication by `n`, the `n`-th power of the identity, is a homomorphism of group objects.
instance isMonHom_multiplication :
    IsMonHom ((A.baseChange (fieldMap k K)).multiplication n) where
  one_hom := by
    change η ≫ (𝟙 _) ^ n = η
    have h1 : (η : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange (fieldMap k K)).model) = 1 := by
      rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    rw [GrpObj.comp_zpow, Category.comp_id, h1, one_zpow]
  mul_hom := by
    set f := (A.baseChange (fieldMap k K)).multiplication n with hf
    have hfn : f = (𝟙 _) ^ n := rfl
    have hμ : (μ : (A.baseChange (fieldMap k K)).model ⊗ (A.baseChange (fieldMap k K)).model ⟶
        (A.baseChange (fieldMap k K)).model) = fst _ _ * snd _ _ := by
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    have ht : (f ⊗ₘ f) = lift (fst _ _ ≫ f) (snd _ _ ≫ f) := by
      ext1 <;> simp
    rw [ht, ← Hom.mul_def, hfn, GrpObj.comp_zpow, GrpObj.comp_zpow, GrpObj.comp_zpow,
      Category.comp_id, Category.comp_id, Category.comp_id, hμ, mul_zpow]

/-- **The kernel `A[n]` of multiplication by `n`** on `A_K`, as a scheme over `Spec K`: the
pullback of `n_{A_K}` along the unit section. -/
abbrev multiplicationKernel : Over (Spec (.of K)) :=
  pullback ((A.baseChange (fieldMap k K)).multiplication n)
    (MonObj.one : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange (fieldMap k K)).model)

/-- **`K`-points of the kernel `A[n]` and `n`-torsion points.** The bijection between the
`K`-points `p` of `A[n]` and the `n`-torsion points `A_n(K)` of `A_K`: `p ↦ p ≫ pullback.fst`, the
image of `p` under the inclusion `A[n] ⟶ A_K`, with inverse `a ↦ pullback.lift a (𝟙 _)`. -/
def multiplicationKernelPointsEquiv :
    (𝟙_ (Over (Spec (.of K))) ⟶ multiplicationKernel K A n) ≃ A_[n] where
  toFun p := ⟨Additive.ofMul (p ≫ pullback.fst _ _),
    (mem_torsionPoints_iff K A n _).2 (GrpObj.kernel_fst_comp _ p)⟩
  invFun a := pullback.lift (Additive.toMul a.1) (𝟙 _) (by
    rw [Category.id_comp, (mem_torsionPoints_iff K A n (Additive.toMul a.1)).1 a.2,
      Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp])
  left_inv p := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact toUnit_unique _ _
  right_inv a := Subtype.ext (congrArg Additive.ofMul (pullback.lift_fst _ _ _))

-- The point of `A_n(K)` given by a `K`-point of `A[n]` is its image in `A_K`.
@[simp]
lemma multiplicationKernelPointsEquiv_apply
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ multiplicationKernel K A n) :
    (multiplicationKernelPointsEquiv K A n p).1 = Additive.ofMul (p ≫ pullback.fst _ _) := by
  rfl

/-- The `K`-point of `A[n]` given by an `n`-torsion point `a`, followed by the inclusion
`A[n] ⟶ A_K`, is `a`. -/
@[simp]
lemma multiplicationKernelPointsEquiv_symm_comp_fst (a : A_[n]) :
    (multiplicationKernelPointsEquiv K A n).symm a ≫ pullback.fst _ _ = Additive.toMul a.1 :=
  pullback.lift_fst _ _ _

-- The structure morphism of `A[n]` is the base change of `n_{A_K}` along the unit section.
private lemma multiplicationKernel_hom :
    (multiplicationKernel K A n).hom =
      (PreservesPullback.iso (Over.forget _) _ _).hom ≫ pullback.snd _ _ := by
  rw [PreservesPullback.iso_hom_snd]
  exact (Over.w (pullback.snd ((A.baseChange (fieldMap k K)).multiplication n)
    (MonObj.one : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange (fieldMap k K)).model))).symm.trans
    (by rw [Over.tensorUnit_hom]; exact Category.comp_id _)

-- If `n_{A_K}` is finite, so is `A[n]` over `Spec K`.
instance [IsFinite ((A.baseChange (fieldMap k K)).multiplication n).left] :
    IsFinite (multiplicationKernel K A n).hom := by
  have : IsFinite ((Over.forget _).map ((A.baseChange (fieldMap k K)).multiplication n)) :=
    ‹IsFinite ((A.baseChange (fieldMap k K)).multiplication n).left›
  rw [multiplicationKernel_hom]
  infer_instance

-- If `n_{A_K}` is étale, so is `A[n]` over `Spec K`.
instance [Etale ((A.baseChange (fieldMap k K)).multiplication n).left] :
    Etale (multiplicationKernel K A n).hom := by
  have : Etale ((Over.forget _).map ((A.baseChange (fieldMap k K)).multiplication n)) :=
    ‹Etale ((A.baseChange (fieldMap k K)).multiplication n).left›
  rw [multiplicationKernel_hom]
  infer_instance

end MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators
