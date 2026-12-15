/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.TopTensorHomologyReaders
public import MathlibExt.Algebra.Homology.KoszulComplexCoefficientAnnihilation

/-!
# Top Koszul homology as the actual joint generator kernel

For a finite ordered generator basis, the coefficient map sends `r` to the tuple
`i ↦ x (b i) • r`. Its native linear kernel is the joint annihilator in the given coefficient
module. The existing Koszul scalar null-homotopy, mapped through the actual universe lift and
tensor functor, proves the top homology reader lands in that kernel. The already-earned
top-cycle construction proves surjectivity, giving a canonical linear equivalence.

Actual compatible generator maps act on this kernel by their determinant, and arbitrary
coefficient maps act by their original linear map. These laws require no flatness, Noetherian
condition, regularity, or assumed homology comparison isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

namespace KoszulComplex

universe u v w h c

variable (R : Type u) [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

local notation "Uᴹ" => ModuleCat.uliftFunctor.{max u v w h, max u v} R
local notation "Kᴹ" x => (Uᴹ.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex R M x)
local notation "T" C => (ModuleCat.tensorBifunctorAt.{u, c, max u v w h} R).obj C
local notation "TKᴹ" C x => ((T C).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Kᴹ x)

/-- The original scalar null-homotopy annihilates the same lifted tensor model's homology. -/
theorem liftedGeneratorTensor_coefficient_smul_homology_eq_zero (C : ModuleCat.{c} R)
    (x : M →ₗ[R] R) (m : M) (j : ℕ) (z : (TKᴹ C x).homology j) : x m • z = 0 := by
  let F := Uᴹ ⋙ T C
  have h := F.mapHomotopy (smulIdHomotopyZero R M x m)
  change Homotopy
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (x m • 𝟙 (complex R M x)))
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map 0) at h
  have he : (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (x m • 𝟙 (complex R M x)) = x m • 𝟙 (TKᴹ C x) := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro r
    apply LinearMap.ext
    intro t
    change r ⊗ₜ[R] (x m • t) = x m • (r ⊗ₜ[R] t)
    exact TensorProduct.tmul_smul _ _ _
  rw [he, Functor.map_zero] at h
  have hh := h.homologyMap_eq j
  rw [homologyMap_smul_id_module, HomologicalComplex.homologyMap_zero] at hh
  have hz := congrArg (fun f : (TKᴹ C x).homology j ⟶ (TKᴹ C x).homology j => f.hom z) hh
  change x m • z = 0 at hz
  exact hz

/-- The actual tuple of generator actions on an arbitrary original coefficient module. -/
def jointGeneratorAction (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) : C →ₗ[R] (Fin n → C) :=
  LinearMap.pi (fun i => x (b i) • (LinearMap.id : C →ₗ[R] C))

/-- The canonical joint annihilator is the native kernel of the generator-action tuple. -/
abbrev generatorJointKernel (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) : Submodule R C :=
  (jointGeneratorAction R C n b x).ker

/-- Native kernel membership is exactly simultaneous annihilation by every generator. -/
theorem mem_generatorJointKernel_iff (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) (r : C) :
    r ∈ generatorJointKernel R C n b x ↔ ∀ i, x (b i) • r = 0 := by
  change (fun i => x (b i) • r) = 0 ↔ _
  constructor
  · intro hr i
    exact congrFun hr i
  · intro hr
    funext i
    exact hr i

private theorem jointKernel_top_cycle (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R)
    (r : generatorJointKernel R C n b x) :
    ((TKᴹ C x).sc n).g.hom
      (r.val ⊗ₜ[R] ULift.up (exteriorPower.ιMulti R n b)) = 0 := by
  cases n with
  | zero =>
      change ((TKᴹ C x).d 0 ((ComplexShape.down ℕ).next 0)).hom _ = 0
      have hd : (TKᴹ C x).d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
        (TKᴹ C x).shape _ _ (by simp [ComplexShape.down_Rel])
      simp only [hd]
  | succ n =>
      exact tensorTopVector_cycle R C n b x r.val
        ((mem_generatorJointKernel_iff R C (n + 1) b x r.val).mp r.property)

/-- Every actual top homology readout lies in the joint generator kernel. -/
theorem tensorTopHomologyReader_mem_jointKernel (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) (z : (TKᴹ C x).homology n) :
    tensorTopHomologyReader R C n b x z ∈ generatorJointKernel R C n b x := by
  apply (mem_generatorJointKernel_iff R C n b x _).mpr
  intro i
  rw [← map_smul, liftedGeneratorTensor_coefficient_smul_homology_eq_zero, map_zero]

/-- The original native top homology is canonically the actual joint generator kernel. -/
def topHomologyJointKernelEquiv (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) :
    (TKᴹ C x).homology n ≃ₗ[R] generatorJointKernel R C n b x :=
  LinearEquiv.ofBijective
    ((tensorTopHomologyReader R C n b x).codRestrict (generatorJointKernel R C n b x)
      (tensorTopHomologyReader_mem_jointKernel R C n b x))
    ⟨fun z t hzt => tensorTopHomologyReader_injective R C n b x (congrArg Subtype.val hzt),
      fun r => ⟨tensorTopClass R C n b x r.val (jointKernel_top_cycle R C n b x r), by
        apply Subtype.ext
        exact tensorTopHomologyReader_class R C n b x r.val
          (jointKernel_top_cycle R C n b x r)⟩⟩

/-- The canonical kernel presentation retains the original native top homology reader. -/
theorem topHomologyJointKernelEquiv_val (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) (z : (TKᴹ C x).homology n) :
    (topHomologyJointKernelEquiv R C n b x z).val = tensorTopHomologyReader R C n b x z := rfl

/-- The inverse constructs an actual top class with the original joint-kernel coefficient. -/
theorem topHomologyJointKernelEquiv_symm_val (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R)
    (r : generatorJointKernel R C n b x) :
    tensorTopHomologyReader R C n b x ((topHomologyJointKernelEquiv R C n b x).symm r) =
      r.val :=
  congrArg Subtype.val ((topHomologyJointKernelEquiv R C n b x).apply_symm_apply r)

/-- The actual coefficient map restricts to the canonical joint kernels. -/
def jointKernelCoefficientMap {C D : ModuleCat.{c} R} (f : C ⟶ D) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) :
    generatorJointKernel R C n b x →ₗ[R] generatorJointKernel R D n b x :=
  (f.hom.comp (generatorJointKernel R C n b x).subtype).codRestrict
    (generatorJointKernel R D n b x) (fun r => by
      apply (mem_generatorJointKernel_iff R D n b x _).mpr
      intro i
      change x (b i) • f.hom r.val = 0
      rw [← map_smul, (mem_generatorJointKernel_iff R C n b x r.val).mp r.property i,
        map_zero])

/-- Kernel coefficient transport keeps the original coefficient map. -/
theorem jointKernelCoefficientMap_val {C D : ModuleCat.{c} R} (f : C ⟶ D) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R)
    (r : generatorJointKernel R C n b x) :
    (jointKernelCoefficientMap R f n b x r).val = f.hom r.val := rfl

/-- The earned joint-kernel presentation is natural for every actual coefficient map. -/
theorem topHomologyJointKernelEquiv_coefficient {C D : ModuleCat.{c} R} (f : C ⟶ D)
    (n : ℕ) (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) (z : (TKᴹ C x).homology n) :
    topHomologyJointKernelEquiv R D n b x
        ((HomologicalComplex.homologyMap (liftedGeneratorTensorCoefficientMap R f x) n).hom z) =
      jointKernelCoefficientMap R f n b x (topHomologyJointKernelEquiv R C n b x z) := by
  apply Subtype.ext
  exact tensorTopHomologyReader_coefficient R f n b x z

/-- Actual generator homology maps induce maps between the earned joint-kernel presentations. -/
def jointKernelGeneratorMap (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (d : Module.Basis (Fin n) R N)
    (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x) :
    generatorJointKernel R C n b x →ₗ[R] generatorJointKernel R C n d y :=
  (topHomologyJointKernelEquiv.{u, w, v, h, c} R C n d y).toLinearMap.comp
    ((liftedGeneratorTensorHomologyMap R C x y a hxy n).hom.comp
      (topHomologyJointKernelEquiv R C n b x).symm.toLinearMap)

/-- The original determinant acts on the actual joint-kernel coefficient. -/
theorem jointKernelGeneratorMap_val (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (d : Module.Basis (Fin n) R N)
    (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x)
    (r : generatorJointKernel R C n b x) :
    (jointKernelGeneratorMap R C n b d x y a hxy r).val =
      (LinearMap.toMatrix b d a).det • r.val := by
  change tensorTopHomologyReader R C n d y
    ((liftedGeneratorTensorHomologyMap R C x y a hxy n).hom
      ((topHomologyJointKernelEquiv R C n b x).symm r)) = _
  rw [tensorTopHomologyReader_generator, topHomologyJointKernelEquiv_symm_val]

/-- The determinant description compares the same original generator homology map. -/
theorem topHomologyJointKernelEquiv_generator (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (d : Module.Basis (Fin n) R N)
    (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x)
    (z : (TKᴹ C x).homology n) :
    topHomologyJointKernelEquiv.{u, w, v, h, c} R C n d y
        ((liftedGeneratorTensorHomologyMap R C x y a hxy n).hom z) =
      jointKernelGeneratorMap R C n b d x y a hxy
        (topHomologyJointKernelEquiv R C n b x z) := by
  change _ = topHomologyJointKernelEquiv R C n d y
    ((liftedGeneratorTensorHomologyMap R C x y a hxy n).hom
      ((topHomologyJointKernelEquiv R C n b x).symm
        (topHomologyJointKernelEquiv R C n b x z)))
  rw [LinearEquiv.symm_apply_apply]

/-- Identity coefficients give the native identity on the actual joint kernel. -/
theorem jointKernelCoefficientMap_id (C : ModuleCat.{c} R) (n : ℕ)
    (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) :
    jointKernelCoefficientMap R (𝟙 C) n b x = LinearMap.id := by
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  rfl

/-- Original coefficient maps compose on the actual joint kernel in source-first order. -/
theorem jointKernelCoefficientMap_comp {C D E : ModuleCat.{c} R} (f : C ⟶ D) (g : D ⟶ E)
    (n : ℕ) (b : Module.Basis (Fin n) R M) (x : M →ₗ[R] R) :
    jointKernelCoefficientMap R (f ≫ g) n b x =
      (jointKernelCoefficientMap R g n b x).comp (jointKernelCoefficientMap R f n b x) := by
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  rfl

/-- Generator determinants and arbitrary coefficient maps form the same actual kernel square. -/
theorem jointKernelGeneratorMap_coefficient {C D : ModuleCat.{c} R} (f : C ⟶ D)
    (n : ℕ) (b : Module.Basis (Fin n) R M) (d : Module.Basis (Fin n) R N)
    (x : M →ₗ[R] R) (y : N →ₗ[R] R) (a : M →ₗ[R] N) (hxy : y.comp a = x) :
    (jointKernelCoefficientMap.{u, w, v, h, c} R f n d y).comp
        (jointKernelGeneratorMap R C n b d x y a hxy) =
      (jointKernelGeneratorMap R D n b d x y a hxy).comp
        (jointKernelCoefficientMap R f n b x) := by
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  simp only [LinearMap.comp_apply, jointKernelCoefficientMap_val, jointKernelGeneratorMap_val]
  exact map_smul f.hom _ _

end KoszulComplex
