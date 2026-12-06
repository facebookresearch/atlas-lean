/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricNormalizationAlgebra
public import MathlibExt.Algebra.Homology.Hochschild.CoefficientMapFunctoriality
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricPairingNaturality

/-!
# Naturality of the symmetric Hochschild normalization section

Let k be a commutative ring, A and B commutative k-algebras, and M and N compatible
coefficient modules. A unital algebra map g and a k-linear map f satisfying
f(a · m) = g(a) · f(m) induce the existing raw and normalized coefficient maps.
The Dold–Kan projector, its homotopy components, and its section commute with these maps.
The section square is strict: it follows from projector naturality and the surjectivity
of factorwise normalization, without choosing a splitting of A → A/(k · 1).

The final constructions admit independently sized coefficient modules. They lift the
coefficients to a common carrier height and reuse the existing simplicial coefficient map.
No flatness or projectivity hypothesis is required.

For Hochschild normalization and its natural contracting homotopy, see J.-L. Loday,
*Cyclic Homology*, second edition, §1.1.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct Simplicial

universe u v v' v'' w w' w'' z

namespace ModuleCat.Algebra.Hochschild.Symmetric

section CommonCoefficientHeight

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type v'} [CommRing B] [Algebra k B]
  {M N : Type (max u v v' z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module B N]
  [SMulCommClass k A M] [SMulCommClass k B N]
  [IsScalarTower k A M] [IsScalarTower k B N]

/-- The concrete Dold–Kan projector commutes with a compatible change of algebra and
coefficient. In degree n, the change map is f ⊗ g^{⊗n}. -/
theorem rawNativeNormalizationProjector_map_apply (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ)
    (x : M ⊗[k] TensorPower k n A) :
    rawNativeNormalizationProjector k B N n
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x) =
      ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n
        (rawNativeNormalizationProjector k A M n x) := by
  have h := AlgebraicTopology.DoldKan.PInfty_f_naturality n
    (coefficientBarMap.{u, v, v', z} g f hf)
  rw [coefficientBarMap_app_mk] at h
  have hc := congrArg
    (fun φ => (coefficientBarObjIso k A M n).inv ≫ φ ≫
      (coefficientBarObjIso k B N n).hom) h
  simp only [coefficientBarMapComponent, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    Category.comp_id] at hc
  have hx := ConcreteCategory.congr_hom hc x
  change rawNativeNormalizationProjector k B N n
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x) =
    ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n
      (rawNativeNormalizationProjector k A M n x) at hx
  exact hx

/-- The raw coefficient chain map commutes with the transported normalization projector
as a chain-map square. -/
@[reassoc]
theorem rawNativeNormalizationProjectorComplex_naturality
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    coefficientChainMap.{u, v, v', z} g f hf ≫
        rawNativeNormalizationProjectorComplex k B N =
      rawNativeNormalizationProjectorComplex k A M ≫
        coefficientChainMap.{u, v, v', z} g f hf := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change rawNativeNormalizationProjector k B N n
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x) =
    ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n
      (rawNativeNormalizationProjector k A M n x)
  exact rawNativeNormalizationProjector_map_apply g f hf n x

/-- Every component of the normalization homotopy is natural. The degree-n change map
followed by h^B_{n,m} equals h^A_{n,m} followed by the degree-m change map. -/
theorem rawNativeNormalizationHomotopyComponent_map_apply
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n m : ℕ)
    (x : M ⊗[k] TensorPower k n A) :
    ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f m
        (rawNativeNormalizationHomotopyComponent k A M n m x) =
      rawNativeNormalizationHomotopyComponent k B N n m
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x) := by
  have h := AlgebraicTopology.DoldKan.homotopyPInftyToId_hom_naturality n m
    (coefficientBarMap.{u, v, v', z} g f hf)
  rw [coefficientBarMap_app_mk, coefficientBarMap_app_mk] at h
  have hc := congrArg
    (fun φ => (coefficientBarObjIso k A M n).inv ≫ φ ≫
      (coefficientBarObjIso k B N m).hom) h
  simp only [coefficientBarMapComponent, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    Category.comp_id] at hc
  have hx := ConcreteCategory.congr_hom hc x
  change ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f m
      (rawNativeNormalizationHomotopyComponent k A M n m x) =
    rawNativeNormalizationHomotopyComponent k B N n m
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x) at hx
  exact hx

/-- The canonical Dold–Kan section commutes strictly with algebra and coefficient changes.
The source normalization projection is an epimorphism, so its projector square determines
the section square. -/
@[reassoc]
theorem normalizationInverse_coefficientMap (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    normalizedCoefficientMap.{u, v, v', z} g f hf ≫
        (normalizationHomotopyEquiv k B N).inv =
      (normalizationHomotopyEquiv k A M).inv ≫
        coefficientChainMap.{u, v, v', z} g f hf := by
  letI : Epi (normalizationProjection k A M) := by
    letI : Module Aᵐᵒᵖ M := Module.oppositeOfCommutingAction A M
    letI : SMulCommClass A Aᵐᵒᵖ M :=
      Module.oppositeOfCommutingAction_actionsComm A M
    letI : SMulCommClass k Aᵐᵒᵖ M :=
      Module.oppositeOfCommutingAction_smulComm A M (R := k)
    letI : IsScalarTower k Aᵐᵒᵖ M :=
      Module.oppositeOfCommutingAction_isScalarTower A M (R := k)
    exact ModuleCat.Algebra.Hochschild.normalizationProjection_epi k A M
  apply (cancel_epi (normalizationProjection k A M)).mp
  calc
    normalizationProjection k A M ≫
        (normalizedCoefficientMap.{u, v, v', z} g f hf ≫
          (normalizationHomotopyEquiv k B N).inv) =
        (coefficientChainMap.{u, v, v', z} g f hf ≫
          normalizationProjection k B N) ≫
            (normalizationHomotopyEquiv k B N).inv := by
      rw [← Category.assoc, normalizationProjection_coefficientMap]
    _ = coefficientChainMap.{u, v, v', z} g f hf ≫
        rawNativeNormalizationProjectorComplex k B N := by
      rw [Category.assoc, normalizationProjection_inverse_eq_rawNativeProjector]
    _ = rawNativeNormalizationProjectorComplex k A M ≫
        coefficientChainMap.{u, v, v', z} g f hf :=
      rawNativeNormalizationProjectorComplex_naturality g f hf
    _ = normalizationProjection k A M ≫
        ((normalizationHomotopyEquiv k A M).inv ≫
          coefficientChainMap.{u, v, v', z} g f hf) := by
      rw [← Category.assoc, normalizationProjection_inverse_eq_rawNativeProjector]

/-- The normalized coefficient chain map applies the induced algebra quotient map to each
tail. This identifies the native quotient construction with the concrete tensor formula. -/
theorem normalizedCoefficientMap_f (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    (normalizedCoefficientMap.{u, v, v', z} g f hf).f n =
      ModuleCat.ofHom
        (ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap
          g.toLinearMap f g.map_one n) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := algebraNormalizationLevelMap_surjective k A M n y
  have h := ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f n)
      (normalizationProjection_coefficientMap.{u, v, v', z} g f hf)) x
  simp only [HomologicalComplex.comp_f, nativeNormalizationProjection_f,
    coefficientChainMap_f, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply] at h
  have hq := DFunLike.congr_fun
    (ModuleCat.Algebra.Hochschild.normalizationLevelMap_naturality
      g.toLinearMap f g.map_one n) x
  change ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap
      g.toLinearMap f g.map_one n (algebraNormalizationLevelMap k A M n x) =
    algebraNormalizationLevelMap k B N n
      (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x) at hq
  exact h.trans hq.symm

/-- On a normalized tensor word, a change map sends m ⊗ [a₁] ⊗ ⋯ ⊗ [aₙ] to
f(m) ⊗ [g(a₁)] ⊗ ⋯ ⊗ [g(aₙ)]. -/
theorem normalizedCoefficientMap_f_tprod (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) (m : M) (a : Fin n → A) :
    ((normalizedCoefficientMap.{u, v, v', z} g f hf).f n).hom
        (m ⊗ₜ[k] PiTensorProduct.tprod k
          (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i))) =
      f m ⊗ₜ[k] PiTensorProduct.tprod k
        (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k B).mkQ (g (a i))) := by
  rw [normalizedCoefficientMap_f]
  exact ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap_tmul_tprod
    g.toLinearMap f g.map_one n m a

end CommonCoefficientHeight

section IndependentCoefficientHeights

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type v'} [CommRing B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N]
  [SMulCommClass k B N] [IsScalarTower k B N]

/-- The symmetric raw coefficient map with independent algebra and coefficient universes.
Both coefficients are lifted to max(u,v,v′,w,w′,z), and the tensor tails remain over k. -/
def coefficientChainMapAt (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    chainComplex k A (ULift.{max u v v' w w' z} M) ⟶
      chainComplex k B (ULift.{max u v v' w w' z} N) :=
  coefficientChainMap.{u, v, v', max w w' z} g
    (show ULift.{max u v v' w w' z} M →ₗ[k]
      ULift.{max u v v' w w' z} N from ModuleCat.Algebra.Hochschild.liftLinearMap f)
    (fun a m => congrArg ULift.up (hf a m.down))

/-- The corresponding normalized coefficient map at the same common height. It is induced
by the existing simplicial change map and the quotient by degeneracies. -/
def normalizedCoefficientMapAt (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    normalizedChainComplex k A (ULift.{max u v v' w w' z} M) ⟶
      normalizedChainComplex k B (ULift.{max u v v' w w' z} N) :=
  normalizedCoefficientMap.{u, v, v', max w w' z} g
    (show ULift.{max u v v' w w' z} M →ₗ[k]
      ULift.{max u v v' w w' z} N from ModuleCat.Algebra.Hochschild.liftLinearMap f)
    (fun a m => congrArg ULift.up (hf a m.down))

/-- Normalization commutes with the independent-universe coefficient map. -/
@[reassoc]
theorem normalizationProjection_coefficientMapAt (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    normalizationProjection k A (ULift.{max u v v' w w' z} M) ≫
        normalizedCoefficientMapAt.{u, v, v', w, w', z} g f hf =
      coefficientChainMapAt.{u, v, v', w, w', z} g f hf ≫
        normalizationProjection k B (ULift.{max u v v' w w' z} N) :=
  normalizationProjection_coefficientMap.{u, v, v', max w w' z} g
    (show ULift.{max u v v' w w' z} M →ₗ[k]
      ULift.{max u v v' w w' z} N from ModuleCat.Algebra.Hochschild.liftLinearMap f)
    (fun a m => congrArg ULift.up (hf a m.down))

/-- The raw change map at the common height retains the original coefficient and algebra
values on every tensor word. -/
theorem coefficientChainMapAt_f_tprod (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) (m : M) (a : Fin n → A) :
    ((coefficientChainMapAt.{u, v, v', w, w', z} g f hf).f n).hom
        (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      ULift.up (f m) ⊗ₜ[k] PiTensorProduct.tprod k (fun i => g (a i)) := by
  change ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom
    (ModuleCat.Algebra.Hochschild.liftLinearMap f) n
      (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k a) = _
  rw [ModuleCat.Algebra.Hochschild.linearMap_tprod]
  rfl

/-- The normalized common-height map applies f and the induced unit-quotient map on
normalized representatives, even when M and N have different original universes. -/
theorem normalizedCoefficientMapAt_f_tprod (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) (m : M) (a : Fin n → A) :
    ((normalizedCoefficientMapAt.{u, v, v', w, w', z} g f hf).f n).hom
        (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k
          (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i))) =
      ULift.up (f m) ⊗ₜ[k] PiTensorProduct.tprod k
        (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k B).mkQ (g (a i))) := by
  exact normalizedCoefficientMap_f_tprod.{u, v, v', max w w' z} g
    (show ULift.{max u v v' w w' z} M →ₗ[k]
      ULift.{max u v v' w w' z} N from ModuleCat.Algebra.Hochschild.liftLinearMap f)
    (fun a m => congrArg ULift.up (hf a m.down)) n (ULift.up m) a

/-- The independent-universe normalized change map commutes strictly with the canonical
section of normalization. -/
@[reassoc]
theorem normalizationInverse_coefficientMapAt (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    normalizedCoefficientMapAt.{u, v, v', w, w', z} g f hf ≫
        (normalizationHomotopyEquiv k B (ULift.{max u v v' w w' z} N)).inv =
      (normalizationHomotopyEquiv k A (ULift.{max u v v' w w' z} M)).inv ≫
        coefficientChainMapAt.{u, v, v', w, w', z} g f hf :=
  normalizationInverse_coefficientMap.{u, v, v', max w w' z} g
    (show ULift.{max u v v' w w' z} M →ₗ[k]
      ULift.{max u v v' w w' z} N from ModuleCat.Algebra.Hochschild.liftLinearMap f)
    (fun a m => congrArg ULift.up (hf a m.down))

/-- The projector square is natural at every additional common lift height. -/
@[reassoc]
theorem rawNativeNormalizationProjectorComplex_naturalityAt
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) :
    coefficientChainMapAt.{u, v, v', w, w', z} g f hf ≫
        rawNativeNormalizationProjectorComplex k B (ULift.{max u v v' w w' z} N) =
      rawNativeNormalizationProjectorComplex k A (ULift.{max u v v' w w' z} M) ≫
        coefficientChainMapAt.{u, v, v', w, w', z} g f hf :=
  rawNativeNormalizationProjectorComplex_naturality.{u, v, v', max w w' z} g
    (show ULift.{max u v v' w w' z} M →ₗ[k]
      ULift.{max u v v' w w' z} N from ModuleCat.Algebra.Hochschild.liftLinearMap f)
    (fun a m => congrArg ULift.up (hf a m.down))

/-- The homotopy square is natural componentwise at the common carrier height. -/
theorem rawNativeNormalizationHomotopyComponent_naturalityAt
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n m : ℕ)
    (x : ULift.{max u v v' w w' z} M ⊗[k] TensorPower k n A) :
    ((coefficientChainMapAt.{u, v, v', w, w', z} g f hf).f m).hom
        (rawNativeNormalizationHomotopyComponent k A
          (ULift.{max u v v' w w' z} M) n m x) =
      rawNativeNormalizationHomotopyComponent k B
        (ULift.{max u v v' w w' z} N) n m
          (((coefficientChainMapAt.{u, v, v', w, w', z} g f hf).f n).hom x) :=
  rawNativeNormalizationHomotopyComponent_map_apply.{u, v, v', max w w' z} g
    (show ULift.{max u v v' w w' z} M →ₗ[k]
      ULift.{max u v v' w w' z} N from ModuleCat.Algebra.Hochschild.liftLinearMap f)
    (fun a m => congrArg ULift.up (hf a m.down)) n m x

end IndependentCoefficientHeights

section IdentityAndComposition

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- Identity algebra and coefficient maps give the raw identity at every extra lift height. -/
@[simp]
theorem coefficientChainMapAt_id :
    coefficientChainMapAt.{u, v, v, w, w, z} (AlgHom.id k A)
        (LinearMap.id : M →ₗ[k] M) (fun _ _ => rfl) =
      𝟙 (chainComplex k A (ULift.{max u v w z} M)) := by
  have hid : (show ULift.{max u v w z} M →ₗ[k] ULift.{max u v w z} M from
      ModuleCat.Algebra.Hochschild.liftLinearMap (LinearMap.id : M →ₗ[k] M)) =
      LinearMap.id := by
    ext m
    cases m
    rfl
  unfold coefficientChainMapAt
  rw [hid]
  exact coefficientChainMap_id

/-- Identity algebra and coefficient maps give the normalized identity at the same height. -/
@[simp]
theorem normalizedCoefficientMapAt_id :
    normalizedCoefficientMapAt.{u, v, v, w, w, z} (AlgHom.id k A)
        (LinearMap.id : M →ₗ[k] M) (fun _ _ => rfl) =
      𝟙 (normalizedChainComplex k A (ULift.{max u v w z} M)) := by
  have hid : (show ULift.{max u v w z} M →ₗ[k] ULift.{max u v w z} M from
      ModuleCat.Algebra.Hochschild.liftLinearMap (LinearMap.id : M →ₗ[k] M)) =
      LinearMap.id := by
    ext m
    cases m
    rfl
  unfold normalizedCoefficientMapAt
  rw [hid]
  exact normalizedCoefficientMap_id

variable {B : Type v'} [CommRing B] [Algebra k B]
  {C : Type v''} [CommRing C] [Algebra k C]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N]
  [SMulCommClass k B N] [IsScalarTower k B N]
  {P : Type w''} [AddCommGroup P] [Module k P] [Module C P]
  [SMulCommClass k C P] [IsScalarTower k C P]

/-- Raw change maps compose at one common height containing all three independently
sized algebras and coefficient modules. The compatibility proof is the composed action law. -/
theorem coefficientChainMapAt_comp (g : A →ₐ[k] B) (h : B →ₐ[k] C)
    (f : M →ₗ[k] N) (f' : N →ₗ[k] P)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (hf' : ∀ b n, f' (b • n) = h b • f' n) :
    coefficientChainMapAt.{u, v, v', w, w', max u v v' v'' w w' w'' z} g f hf ≫
        coefficientChainMapAt.{u, v', v'', w', w'', max u v v' v'' w w' w'' z} h f' hf' =
      coefficientChainMapAt.{u, v, v'', w, w'', max u v v' v'' w w' w'' z}
        (h.comp g) (f'.comp f)
          (fun a m => (congrArg f' (hf a m)).trans (hf' (g a) (f m))) := by
  let F : ULift.{max u v v' v'' w w' w'' z} M →ₗ[k]
      ULift.{max u v v' v'' w w' w'' z} N := ModuleCat.Algebra.Hochschild.liftLinearMap f
  let F' : ULift.{max u v v' v'' w w' w'' z} N →ₗ[k]
      ULift.{max u v v' v'' w w' w'' z} P := ModuleCat.Algebra.Hochschild.liftLinearMap f'
  have hF : ∀ a m, F (a • m) = g a • F m :=
    fun a m => congrArg ULift.up (hf a m.down)
  have hF' : ∀ b n, F' (b • n) = h b • F' n :=
    fun b n => congrArg ULift.up (hf' b n.down)
  have hcomp : F'.comp F = (show ULift.{max u v v' v'' w w' w'' z} M →ₗ[k]
      ULift.{max u v v' v'' w w' w'' z} P from
        ModuleCat.Algebra.Hochschild.liftLinearMap (f'.comp f)) := by
    ext m
    rfl
  simpa only [coefficientChainMapAt, ← hcomp, F, F'] using
    coefficientChainMap_comp g h F F' hF hF'

/-- The normalized change maps have the same composition coherence, using the existing
simplicial quotient functor and its native coefficient-map composition law. -/
theorem normalizedCoefficientMapAt_comp (g : A →ₐ[k] B) (h : B →ₐ[k] C)
    (f : M →ₗ[k] N) (f' : N →ₗ[k] P)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (hf' : ∀ b n, f' (b • n) = h b • f' n) :
    normalizedCoefficientMapAt.{u, v, v', w, w', max u v v' v'' w w' w'' z} g f hf ≫
        normalizedCoefficientMapAt.{u, v', v'', w', w'', max u v v' v'' w w' w'' z} h f' hf' =
      normalizedCoefficientMapAt.{u, v, v'', w, w'', max u v v' v'' w w' w'' z}
        (h.comp g) (f'.comp f)
          (fun a m => (congrArg f' (hf a m)).trans (hf' (g a) (f m))) := by
  let F : ULift.{max u v v' v'' w w' w'' z} M →ₗ[k]
      ULift.{max u v v' v'' w w' w'' z} N := ModuleCat.Algebra.Hochschild.liftLinearMap f
  let F' : ULift.{max u v v' v'' w w' w'' z} N →ₗ[k]
      ULift.{max u v v' v'' w w' w'' z} P := ModuleCat.Algebra.Hochschild.liftLinearMap f'
  have hF : ∀ a m, F (a • m) = g a • F m :=
    fun a m => congrArg ULift.up (hf a m.down)
  have hF' : ∀ b n, F' (b • n) = h b • F' n :=
    fun b n => congrArg ULift.up (hf' b n.down)
  have hcomp : F'.comp F = (show ULift.{max u v v' v'' w w' w'' z} M →ₗ[k]
      ULift.{max u v v' v'' w w' w'' z} P from
        ModuleCat.Algebra.Hochschild.liftLinearMap (f'.comp f)) := by
    ext m
    rfl
  simpa only [normalizedCoefficientMapAt, ← hcomp, F, F'] using
    normalizedCoefficientMap_comp g h F F' hF hF'

end IdentityAndComposition

end ModuleCat.Algebra.Hochschild.Symmetric
