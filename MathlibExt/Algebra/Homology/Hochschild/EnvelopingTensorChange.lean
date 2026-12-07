/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.AdjacentBarAlgebraMaps
public import MathlibExt.Algebra.Homology.Hochschild.EnvelopingCoefficient
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.Along
public import MathlibExt.Algebra.Category.ModuleCat.RingHomInduction.Adjunction

/-!
# Enveloping tensor changes and the induction mate

A map `g : A →ₐ[k] B` induces `g ⊗ gᵐᵒᵖ` on the enveloping algebras.
An equivariant bimodule map induces the existing balanced tensor transformation
after scalar restriction. Its factorization through induction is obtained from
the actual induction–restriction unit and the adjunction mate of the left-module
map. This factorization uses neither coefficient flatness nor exact induction.

Both algebras and both coefficients have independent universes. The coefficients
are lifted to one tensor target world, and the left-module world independently
contains both enveloping algebras.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct

universe u v v' w w' z

namespace ModuleCat.Algebra.Hochschild.AdjacentBar

variable (k : Type u) [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {B : Type v'} [Ring B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N] [Module Bᵐᵒᵖ N]
  [SMulCommClass B Bᵐᵒᵖ N] [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]

/-- Bimodule equivariance implies equivariance for the existing right enveloping
action `m · (a ⊗ op(b)) = b · m · a`, under the native tensor algebra map. -/
theorem coefficientMap_enveloping_equivariant (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ a m, f (a • m) = g a • f m)
    (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m) :
    letI := EnvelopingCoefficient.rightEnvelopingModule k A M
    letI := EnvelopingCoefficient.rightEnvelopingModule k B N
    ∀ (e : EnvelopingAlgebra k A) (m : M),
      f (MulOpposite.op e • m) =
        MulOpposite.op (Algebra.TensorProduct.map g g.op e) • f m := by
  letI := EnvelopingCoefficient.rightEnvelopingModule k A M
  letI := EnvelopingCoefficient.rightEnvelopingModule k B N
  intro e
  induction e using TensorProduct.inductionOn with
  | tmul a b =>
      intro m
      change f (EnvelopingCoefficient.rightEnvelopingAction k A M
        (MulOpposite.op (a ⊗ₜ[k] b)) m) =
        EnvelopingCoefficient.rightEnvelopingAction k B N
          (MulOpposite.op (Algebra.TensorProduct.map g g.op (a ⊗ₜ[k] b))) (f m)
      rw [Algebra.TensorProduct.map_tmul]
      change f (EnvelopingCoefficient.rightEnvelopingAction k A M
        (MulOpposite.op (a ⊗ₜ[k] MulOpposite.op b.unop)) m) =
        EnvelopingCoefficient.rightEnvelopingAction k B N
          (MulOpposite.op (g a ⊗ₜ[k] MulOpposite.op (g b.unop))) (f m)
      rw [EnvelopingCoefficient.rightEnvelopingAction_tmul,
        EnvelopingCoefficient.rightEnvelopingAction_tmul, hr, hl]
  | add e e' he he' =>
      intro m
      change f (EnvelopingCoefficient.rightEnvelopingAction k A M
        (MulOpposite.op (e + e')) m) =
        EnvelopingCoefficient.rightEnvelopingAction k B N
          (MulOpposite.op (Algebra.TensorProduct.map g g.op (e + e'))) (f m)
      simpa only [MulOpposite.op_add, map_add, LinearMap.add_apply] using
        congrArg₂ (· + ·) (he m) (he' m)

/-- The coefficient balanced tensor functor at an independently chosen
left-module height. It reuses the existing right enveloping representation. -/
def envelopingCoefficientTensorAt (A : Type v) [Ring A] [Algebra k A]
    (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] :
    ModuleCat.{max u v z} (EnvelopingAlgebra k A) ⥤ ModuleCat.{max u v w z} k := by
  letI := EnvelopingCoefficient.rightEnvelopingModule k A M
  exact ModuleCat.BalancedTensor.functor k (EnvelopingAlgebra k A) M

/-- The coefficient tensor functor at every left-module height is additive. -/
instance envelopingCoefficientTensorAt_additive :
    (envelopingCoefficientTensorAt.{u, v, w, z} k A M).Additive := by
  letI := EnvelopingCoefficient.rightEnvelopingModule k A M
  exact ModuleCat.BalancedTensor.additive k (EnvelopingAlgebra k A) M

local notation "EA" => EnvelopingAlgebra k A
local notation "EB" => EnvelopingAlgebra k B
local notation "MH" => ULift.{max u v v' w w' z} M
local notation "NH" => ULift.{max u v v' w w' z} N

variable (g : A →ₐ[k] B) (f : M →ₗ[k] N)
  (hl : ∀ a m, f (a • m) = g a • f m)
  (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)

local notation "σ" => Algebra.TensorProduct.map g g.op

/-- After restricting along the enveloping algebra map, balanced tensors change
the lifted coefficient by `f`. The ground ring and original coefficient worlds
are retained by the common-height lift. -/
def envelopingTensorChangeAt :
    ModuleCat.restrictScalars.{max u v v' z} σ.toRingHom ⋙
        envelopingCoefficientTensorAt.{u, v, max u v v' w w' z, max v' z} k A MH ⟶
      envelopingCoefficientTensorAt.{u, v', max u v v' w w' z, max v z} k B NH := by
  letI := EnvelopingCoefficient.rightEnvelopingModule k A MH
  letI := EnvelopingCoefficient.rightEnvelopingModule k B NH
  let fH : MH →ₗ[k] NH := ModuleCat.Algebra.Hochschild.liftLinearMap f
  have hlH : ∀ (a : A) (m : MH), fH (a • m) = g a • fH m := by
    intro a m
    exact congrArg ULift.up (hl a m.down)
  have hrH : ∀ (a : A) (m : MH),
      fH (MulOpposite.op a • m) = MulOpposite.op (g a) • fH m := by
    intro a m
    exact congrArg ULift.up (hr a m.down)
  exact ModuleCat.BalancedTensor.Along.natTrans k σ fH
    (coefficientMap_enveloping_equivariant k g fH hlH hrH)

local notation "U" => ModuleCat.restrictScalars.{max u v v' z} σ.toRingHom
local notation "L" => ModuleCat.induceScalars.{max u v, max u v', z} σ.toRingHom
local notation "F" =>
  envelopingCoefficientTensorAt.{u, v, max u v v' w w' z, max v' z} k A MH
local notation "G" =>
  envelopingCoefficientTensorAt.{u, v', max u v v' w w' z, max v z} k B NH
local notation "adj" =>
  ModuleCat.induceRestrictScalarsAdj.{max u v, max u v', z} σ.toRingHom
local notation "τ" => envelopingTensorChangeAt.{u, v, v', w, w', z} k g f hl hr

/-- On a pure balanced tensor after scalar restriction, the scalar-changing
transformation applies `f` to the coefficient and retains the left-module value. -/
theorem envelopingTensorChangeAt_mk
    (Y : ModuleCat.{max u v v' z} EB) (m : M) (y : Y) :
    letI := EnvelopingCoefficient.rightEnvelopingModule k A MH
    letI := EnvelopingCoefficient.rightEnvelopingModule k B NH
    (τ.app Y).hom
        (ModuleCat.BalancedTensor.Along.sourceMk k σ Y (ULift.up m) y) =
      ModuleCat.BalancedTensor.Along.targetMk k Y (ULift.up (f m)) y := by
  rfl

/-- For an arbitrary left enveloping module `X`, the induction unit followed by
the balanced coefficient transformation gives `F_M(X) → F_N(Ind X)`. -/
def inducedEnvelopingTensorChangeAt (X : ModuleCat.{max u v v' z} EA) :
    F.obj X ⟶ G.obj (L.obj X) :=
  F.map (adj.unit.app X) ≫ τ.app (L.obj X)

/-- The induction-unit tensor change is natural in the actual left-module map. -/
theorem inducedEnvelopingTensorChangeAt_naturality
    {X X' : ModuleCat.{max u v v' z} EA} (a : X ⟶ X') :
    F.map a ≫ inducedEnvelopingTensorChangeAt k g f hl hr X' =
      inducedEnvelopingTensorChangeAt k g f hl hr X ≫ G.map (L.map a) := by
  dsimp only [inducedEnvelopingTensorChangeAt]
  rw [← Category.assoc, ← F.map_comp, adj.unit.naturality, F.map_comp,
    Category.assoc, τ.naturality]

/-- For `a : X → Res Y`, the actual induction mate factors the scalar-changing
tensor map. This is a consequence of the adjunction unit and tensor naturality. -/
theorem envelopingTensorChangeAt_mate_factor
    (X : ModuleCat.{max u v v' z} EA) (Y : ModuleCat.{max u v v' z} EB)
    (a : X ⟶ U.obj Y) :
    F.map a ≫ τ.app Y =
      inducedEnvelopingTensorChangeAt k g f hl hr X ≫
        G.map ((adj.homEquiv X Y).symm a) := by
  let b := (adj.homEquiv X Y).symm a
  have hb : adj.unit.app X ≫ U.map b = a := by
    rw [← adj.homEquiv_unit]
    exact (adj.homEquiv X Y).apply_symm_apply a
  dsimp only [inducedEnvelopingTensorChangeAt]
  rw [Category.assoc, ← τ.naturality b, ← Category.assoc, ← F.map_comp, hb]

/-- Applying the coefficient transformation degreewise gives the scalar-changing
map on any chain complex of left target-enveloping modules. -/
def envelopingTensorChangeChainAt (Q : ChainComplex (ModuleCat.{max u v v' z} EB) ℕ) :
    ((U ⋙ F).mapHomologicalComplex (.down ℕ)).obj Q ⟶
      (G.mapHomologicalComplex (.down ℕ)).obj Q :=
  (NatTrans.mapHomologicalComplex τ (.down ℕ)).app Q

/-- The chain tensor changes commute with every actual target-resolution map. -/
theorem envelopingTensorChangeChainAt_naturality
    {Q Q' : ChainComplex (ModuleCat.{max u v v' z} EB) ℕ} (a : Q ⟶ Q') :
    ((U ⋙ F).mapHomologicalComplex (.down ℕ)).map a ≫
        envelopingTensorChangeChainAt k g f hl hr Q' =
      envelopingTensorChangeChainAt k g f hl hr Q ≫
        (G.mapHomologicalComplex (.down ℕ)).map a :=
  (NatTrans.mapHomologicalComplex τ (.down ℕ)).naturality a

/-- Scalar-changing tensor maps commute on homology with actual chain maps,
without assuming that tensoring preserves homology. -/
theorem envelopingTensorChangeChainAt_homology_naturality
    {Q Q' : ChainComplex (ModuleCat.{max u v v' z} EB) ℕ} (a : Q ⟶ Q') (n : ℕ) :
    HomologicalComplex.homologyMap
        (((U ⋙ F).mapHomologicalComplex (.down ℕ)).map a) n ≫
        HomologicalComplex.homologyMap (envelopingTensorChangeChainAt k g f hl hr Q') n =
      HomologicalComplex.homologyMap (envelopingTensorChangeChainAt k g f hl hr Q) n ≫
        HomologicalComplex.homologyMap
          ((G.mapHomologicalComplex (.down ℕ)).map a) n := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun b => HomologicalComplex.homologyMap b n)
      (envelopingTensorChangeChainAt_naturality k g f hl hr a)

end ModuleCat.Algebra.Hochschild.AdjacentBar
