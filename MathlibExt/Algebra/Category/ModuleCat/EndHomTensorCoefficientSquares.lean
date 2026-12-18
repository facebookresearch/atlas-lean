/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Monoidal.Universe
public import MathlibExt.CategoryTheory.Preadditive.EndHomOperatorPowerSquares
public import MathlibExt.CategoryTheory.Preadditive.FunctorEnd
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Actual tensor-coefficient squares of End-Hom operators

For modules over an arbitrary commutative ring, the native functor tensoring
the target with N sends the original End value to its actual tensor End value.
A coefficient map N → N' gives the original natural tensor transformation,
whose End naturality produces an actual integer-linear Hom-operator square.

This construction uses the intrinsic kernel, range and quotient of each
actual tensor operator. It does not assert that tensoring a previously formed
kernel or short exact sequence preserves that object or exactness. No flatness
or small-ring hypothesis is required for these coefficient squares.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe uR vM

namespace MathlibExt.EndHomTensorCoefficient

variable {R : Type uR} [CommRing R] {X Y N N' N'' : ModuleCat.{max uR vM} R}

/-- **The actual tensor target End value.**
For an original \(e\in\operatorname{End}(Y)\), the End value on
\(Y\otimes_R N\) is the actual native tensor functor image of \(e\).

**Context.** The commutative ring universe and base module universe are
independent; the carrier is their normalized maximum. Native monoidal
additivity supplies the canonical End-ring map.

Source: derived here. -/
def tensorTargetEnd (N : ModuleCat.{max uR vM} R) (e : End Y) : End ((tensorRight N).obj Y) :=
  (tensorRight N).mapEndRingHom Y e

/-- **The actual tensor coefficient map gives a native target Hom transport.**
For \(u:N\to N'\), the integer-linear map sends \(f:X\to Y\otimes_R N\)
to \(f\gg\tau_u(Y)\), with the original native tensor natural transformation.

**Context.** This is native postcomposition on Hom groups, without
assuming a scalar-linear functor over a noncommutative End ring.

Source: derived here. -/
def coefficientHomMap (u : N ⟶ N') :
    (X ⟶ (tensorRight N).obj Y) →ₗ[ℤ] (X ⟶ (tensorRight N').obj Y) :=
  CategoryTheory.Linear.rightComp ℤ X (((tensoringRight (ModuleCat.{max uR vM} R)).map u).app Y)

/-- **Native tensor naturality is the actual coefficient End intertwining equation.**
One has \(e_N\gg\tau_u(Y)=\tau_u(Y)\gg e_{N'}\).

**Context.** The same original End value is mapped by the two native
tensor functors, and actual naturality retains the coefficient map \(u\).

Source: derived here. -/
theorem coefficientEnd_naturality (e : End Y) (u : N ⟶ N') :
    (tensorTargetEnd N e).asHom ≫ (((tensoringRight (ModuleCat.{max uR vM} R)).map u).app Y) =
      (((tensoringRight (ModuleCat.{max uR vM} R)).map u).app Y) ≫ (tensorTargetEnd N' e).asHom :=
  ((tensoringRight (ModuleCat.{max uR vM} R)).map u).naturality e.asHom

/-- **The actual coefficient Hom map intertwines the intrinsic tensor End-Hom operators.**
The equation is \(L_u\circ P_{e_N}=P_{e_{N'}}\circ L_u\).

**Context.** Native tensor End naturality proves this actual square;
neither coefficient flatness nor an expected kernel comparison is a premise.

Source: derived here. -/
theorem coefficientHomMap_operator_square (e : End Y) (u : N ⟶ N') :
    (coefficientHomMap (X := X) (Y := Y) u).comp (EndHom.postOperator X (tensorTargetEnd N e)) =
      (EndHom.postOperator X (tensorTargetEnd N' e)).comp
        (coefficientHomMap (X := X) (Y := Y) u) := by
  apply LinearMap.ext
  intro f
  change (f ≫ (tensorTargetEnd N e).asHom) ≫ _ = (f ≫ _) ≫ _
  rw [Category.assoc, coefficientEnd_naturality, ← Category.assoc]

/-- **The coefficient tensor Hom map preserves actual coefficient composition.**
For \(u:N\to N'\), \(v:N'\to N''\), one has
\(L_{uv}=L_v\circ L_u\) with the original coefficient composition order.

**Context.** The native tensoring functor preserves the actual maps,
and Hom postcomposition is integer-linear in the existing Hom groups.

Source: derived here. -/
theorem coefficientHomMap_comp (u : N ⟶ N') (v : N' ⟶ N'') :
    coefficientHomMap (X := X) (Y := Y) (u ≫ v) =
      (coefficientHomMap (X := X) (Y := Y) v).comp (coefficientHomMap u) := by
  apply LinearMap.ext
  intro f
  change f ≫ (((tensoringRight (ModuleCat.{max uR vM} R)).map (u ≫ v)).app Y) = _
  rw [Functor.map_comp] <;> exact (Category.assoc _ _ _).symm

/-- **The actual coefficient identity gives identity Hom transport.**
The map \(L_{1_N}\) is the original Hom identity.

**Context.** Native tensoring preserves the actual identity transformation;
no target or quotient is replaced by an expected identity chart.

Source: derived here. -/
@[simp] theorem coefficientHomMap_id :
    coefficientHomMap (X := X) (Y := Y) (𝟙 N) = LinearMap.id := by
  apply LinearMap.ext
  intro f
  change f ≫ (((tensoringRight (ModuleCat.{max uR vM} R)).map (𝟙 N)).app Y) = f
  rw [Functor.map_id] <;> exact Category.comp_id f

/-- **The actual coefficient Hom transport is additive in the coefficient map.**
For original \(u,v:N\to N'\), one has \(L_{u+v}=L_u+L_v\).

**Context.** Native monoidal preadditivity makes the actual tensoring
functor additive, and original Hom postcomposition preserves its sum.
No assignment-additivity or scalar-End-ring linearity is assumed.

Source: derived here. -/
theorem coefficientHomMap_add (u v : N ⟶ N') :
    coefficientHomMap (X := X) (Y := Y) (u + v) =
      coefficientHomMap u + coefficientHomMap v := by
  apply LinearMap.ext
  intro f
  change f ≫ (((tensoringRight (ModuleCat.{max uR vM} R)).map (u + v)).app Y) = _
  rw [Functor.map_add] <;> exact Preadditive.comp_add _ _ _

/-- **The original zero coefficient map gives zero Hom transport.**
The native postcomposition map satisfies \(L_0=0\).

**Context.** Native tensor additivity preserves the actual zero
coefficient map, and composition with its zero component is zero.

Source: derived here. -/
@[simp] theorem coefficientHomMap_zero :
    coefficientHomMap (X := X) (Y := Y) (0 : N ⟶ N') = 0 := by
  apply LinearMap.ext
  intro f
  change f ≫ (((tensoringRight (ModuleCat.{max uR vM} R)).map (0 : N ⟶ N')).app Y) = 0
  rw [Functor.map_zero] <;> exact comp_zero

/-- **The actual coefficient Hom assignment is an earned additive homomorphism.**
The map \(u\mapsto L_u\) is an additive group homomorphism from
\(\operatorname{Hom}_R(N,N')\) to the original integer-linear Hom-map group.

**Context.** Its zero and addition laws are proved from native tensor
preadditivity. The result requires no assumed assignment-additivity premise.

Source: derived here. -/
def coefficientHomAddMonoidHom :
    (N ⟶ N') →+ ((X ⟶ (tensorRight N).obj Y) →ₗ[ℤ] (X ⟶ (tensorRight N').obj Y)) where
  toFun := coefficientHomMap
  map_zero' := coefficientHomMap_zero
  map_add' := coefficientHomMap_add

/-- **Actual integer coefficient multiples retain the proved transport law.**
For \(z\in\mathbb Z\), \(u:N\to N'\), one has \(L_{zu}=zL_u\).

**Context.** This is the ordinary integer-multiple law of the actual
additive homomorphism constructed above, not an assumed coefficient assignment law.

Source: derived here. -/
theorem coefficientHomMap_zsmul (z : ℤ) (u : N ⟶ N') :
    coefficientHomMap (X := X) (Y := Y) (z • u) = z • coefficientHomMap u :=
  (coefficientHomAddMonoidHom (X := X) (Y := Y)).map_zsmul z u

end MathlibExt.EndHomTensorCoefficient
