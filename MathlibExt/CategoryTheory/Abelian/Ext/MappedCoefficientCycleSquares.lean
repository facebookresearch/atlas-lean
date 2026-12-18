/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientHomologyCokernel

/-!
# Original cycle and homology squares of actual coefficient complex maps

The actual concrete cycle maps retain identity and original complex-map
composition by their native middle-vector coordinates. An original commuting
square therefore gives actual cycle and homology squares, without assuming
either resulting square or any exactness of the coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y) (m : ℕ)

/-- **The actual original cycle identity is the native identity module map.**
For original coefficient complex `S`, source `r`, and degree `m`, `Z(𝟙 S)=𝟙 Z(S)`.

Source: the actual middle-vector cycle coordinate and original coefficient functor identity.
-/
theorem coefficientCycleMap_id (S : ShortComplex (CoefficientObstructionDiagram C A)) :
    coefficientCycleMap r (𝟙 S) m = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [coefficientCycleMap_apply_val]
  change ((coefficientFunctor r m).map (𝟙 S.X₂)).hom z.val = z.val
  rw [Functor.map_id] <;> rfl

/-- **The actual original cycle maps compose in the native module order.**
For original `b:S→T`, `c:T→U`, \(Z(cb)=Z(c)Z(b)\), on the actual cycle submodules.

Source: original middle-component composition and the actual coefficient functor map law.
-/
theorem coefficientCycleMap_comp
    {S T U : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (c : T ⟶ U) :
    coefficientCycleMap r (b ≫ c) m = coefficientCycleMap r b m ≫ coefficientCycleMap r c m := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [coefficientCycleMap_apply_val, coefficientCycleMap_apply_val, coefficientCycleMap_apply_val]
  change ((coefficientFunctor r m).map (b.τ₂ ≫ c.τ₂)).hom z.val =
    ((coefficientFunctor r m).map c.τ₂).hom (((coefficientFunctor r m).map b.τ₂).hom z.val)
  rw [Functor.map_comp] <;> rfl

variable {S T S' T' : ShortComplex (CoefficientObstructionDiagram C A)}
  (b : S ⟶ T) (b' : S' ⟶ T') (u : S ⟶ S') (v : T ⟶ T') (h : b ≫ v = u ≫ b')
include h

/-- **An actual original complex square induces the original concrete cycle-module square.**
For original `b,b',u,v` with `vb=b'u`, the actual cycle maps satisfy
\(Z(v)Z(b)=Z(b')Z(u)\), with no supplied cycle-square outcome.

Source: original complex-map equality and earned actual cycle composition.
-/
theorem coefficientCycleMap_square :
    coefficientCycleMap r b m ≫ coefficientCycleMap r v m =
      coefficientCycleMap r u m ≫ coefficientCycleMap r b' m := by
  rw [← coefficientCycleMap_comp, ← coefficientCycleMap_comp]
  exact congrArg (fun f : S ⟶ T' => coefficientCycleMap r f m) h

/-- **An actual original complex square induces the native coefficient homology square.**
For the same original `b,b',u,v`, \(H(v)H(b)=H(b')H(u)\) follows from native
functoriality on the original source square, not an assumed homology comparison.

Source: the actual native coefficient homology functor map-composition law.
-/
theorem coefficientHomologyMap_square :
    (coefficientHomologyFunctor r m).map b ≫ (coefficientHomologyFunctor r m).map v =
      (coefficientHomologyFunctor r m).map u ≫ (coefficientHomologyFunctor r m).map b' := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact (coefficientHomologyFunctor r m).congr_map h

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
