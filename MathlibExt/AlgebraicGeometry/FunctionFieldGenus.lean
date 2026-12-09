/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Copyright 2026 Lean FRO, LLC.
Authors: Junyan Xu
Portions adapted from `LeanEval/AlgebraicGeometry/Faltings.lean` (leanprover/lean-eval,
revision `38361be884302c7edce1908c4aef8296eb2cb27e`, problem `faltings`, submitted by
Junyan Xu). The scalar tower and quotient are realized using the principal embedding.
-/

module

public import MathlibExt.AlgebraicGeometry.FunctionFieldPlaces
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The adelic genus of a function field

The diagonal embedding of a finite extension of `K(t)` makes the restricted product an algebra
over the function field. We follow LeanEval in taking the dimension over the **given** `K` of
the quotient by the integral and principal adeles. When `K` is the full constant field this is
Stichtenoth's classical genus formula (*Algebraic Function Fields and Codes*, second edition,
Definition 1.5.3 and Corollary 1.5.5). Over a proper subfield of the constants, the dimension
over `K` need not be the classical genus. No full-constant-field hypothesis is imposed here.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.FaltingsWanted.AlgebraicGeometry.Faltings

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

open scoped RestrictedProduct
open RestrictedProduct

set_option linter.dupNamespace false in
/-- **Base-field algebra on the adeles.** For a field extension `F/K`, the scalar map sends
`c : K` to the constant adele with value `algebraMap K F c` at every place.

Source: LeanEval, problem `faltings` (revision `38361be`). -/
instance instAlgebraAdele_1 : Algebra K (Adele K F) where
  __ := RestrictedProduct.instModuleCoeOfSMulMemClass ..
  algebraMap.toFun x := ⟨fun _ ↦ algebraMap K F x, .of_forall fun _ ↦ algebraMap_mem ..⟩
  algebraMap.map_one' := by ext; exact (algebraMap K F).map_one
  algebraMap.map_mul' _ _ := by ext; exact (algebraMap K F).map_mul ..
  algebraMap.map_add' _ _ := by ext; exact (algebraMap K F).map_add ..
  algebraMap.map_zero' := by ext; exact (algebraMap K F).map_zero
  commutes' _ _ := mul_comm ..
  smul_def' _ _ := by ext; apply Algebra.smul_def

set_option linter.dupNamespace false in
/-- **Scalar tower on the adeles.** For a finite extension `F/K(t)`, the base-field action,
field action and multiplication on `Adele K F` form the tower `K → F → Adele K F`, where the
second map sends a field element to its principal adele.

Source: LeanEval, problem `faltings` (revision `38361be`). -/
instance instIsScalarTowerAdele [BundledFunctionField K F] :
    IsScalarTower K F (Adele K F) :=
  .of_algebraMap_eq fun _ ↦ rfl

set_option linter.dupNamespace false in
/-- **Integral adeles.** Let $F$ be a field and $K$ a field with $F$ a $K$-algebra. The integral
adeles $\mathcal{A}_F(0)$ form the $K$-subspace of the adele ring $\mathcal{A}_F$ of $F/K$
consisting of the adeles $\alpha = (\alpha_P)_P$ whose coordinate $\alpha_P$ lies in the
valuation ring $\mathcal{O}_P$ of $P$ for every place $P$ of $F/K$.

Source: Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Definition 1.5.3. -/
def integralAdele : Submodule K (Adele K F) where
  carrier := {x | ∀ v, x v ∈ v}
  add_mem' h₁ h₂ v := add_mem (h₁ v) (h₂ v)
  zero_mem' _ := zero_mem _
  smul_mem' _ _ h v := v.smul_mem (h v) _

set_option linter.dupNamespace false in
/-- **Membership in the integral adeles.** For a field extension `F/K`, an adele `x` belongs to
`integralAdele K F` if and only if `x v ∈ v` at every place `v` of `F/K`.

Source: derived here. -/
@[simp] theorem mem_integralAdele {K F : Type*} [Field K] [Field F] [Algebra K F]
    {x : Adele K F} : x ∈ integralAdele K F ↔ ∀ v, x v ∈ v := Iff.rfl

set_option linter.dupNamespace false in
/-- **Adelic genus over the chosen base field.** For a finite extension $F/K(t)$, take the
$K$-dimension of the adelic class space $\mathcal A_F/(\mathcal A_F(0)+F)$, with $F$ embedded
diagonally. This is the LeanEval convention. It gives the classical function-field genus when
$K$ is the full constant field (Stichtenoth, Corollary 1.5.5); it need not do so for smaller
$K$. The natural-valued finite rank is zero for an infinite-dimensional quotient.

Source: leanprover/lean-eval, revision 38361be, problem `faltings`. -/
noncomputable def genus [BundledFunctionField K F] : ℕ :=
  Module.finrank K
    (Adele K F ⧸ integralAdele K F ⊔ (IsScalarTower.toAlgHom K F _).toLinearMap.range)

set_option linter.dupNamespace false in
/-- **Adelic dimension formula over the chosen base.** The LeanEval genus of $F/K$ equals the
$K$-finrank of the adeles modulo the sum of the integral adeles and the principal image of $F$.
The formula is unconditional for this convention: neither this identity nor its comparison with
the index of specialty changes the scalar field to the field of constants. The classical genus
formula uses that full constant field (Stichtenoth, Corollary 1.5.5).

Source: leanprover/lean-eval, revision 38361be, problem `faltings`. -/
theorem genus_eq [BundledFunctionField K F] :
    genus K F = Module.finrank K
      (Adele K F ⧸ integralAdele K F ⊔ (IsScalarTower.toAlgHom K F _).toLinearMap.range) := rfl

end MathlibExt.AlgebraicGeometry.FaltingsWanted.AlgebraicGeometry.Faltings
