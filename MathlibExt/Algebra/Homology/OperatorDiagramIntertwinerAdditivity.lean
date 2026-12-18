/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorDiagramIntertwinerElementTransport

/-!
# Actual additive transport of constrained diagram coefficients

The actual natural maps intertwining two fixed operators form an additive
subgroup. Native kernel and cokernel transport define earned additive maps
on this subgroup; integer transport uses their ordinary map_zsmul laws.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F G : J ⥤ ModuleCat.{vM} R}

/-- **Actual operator intertwiners form an additive subgroup.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\).

For \(b:F\to F\) and \(c:G\to G\), put
\(I(b,c)=\{u:F\to G\mid bu=uc\}\). Preadditivity earns closure under
zero, addition and negation over any ring; no noncommutative \(R\)-linearity
of the natural-transformation category is asserted.

Source: derived here.
-/
def intertwinerGroup (b : F ⟶ F) (c : G ⟶ G) : AddSubgroup (F ⟶ G) where
  carrier := {u | b ≫ u = u ≫ c}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_setOf_eq, Preadditive.comp_add, Preadditive.add_comp, hu, hv]
  neg_mem' := by
    intro u hu
    simp only [Set.mem_setOf_eq, Preadditive.comp_neg, Preadditive.neg_comp, hu]

/-- **Native kernel transport is an earned additive map on actual intertwiners.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\).

For \(u\in I(b,c)\), define \(K(u)=\operatorname{kernel.map}(b,c,u,u)\).
The map \(I(b,c)\to\operatorname{Hom}(\ker b,\ker c)\) preserves zero and
addition by the original kernel inclusion, not an assumed coefficient additivity.

Source: derived here.
-/
def kernelIntertwinerAddMonoidHom (b : F ⟶ F) (c : G ⟶ G) :
    intertwinerGroup b c →+ (kernel b ⟶ kernel c) where
  toFun u := kernel.map b c u.val u.val u.property
  map_zero' := by
    apply (cancel_mono (kernel.ι c)).mp
    simp [kernel.map]
  map_add' u v := by
    apply (cancel_mono (kernel.ι c)).mp
    simp [kernel.map, Preadditive.comp_add, Preadditive.add_comp]

/-- **Native cokernel transport is an earned additive map on actual intertwiners.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\).

For \(u\in I(b,c)\), define \(C(u)=\operatorname{cokernel.map}(b,c,u,u)\).
The map \(I(b,c)\to\operatorname{Hom}(\operatorname{coker}b,\operatorname{coker}c)\)
is additive by the actual epic projection and its defining square.

Source: derived here.
-/
def cokernelIntertwinerAddMonoidHom (b : F ⟶ F) (c : G ⟶ G) :
    intertwinerGroup b c →+ (cokernel b ⟶ cokernel c) where
  toFun u := cokernel.map b c u.val u.val u.property
  map_zero' := by
    apply (cancel_epi (cokernel.π b)).mp
    simp [cokernel.map]
  map_add' u v := by
    apply (cancel_epi (cokernel.π b)).mp
    simp [cokernel.map, Preadditive.comp_add, Preadditive.add_comp]

/-- **Integer kernel coefficient transport uses the constructed additive map.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\).

For \(z\in\mathbb Z\) and \(u\in I(b,c)\), the original intertwiner
\(zu\) satisfies \(K(zu)=zK(u)\), on the native kernel objects.

Source: derived here.
-/
theorem kernelIntertwiner_zsmul (b : F ⟶ F) (c : G ⟶ G)
    (z : ℤ) (u : intertwinerGroup b c) :
    kernelIntertwinerAddMonoidHom b c (z • u) =
      z • kernelIntertwinerAddMonoidHom b c u :=
  map_zsmul (kernelIntertwinerAddMonoidHom b c) z u

/-- **Integer cokernel coefficient transport uses the constructed additive map.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\).

For \(z\in\mathbb Z\) and \(u\in I(b,c)\), the actual coefficient map
\(zu\) induces \(C(zu)=zC(u)\) on the original quotient classes.

Source: derived here.
-/
theorem cokernelIntertwiner_zsmul (b : F ⟶ F) (c : G ⟶ G)
    (z : ℤ) (u : intertwinerGroup b c) :
    cokernelIntertwinerAddMonoidHom b c (z • u) =
      z • cokernelIntertwinerAddMonoidHom b c u :=
  map_zsmul (cokernelIntertwinerAddMonoidHom b c) z u

end MathlibExt.OperatorDiagram
