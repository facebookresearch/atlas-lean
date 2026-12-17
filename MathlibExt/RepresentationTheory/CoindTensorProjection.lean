/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Coinduced
public import MathlibExt.RepresentationTheory.Rep.ResTensor

/-!
# **The original tensor projection into subgroup coinduction**

Let \(H\le G\), \(A\) be a \(G\)-representation, and \(B\) an \(H\)-representation.
Restriction's existing tensor Iso and the original counit give
\(\operatorname{Res}_H(A\otimes\operatorname{Coind}_H^G B)\to\operatorname{Res}_H A\otimes B\).
Its native adjoint is the actual map
\(A\otimes\operatorname{Coind}_H^G B\to\operatorname{Coind}_H^G(\operatorname{Res}_H A\otimes B)\).
The original coefficient reader is \(a\otimes F\mapsto(g\mapsto g a\otimes F(g))\).
No finite index, tensor-product preservation, or input projection Iso is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped TensorProduct

namespace Rep

universe u
variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)

/-- **The original restricted tensor map uses the existing counit.**
It is the restriction tensor inverse followed by \(1\otimes\varepsilon_B\),
from \(\operatorname{Res}_H(A\otimes\operatorname{Coind}B)\) to \(\operatorname{Res}_H A\otimes B\).

Source: derived here. -/
def coindTensorProjectionAdjoint (A : Rep.{u} k G) (B : Rep.{u} k H) :
    res H.subtype (A ⊗ coind H.subtype B) ⟶ res H.subtype A ⊗ B :=
  (resTensorIso H.subtype A (coind H.subtype B)).inv ≫
    (𝟙 (res H.subtype A) ⊗ₘ (resCoindAdjunction.{u} k H.subtype).counit.app B)

/-- **The actual coinduction tensor projection is the native adjoint of the restricted map.**
The original map is \(A\otimes\operatorname{Coind}B\to
\operatorname{Coind}(\operatorname{Res}_H A\otimes B)\).

Source: derived here. -/
def coindTensorProjection (A : Rep.{u} k G) (B : Rep.{u} k H) :
    A ⊗ coind H.subtype B ⟶ coind H.subtype (res H.subtype A ⊗ B) :=
  resCoindHomEquiv.{u} H.subtype (A ⊗ coind H.subtype B) (res H.subtype A ⊗ B)
    (coindTensorProjectionAdjoint H A B)

/-- **The actual projection satisfies its original adjunction counit equation.**
Restricting the original projection and then applying \(\varepsilon\) recovers
the given restricted tensor map \(\sigma^{-1}\gg(1\otimes\varepsilon_B)\).

Source: derived here. -/
theorem coindTensorProjection_counit (A : Rep.{u} k G) (B : Rep.{u} k H) :
    (resFunctor H.subtype).map (coindTensorProjection H A B) ≫
      (resCoindAdjunction.{u} k H.subtype).counit.app (res H.subtype A ⊗ B) =
        coindTensorProjectionAdjoint H A B :=
  (resCoindHomEquiv.{u} H.subtype (A ⊗ coind H.subtype B)
    (res H.subtype A ⊗ B)).symm_apply_apply (coindTensorProjectionAdjoint H A B)

/-- **The actual restricted tensor projection reads the original counit value.**
On \(a\otimes F\), its value is \(a\otimes F(1)\).

Source: derived here. -/
theorem coindTensorProjectionAdjoint_tmul (A : Rep.{u} k G) (B : Rep.{u} k H)
    (a : A) (f : coind H.subtype B) :
    (coindTensorProjectionAdjoint H A B).hom (a ⊗ₜ[k] f) = a ⊗ₜ[k] f.val 1 := by
  simpa only [coindTensorProjectionAdjoint, hom_comp, Representation.IntertwiningMap.comp_apply,
    resTensorIso_inv_tmul, hom_tensorHom, Representation.IntertwiningMap.tensor_apply]

/-- **The actual coinduction tensor projection has its original group-coordinate reader.**
For every \(g\in G\), \(p(a\otimes F)(g)=g a\otimes F(g)\).

Source: derived here. -/
theorem coindTensorProjection_tmul_apply (A : Rep.{u} k G) (B : Rep.{u} k H)
    (a : A) (f : coind H.subtype B) (g : G) :
    ((coindTensorProjection H A B).hom (a ⊗ₜ[k] f)).val g =
      A.ρ g a ⊗ₜ[k] f.val g := by
  calc
    _ = (coindTensorProjectionAdjoint H A B).hom
        ((A ⊗ coind H.subtype B).ρ g (a ⊗ₜ[k] f)) := rfl
    _ = A.ρ g a ⊗ₜ[k] (((coind H.subtype B).ρ g f).val 1) := by
      simp only [tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul,
        coindTensorProjectionAdjoint_tmul]
    _ = A.ρ g a ⊗ₜ[k] f.val g := by
      change A.ρ g a ⊗ₜ[k] f.val (1 * g) = A.ρ g a ⊗ₜ[k] f.val g
      rw [one_mul]

end Rep
