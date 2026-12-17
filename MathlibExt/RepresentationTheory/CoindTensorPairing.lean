/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.CoindTensorProjection

/-!
# **The original pointwise tensor pairing of coinduced representations**

For \(H\le G\) and \(H\)-representations \(A,B\), the existing restriction tensor Iso
and two original counits give the native adjoint map
\(\operatorname{Coind}A\otimes\operatorname{Coind}B\to\operatorname{Coind}(A\otimes B)\).
Its actual group-coordinate reader is \(F\otimes K\mapsto(g\mapsto F(g)\otimes K(g))\).
The map is defined for every subgroup; no invertibility or preservation of arbitrary
products by tensor is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped TensorProduct

namespace Rep

universe u
variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)

/-- **The actual restricted coinduction pairing is the tensor of the original counits.**
The restriction tensor inverse is followed by \(\varepsilon_A\otimes\varepsilon_B\).

Source: derived here. -/
def coindTensorPairingAdjoint (A B : Rep.{u} k H) :
    res H.subtype (coind H.subtype A ⊗ coind H.subtype B) ⟶ A ⊗ B :=
  (resTensorIso H.subtype (coind H.subtype A) (coind H.subtype B)).inv ≫
    ((resCoindAdjunction.{u} k H.subtype).counit.app A ⊗ₘ
      (resCoindAdjunction.{u} k H.subtype).counit.app B)

/-- **The actual coinduction tensor pairing is the native adjoint of the counit pairing.**
It maps the original \(\operatorname{Coind}A\otimes\operatorname{Coind}B\) to
\(\operatorname{Coind}(A\otimes B)\).

Source: derived here. -/
def coindTensorPairing (A B : Rep.{u} k H) :
    coind H.subtype A ⊗ coind H.subtype B ⟶ coind H.subtype (A ⊗ B) :=
  resCoindHomEquiv.{u} H.subtype (coind H.subtype A ⊗ coind H.subtype B) (A ⊗ B)
    (coindTensorPairingAdjoint H A B)

/-- **The actual pairing satisfies its original adjunction counit equation.**
Restricting the original pointwise pairing and then applying \(\varepsilon_{A\otimes B}\)
recovers the given tensor of the two original counits.

Source: derived here. -/
theorem coindTensorPairing_counit (A B : Rep.{u} k H) :
    (resFunctor H.subtype).map (coindTensorPairing H A B) ≫
      (resCoindAdjunction.{u} k H.subtype).counit.app (A ⊗ B) =
        coindTensorPairingAdjoint H A B :=
  (resCoindHomEquiv.{u} H.subtype (coind H.subtype A ⊗ coind H.subtype B)
    (A ⊗ B)).symm_apply_apply (coindTensorPairingAdjoint H A B)

/-- **The actual restricted tensor pairing reads both original counits.**
On \(F\otimes K\), its value is \(F(1)\otimes K(1)\).

Source: derived here. -/
theorem coindTensorPairingAdjoint_tmul (A B : Rep.{u} k H)
    (f : coind H.subtype A) (g : coind H.subtype B) :
    (coindTensorPairingAdjoint H A B).hom (f ⊗ₜ[k] g) = f.val 1 ⊗ₜ[k] g.val 1 := by
  simpa only [coindTensorPairingAdjoint, hom_comp, Representation.IntertwiningMap.comp_apply,
    resTensorIso_inv_tmul, hom_tensorHom, Representation.IntertwiningMap.tensor_apply]

/-- **The actual coinduction tensor pairing is pointwise on original group coordinates.**
For all \(x\in G\), \(m(F\otimes K)(x)=F(x)\otimes K(x)\).

Source: derived here. -/
theorem coindTensorPairing_tmul_apply (A B : Rep.{u} k H)
    (f : coind H.subtype A) (g : coind H.subtype B) (x : G) :
    ((coindTensorPairing H A B).hom (f ⊗ₜ[k] g)).val x = f.val x ⊗ₜ[k] g.val x := by
  calc
    _ = (coindTensorPairingAdjoint H A B).hom
        ((coind H.subtype A ⊗ coind H.subtype B).ρ x (f ⊗ₜ[k] g)) := rfl
    _ = (((coind H.subtype A).ρ x f).val 1) ⊗ₜ[k]
        (((coind H.subtype B).ρ x g).val 1) := by
      simp only [tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul,
        coindTensorPairingAdjoint_tmul]
    _ = f.val x ⊗ₜ[k] g.val x := by
      change f.val (1 * x) ⊗ₜ[k] g.val (1 * x) = f.val x ⊗ₜ[k] g.val x
      rw [one_mul]

end Rep
