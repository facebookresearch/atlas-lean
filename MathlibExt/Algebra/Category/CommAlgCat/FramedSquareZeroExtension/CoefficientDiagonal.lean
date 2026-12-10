/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerSum
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Pushout
public import Mathlib.Algebra.Algebra.Prod

/-!
# The coefficient diagonal into a binary Baer sum

The canonical maps from an extension to its two coefficient pushouts have the
same projection to the base algebra. Pairing them therefore gives an algebra
map into the binary Baer fiber. Its composition with the anti-diagonal quotient
has kernel framing equal to the sum of the two coefficient maps.

The construction uses the actual fiber, quotient and kernel framing. It requires
neither an algebra section nor surjectivity of either coefficient map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N : ModuleCat.{u} ↥S}

/-- Pair the two canonical coefficient maps into the actual binary Baer fiber. -/
def coefficientDiagonalFiber (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) :
    ↥e.E →ₐ[k] ↥((e.pushout φ).baerFiber (e.pushout ψ)) :=
  ((e.pushoutRelativeHom φ).hom.hom.prod (e.pushoutRelativeHom ψ).hom.hom).codRestrict
    ((e.pushout φ).baerFiber (e.pushout ψ)) (fun a => by
      change (e.pushout φ).proj.hom ((e.pushoutRelativeHom φ).hom a) =
        (e.pushout ψ).proj.hom ((e.pushoutRelativeHom ψ).hom a)
      exact ((e.pushoutRelativeHom φ).map_proj a).trans
        ((e.pushoutRelativeHom ψ).map_proj a).symm)

/-- The first fiber coordinate is the first canonical coefficient map. -/
@[simp]
theorem coefficientDiagonalFiber_fst (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) (a : ↥e.E) :
    (e.coefficientDiagonalFiber φ ψ a).val.1 = (e.pushoutRelativeHom φ).hom a := rfl

/-- The second fiber coordinate is the second canonical coefficient map. -/
@[simp]
theorem coefficientDiagonalFiber_snd (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) (a : ↥e.E) :
    (e.coefficientDiagonalFiber φ ψ a).val.2 = (e.pushoutRelativeHom ψ).hom a := rfl

/-- The paired algebra map has the original projection to the base algebra. -/
theorem coefficientDiagonalFiber_proj (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) (a : ↥e.E) :
    (e.pushout φ).baerFiberProj (e.pushout ψ) (e.coefficientDiagonalFiber φ ψ a) =
      e.proj.hom a :=
  (e.pushoutRelativeHom φ).map_proj a

/-- The paired canonical map followed by the actual Baer quotient is relative
over the sum of the two coefficient maps. -/
def coefficientDiagonal (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) :
    RelativeHom (φ + ψ) e ((e.pushout φ).baerSumRep (e.pushout ψ)) where
  hom := CommAlgCat.ofHom
    ((Ideal.Quotient.mkₐ k ((e.pushout φ).baerIdeal (e.pushout ψ))).comp
      (e.coefficientDiagonalFiber φ ψ))
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    change ((e.pushout φ).baerQuotientProj (e.pushout ψ)).hom
      (Ideal.Quotient.mk ((e.pushout φ).baerIdeal (e.pushout ψ))
        (e.coefficientDiagonalFiber φ ψ a)) = e.proj.hom a
    rw [(e.pushout φ).baerQuotientProj_mk (e.pushout ψ)]
    exact e.coefficientDiagonalFiber_proj φ ψ a
  frame x hx := by
    let z : ↥(RingHom.ker
        ((e.pushout φ).baerFiberProj (e.pushout ψ)).toRingHom) :=
      ⟨e.coefficientDiagonalFiber φ ψ x.val,
        (e.coefficientDiagonalFiber_proj φ ψ x.val).trans
          (RingHom.mem_ker.mp (e.ker_eq ▸ x.property))⟩
    have hsub :
        (⟨Ideal.Quotient.mk ((e.pushout φ).baerIdeal (e.pushout ψ))
            (e.coefficientDiagonalFiber φ ψ x.val), hx⟩ :
          ↥((e.pushout φ).baerSumRep (e.pushout ψ)).ker) =
        (e.pushout φ).baerKernelMap (e.pushout ψ) z := Subtype.ext rfl
    change ((e.pushout φ).baerSumRep (e.pushout ψ)).kerIso
      ⟨Ideal.Quotient.mk ((e.pushout φ).baerIdeal (e.pushout ψ))
        (e.coefficientDiagonalFiber φ ψ x.val), hx⟩ =
          φ (e.kerIso x) + ψ (e.kerIso x)
    rw [hsub, (e.pushout φ).baerSumRep_kerIso_map (e.pushout ψ) z]
    change (e.pushout φ).kerIso ⟨(e.pushoutRelativeHom φ).hom x.val, _⟩ +
      (e.pushout ψ).kerIso ⟨(e.pushoutRelativeHom ψ).hom x.val, _⟩ =
        φ (e.kerIso x) + ψ (e.kerIso x)
    exact congrArg₂ (fun m n : N.carrier => m + n)
      ((e.pushoutRelativeHom φ).frame x
        (baerFiberKernel_fst_mem (e.pushout φ) (e.pushout ψ) z))
      ((e.pushoutRelativeHom ψ).frame x
        (baerFiberKernel_snd_mem (e.pushout φ) (e.pushout ψ) z))

/-- The diagonal's algebra map is the native quotient map composed with the paired map. -/
@[simp]
theorem coefficientDiagonal_hom (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) :
    (e.coefficientDiagonal φ ψ).hom = CommAlgCat.ofHom
      ((Ideal.Quotient.mkₐ k ((e.pushout φ).baerIdeal (e.pushout ψ))).comp
        (e.coefficientDiagonalFiber φ ψ)) := rfl

/-- Its value is the quotient class of the two literal canonical pushout values. -/
@[simp]
theorem coefficientDiagonal_hom_apply (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) (a : ↥e.E) :
    (e.coefficientDiagonal φ ψ).hom a =
      Ideal.Quotient.mk ((e.pushout φ).baerIdeal (e.pushout ψ))
        ⟨((e.pushoutRelativeHom φ).hom a, (e.pushoutRelativeHom ψ).hom a),
          ((e.pushoutRelativeHom φ).map_proj a).trans
            ((e.pushoutRelativeHom ψ).map_proj a).symm⟩ := rfl

/-- The diagonal preserves the base projection. -/
theorem coefficientDiagonal_proj (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) :
    (e.coefficientDiagonal φ ψ).hom ≫
      ((e.pushout φ).baerSumRep (e.pushout ψ)).proj = e.proj :=
  (e.coefficientDiagonal φ ψ).comm

/-- The mapped kernel element has coefficient coordinate $\varphi(m) + \psi(m)$, where $m$ is the framed coordinate of the source kernel element. -/
theorem coefficientDiagonal_frame (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) (x : ↥e.ker)
    (hx : (e.coefficientDiagonal φ ψ).hom x.val ∈
      ((e.pushout φ).baerSumRep (e.pushout ψ)).ker) :
    ((e.pushout φ).baerSumRep (e.pushout ψ)).kerIso
      ⟨(e.coefficientDiagonal φ ψ).hom x.val, hx⟩ =
        φ (e.kerIso x) + ψ (e.kerIso x) :=
  (e.coefficientDiagonal φ ψ).frame x hx

/-- The induced native kernel map has the sum of the two canonical coefficient coordinates. -/
@[simp]
theorem coefficientDiagonal_kernelMap_frame (e : FramedSquareZeroExtension S M)
    (φ ψ : M.carrier →ₗ[↥S] N.carrier) (x : ↥e.ker) :
    ((e.pushout φ).baerSumRep (e.pushout ψ)).kerIso
      ((e.coefficientDiagonal φ ψ).kernelMap x) =
        φ (e.kerIso x) + ψ (e.kerIso x) :=
  (e.coefficientDiagonal φ ψ).kernelMap_frame x

end CommAlgCat.FramedSquareZeroExtension
