/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierStabilizerCoordinates
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.InnerConjugationLowDegree

/-!
# **The coefficient map of a conjugate stabilizer**

For a representation \(A\) of \(G\), a subgroup \(K\), and \(t\in G\),
write \(J_t=\{k\in K\mid tkt^{-1}\in H\}\) and \(c_t:J_t\to H\).
The coefficient map from \(c_t^*(A|_H)\) to \(A|_{J_t}\) is the restriction
of the original inner-conjugation intertwiner \(x\mapsto\rho(t^{-1})x\).
It is natural in arbitrary coefficient morphisms.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

/-- **Restriction of the original conjugation coefficient.** The map
\(\psi_t:c_t^*(A|_H)\to A|_{J_t}\) is the given intertwiner
\(x\mapsto\rho(t^{-1})x\), restricted along \(J_t\to K\to G\).

Source: derived here.
-/
def schreierStabilizerCoefficient (A : Rep k G) (K : Subgroup G) (t : G) :
    res (Subgroup.schreierStabilizerConjHom H K t) (res H.subtype A) ⟶
      res (Subgroup.schreierStabilizer H K t).subtype (res K.subtype A) :=
  (resFunctor (K.subtype.comp (Subgroup.schreierStabilizer H K t).subtype)).map
    (innerConjugationCoefficient A t)

/-- **The coefficient reader uses the original inverse weight.** For
\(x\in A\), \(\psi_t(x)=\rho(t^{-1})x\).

Source: derived here.
-/
@[simp]
theorem schreierStabilizerCoefficient_apply (A : Rep k G) (K : Subgroup G)
    (t : G) (x : A) : (schreierStabilizerCoefficient (H := H) A K t).hom x = A.ρ t⁻¹ x := rfl

/-- **An arbitrary coefficient morphism commutes with the stabilizer map.**
For \(\phi:A\to A'\),
\(c_t^*(\phi|_H);\psi_t^{A'}=\psi_t^A;\phi|_{J_t}\).

Source: derived here.
-/
theorem schreierStabilizerCoefficient_naturality {A A' : Rep k G} (φ : A ⟶ A')
    (K : Subgroup G) (t : G) :
    (resFunctor (Subgroup.schreierStabilizerConjHom H K t)).map
        ((resFunctor H.subtype).map φ) ≫ schreierStabilizerCoefficient A' K t =
      schreierStabilizerCoefficient A K t ≫
        (resFunctor (Subgroup.schreierStabilizer H K t).subtype).map
          ((resFunctor K.subtype).map φ) := by
  let f := K.subtype.comp (Subgroup.schreierStabilizer H K t).subtype
  change (resFunctor f).map ((resFunctor (MulAut.conj t).toMonoidHom).map φ) ≫
      (resFunctor f).map (innerConjugationCoefficient A' t) =
    (resFunctor f).map (innerConjugationCoefficient A t) ≫ (resFunctor f).map φ
  rw [← Functor.map_comp, ← Functor.map_comp, innerConjugationCoefficient_naturality]

end groupCohomology
