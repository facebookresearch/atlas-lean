/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierStabilizerCoefficient
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction
public import Mathlib.RepresentationTheory.Coinduced

/-!
# **Stabilizer evaluation of the coinduced representation**

For \(B\) a representation of \(H\), a coinduced function satisfies
\(f(hx)=h f(x)\). Evaluation at \(t\) intertwines the restriction to
\(J_t\) with \(c_t^*B\). The existing restriction/coinduction adjunction
then gives \(\tau_t:(\operatorname{Coind}_H^G B)|_K
\to\operatorname{Coind}_{J_t}^K(c_t^*B)\), with
\((\tau_tf)(k)=f(tk)\). Its coefficient and Shapiro squares are derived
from the original maps, in every cohomological degree.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

/-- **Evaluation at a representative is a stabilizer intertwiner.** The
map \(e_t:((\operatorname{Coind}_H^G B)|_K)|_{J_t}\to c_t^*B\)
sends \(f\) to \(f(t)\), using \(tj=c_t(j)t\).

Source: derived here.
-/
def schreierCoinducedEvaluation (B : Rep k H) (K : Subgroup G) (t : G) :
    res (Subgroup.schreierStabilizer H K t).subtype (res K.subtype (coind H.subtype B)) ⟶
      res (Subgroup.schreierStabilizerConjHom H K t) B :=
  Rep.ofHom
    { toFun := fun f => f.1 t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      isIntertwining' := fun j => by
        ext f
        change f.1 (t * ((j : K) : G)) =
          B.ρ (Subgroup.schreierStabilizerConjHom H K t j) (f.1 t)
        simpa only [Subgroup.schreierStabilizerConjHom_apply, mul_assoc,
          inv_mul_cancel, mul_one] using
          f.2 (Subgroup.schreierStabilizerConjHom H K t j) t }

/-- **The evaluation reader is the original function value.**
For \(f\in\operatorname{Coind}_H^G B\), \(e_t(f)=f(t)\).

Source: derived here.
-/
@[simp]
theorem schreierCoinducedEvaluation_apply (B : Rep k H) (K : Subgroup G)
    (t : G) (f : coind H.subtype B) : (schreierCoinducedEvaluation B K t).hom f = f.1 t := rfl

/-- **Stabilizer evaluation commutes with every coefficient morphism.**
For \(\phi:B\to B'\), restricting \(\operatorname{Coind}(\phi)\) and
then evaluating equals evaluation followed by \(c_t^*(\phi)\).

Source: derived here.
-/
theorem schreierCoinducedEvaluation_naturality {B B' : Rep k H} (φ : B ⟶ B')
    (K : Subgroup G) (t : G) :
    (resFunctor (Subgroup.schreierStabilizer H K t).subtype).map
        ((resFunctor K.subtype).map (coindMap H.subtype φ)) ≫
          schreierCoinducedEvaluation B' K t =
      schreierCoinducedEvaluation B K t ≫
        (resFunctor (Subgroup.schreierStabilizerConjHom H K t)).map φ := by
  ext f
  rfl

/-- **The coinduced stabilizer map is the adjoint of evaluation.** The
given adjunction sends \(e_t\) to
\(\tau_t:(\operatorname{Coind}_H^G B)|_K\to
\operatorname{Coind}_{J_t}^K(c_t^*B)\).

Source: derived here.
-/
def schreierCoinducedStabilizerMap (B : Rep k H) (K : Subgroup G) (t : G) :
    res K.subtype (coind H.subtype B) ⟶
      coind (Subgroup.schreierStabilizer H K t).subtype
        (res (Subgroup.schreierStabilizerConjHom H K t) B) :=
  (resCoindHomEquiv.{u} (Subgroup.schreierStabilizer H K t).subtype _ _)
    (schreierCoinducedEvaluation B K t)

/-- **The adjunction gives the right-translation reader.**
For \(k\in K\), \((\tau_tf)(k)=f(tk)\).

Source: derived here.
-/
@[simp]
theorem schreierCoinducedStabilizerMap_apply (B : Rep k H) (K : Subgroup G)
    (t : G) (f : coind H.subtype B) (a : K) :
    ((schreierCoinducedStabilizerMap B K t).hom f).1 a = f.1 (t * (a : G)) := rfl

/-- **The stabilizer coinduction square is coefficient-natural.** For
\(\phi:B\to B'\),
\(\operatorname{Coind}_H^G(\phi)|_K;\tau_t^{B'}
=\tau_t^B;\operatorname{Coind}_{J_t}^K(c_t^*\phi)\).

Source: derived here.
-/
theorem schreierCoinducedStabilizerMap_naturality {B B' : Rep k H} (φ : B ⟶ B')
    (K : Subgroup G) (t : G) :
    (resFunctor K.subtype).map (coindMap H.subtype φ) ≫
        schreierCoinducedStabilizerMap B' K t =
      schreierCoinducedStabilizerMap B K t ≫
        coindMap (Subgroup.schreierStabilizer H K t).subtype
          ((resFunctor (Subgroup.schreierStabilizerConjHom H K t)).map φ) := by
  ext f a
  rfl

/-- **The evaluation square persists in every cohomological degree.**
For \(n\ge0\), the two maps induced by the coefficient square are equal.

Source: derived here.
-/
theorem schreierCoinducedStabilizerMap_cohomology_naturality
    {B B' : Rep k H} (φ : B ⟶ B') (K : Subgroup G) (t : G) (n : ℕ) :
    map (MonoidHom.id K) ((resFunctor K.subtype).map (coindMap H.subtype φ)) n ≫
        map (MonoidHom.id K) (schreierCoinducedStabilizerMap B' K t) n =
      map (MonoidHom.id K) (schreierCoinducedStabilizerMap B K t) n ≫
        map (MonoidHom.id K) (coindMap (Subgroup.schreierStabilizer H K t).subtype
          ((resFunctor (Subgroup.schreierStabilizerConjHom H K t)).map φ)) n := by
  rw [← map_id_comp, ← map_id_comp, schreierCoinducedStabilizerMap_naturality]

/-- **The stabilizer Shapiro square is earned from evaluation.** In every
degree \(n\), \(H^n(\tau_t);\operatorname{Sh}_{J_t}
=H^n(\iota_{J_t},e_t)\).

Source: derived here.
-/
theorem schreierCoinducedStabilizerMap_comp_shapiro (B : Rep k H)
    (K : Subgroup G) (t : G) (n : ℕ) :
    map (MonoidHom.id K) (schreierCoinducedStabilizerMap B K t) n ≫
        (coindIso (res (Subgroup.schreierStabilizerConjHom H K t) B) n).hom =
      map (Subgroup.schreierStabilizer H K t).subtype
        (schreierCoinducedEvaluation B K t) n := by
  have he : (resFunctor (Subgroup.schreierStabilizer H K t).subtype).map
      (schreierCoinducedStabilizerMap B K t) ≫
        (resCoindAdjunction k (Subgroup.schreierStabilizer H K t).subtype).counit.app
          (res (Subgroup.schreierStabilizerConjHom H K t) B) =
      schreierCoinducedEvaluation B K t := by
    ext f
    change f.1 (t * 1) = f.1 t
    rw [mul_one]
  rw [coindIso_hom_eq, ← map_comp]
  change map (Subgroup.schreierStabilizer H K t).subtype
    ((resFunctor (Subgroup.schreierStabilizer H K t).subtype).map
      (schreierCoinducedStabilizerMap B K t) ≫
        (resCoindAdjunction k (Subgroup.schreierStabilizer H K t).subtype).counit.app
          (res (Subgroup.schreierStabilizerConjHom H K t) B)) n = _
  rw [he]

end groupCohomology
