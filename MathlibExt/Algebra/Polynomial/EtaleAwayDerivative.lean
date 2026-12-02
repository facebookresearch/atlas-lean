/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.RingHom.Etale

/-!
# A polynomial map is étale where its derivative does not vanish

Let `k` be a field and `p ∈ k[z]` a polynomial of positive degree. The ring map
`k[w] → k[z]_{p'}`, `w ↦ p(z)`, is étale (`Polynomial.etale_awayDerivative`). Geometrically, the
morphism `z ↦ p(z)` of the affine line is étale on the open set `D(p')` where `p'` does not vanish.

The map is standard étale: with `a` the leading coefficient of `p`, the polynomial
`f = a⁻¹ (p(z) - w) ∈ k[w][z]` is monic, `f' = a⁻¹ p'(z)`, and `k[w][z]_{p'} / (f) ≅ k[z]_{p'}`.
This uses Mathlib's `StandardEtalePair`.

## References

* The Stacks project, Definition 10.144.1 (Tag 00UB): for a ring `R` and `f, g ∈ R[x]` with `f`
  monic and `f'` invertible in `R[x]_g / (f)`, the ring map `R → R[x]_g / (f)` is standard étale;
  Lemma 10.144.2 (Tag 00UC), (1): a standard étale ring map is étale.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Polynomial

variable {k : Type*} [Field k] (p : k[X])

-- `f = a⁻¹ (p(z) - w) ∈ k[w][z]`, with `a` the leading coefficient of `p`.
private noncomputable def etaleF : k[X][X] :=
  C (C p.leadingCoeff⁻¹) * (p.map C - C X)

private lemma monic_etaleF (hp : 0 < p.natDegree) : (etaleF p).Monic := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hp
  have hdeg : (C (X : k[X])).degree < (p.map (C : k →+* k[X])).degree := by
    rw [degree_map_eq_of_injective C_injective, degree_C X_ne_zero]
    exact natDegree_pos_iff_degree_pos.1 hp
  refine monic_C_mul_of_mul_leadingCoeff_eq_one ?_
  rw [leadingCoeff_sub_of_degree_lt hdeg, leadingCoeff_map_of_injective C_injective, ← C_mul,
    inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp0), C_1]

-- The standard étale pair `(f, p'(z))` over `k[w]`.
private noncomputable def etalePair (hp : 0 < p.natDegree) : StandardEtalePair k[X] where
  f := etaleF p
  monic_f := monic_etaleF p hp
  g := (derivative p).map C
  cond := ⟨C (C p.leadingCoeff), 0, 1, by
    have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hp
    rw [etaleF, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_C,
      sub_zero, derivative_map, mul_zero, add_zero, pow_one, mul_comm, ← mul_assoc, ← C_mul,
      ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hp0), C_1, C_1, one_mul]⟩

-- The ring map `k[w] → k[z]_{p'}`, `w ↦ p(z)`.
private noncomputable abbrev etaleMap : k[X] →+* Localization.Away (derivative p) :=
  (algebraMap k[X] (Localization.Away (derivative p))).comp (compRingHom p)

-- `k[z]_{p'}` as a `k[w]`-algebra through `w ↦ p(z)`.
private def EtaleTarget : Type _ := Localization.Away (derivative p)

private noncomputable instance : CommRing (EtaleTarget p) :=
  inferInstanceAs (CommRing (Localization.Away (derivative p)))

private noncomputable instance : Algebra k[X] (EtaleTarget p) := (etaleMap p).toAlgebra

-- The localization map `k[z] → k[z]_{p'}`, with values in `EtaleTarget p`.
private noncomputable def toTarget : k[X] →+* EtaleTarget p :=
  algebraMap k[X] (Localization.Away (derivative p))

private lemma algebraMap_etaleTarget (r : k[X]) :
    algebraMap k[X] (EtaleTarget p) r = toTarget p (r.comp p) := rfl

private lemma aeval_toTarget_X_map_C (q : k[X]) :
    aeval (toTarget p X) (q.map C) = toTarget p q := by
  have hAC : (algebraMap k[X] (EtaleTarget p)).comp C = (toTarget p).comp C :=
    RingHom.ext fun c => by
      rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_etaleTarget, C_comp]
  rw [aeval_def, eval₂_map, hAC, ← hom_eval₂, eval₂_C_X]

-- The image of `z` in `k[z]_{p'}` is a root of `f` with `p'` a unit.
private lemma etaleHasMap (hp : 0 < p.natDegree) : (etalePair p hp).HasMap (toTarget p X) := by
  refine ⟨?_, ?_⟩
  · change aeval (toTarget p X) (etaleF p) = 0
    rw [etaleF, map_mul, map_sub, aeval_C, aeval_C, aeval_toTarget_X_map_C,
      algebraMap_etaleTarget p X, X_comp, sub_self, mul_zero]
  · change IsUnit (aeval (toTarget p X) ((derivative p).map C))
    rw [aeval_toTarget_X_map_C]
    have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (derivative p))
      (derivative p)
    exact h

-- `k[z] → P.Ring`, `z ↦ P.X`.
private noncomputable def etaleToPair (hp : 0 < p.natDegree) : k[X] →+* (etalePair p hp).Ring :=
  eval₂RingHom ((algebraMap k[X] (etalePair p hp).Ring).comp C) (etalePair p hp).X

private lemma etaleToPair_map_C (hp : 0 < p.natDegree) (q : k[X]) :
    aeval (etalePair p hp).X (q.map C) = etaleToPair p hp q := by
  rw [aeval_def, eval₂_map]
  rfl

private lemma etaleToPair_p (hp : 0 < p.natDegree) :
    etaleToPair p hp p = algebraMap k[X] (etalePair p hp).Ring X := by
  have h := (StandardEtalePair.hasMap_X (P := etalePair p hp)).1
  change aeval _ (etaleF p) = 0 at h
  rw [etaleF, map_mul, map_sub, aeval_C, aeval_C, etaleToPair_map_C] at h
  have hu : IsUnit (algebraMap k[X] (etalePair p hp).Ring (C p.leadingCoeff⁻¹)) :=
    (isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2
      (ne_zero_of_natDegree_gt hp))))).map _
  exact sub_eq_zero.1 ((hu.mul_right_eq_zero).1 h)

-- The inverse map `k[z]_{p'} → P.Ring`.
private noncomputable def invRingHom (hp : 0 < p.natDegree) :
    Localization.Away (derivative p) →+* (etalePair p hp).Ring :=
  IsLocalization.Away.lift (derivative p) (g := etaleToPair p hp) (by
    rw [← etaleToPair_map_C]
    exact (StandardEtalePair.hasMap_X (P := etalePair p hp)).2)

private lemma invRingHom_toTarget (hp : 0 < p.natDegree) (q : k[X]) :
    invRingHom p hp (toTarget p q) = etaleToPair p hp q :=
  IsLocalization.lift_eq _ q

private noncomputable def invAlgHom (hp : 0 < p.natDegree) :
    EtaleTarget p →ₐ[k[X]] (etalePair p hp).Ring where
  __ := invRingHom p hp
  commutes' r := by
    change invRingHom p hp (algebraMap k[X] (EtaleTarget p) r) = _
    rw [algebraMap_etaleTarget, invRingHom_toTarget, etaleToPair, coe_eval₂RingHom, eval₂_comp]
    change eval₂ _ (etaleToPair p hp p) r = _
    rw [etaleToPair_p, ← hom_eval₂, eval₂_C_X]

-- The identity of `k[z]_{p'}`, with values in `EtaleTarget p`.
private noncomputable def idTarget : Localization.Away (derivative p) →+* EtaleTarget p :=
  RingHom.id _

-- `P.Ring ≃ₐ[k[w]] k[z]_{p'}`.
private noncomputable def etaleRingEquiv (hp : 0 < p.natDegree) :
    (etalePair p hp).Ring ≃ₐ[k[X]] EtaleTarget p :=
  AlgEquiv.ofAlgHom ((etalePair p hp).lift _ (etaleHasMap p hp)) (invAlgHom p hp)
    (by
      have h : ((etalePair p hp).lift _ (etaleHasMap p hp)).toRingHom.comp (invRingHom p hp) =
          idTarget p := by
        refine IsLocalization.ringHom_ext (Submonoid.powers (derivative p)) ?_
        refine ringHom_ext (fun c => ?_) ?_
        · rw [RingHom.comp_apply, RingHom.comp_apply]
          change (etalePair p hp).lift _ (etaleHasMap p hp) (invRingHom p hp (toTarget p (C c))) =
            toTarget p (C c)
          rw [invRingHom_toTarget, etaleToPair, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply,
            AlgHom.commutes, algebraMap_etaleTarget, C_comp]
        · rw [RingHom.comp_apply, RingHom.comp_apply]
          change (etalePair p hp).lift _ (etaleHasMap p hp) (invRingHom p hp (toTarget p X)) =
            toTarget p X
          rw [invRingHom_toTarget, etaleToPair, coe_eval₂RingHom, eval₂_X,
            StandardEtalePair.lift_X]
      exact AlgHom.ext fun x => RingHom.congr_fun h x)
    (by
      refine StandardEtalePair.hom_ext ?_
      change invRingHom p hp ((etalePair p hp).lift _ (etaleHasMap p hp) (etalePair p hp).X) = _
      rw [StandardEtalePair.lift_X]
      rw [invRingHom_toTarget, etaleToPair, coe_eval₂RingHom, eval₂_X]
      rfl)

-- For a polynomial `p` of positive degree over a field `k`, the ring map `k[w] → k[z]_{p'}`,
-- `w ↦ p(z)`, is étale.
theorem etale_awayDerivative (hp : 0 < p.natDegree) :
    ((algebraMap k[X] (Localization.Away (derivative p))).comp (compRingHom p)).Etale :=
  (Algebra.Etale.of_equiv (etaleRingEquiv p hp) : Algebra.Etale k[X] (EtaleTarget p))

end Polynomial

end
