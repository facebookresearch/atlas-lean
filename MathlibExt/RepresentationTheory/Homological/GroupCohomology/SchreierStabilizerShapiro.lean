/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCoinducedStabilizerEvaluation

/-!
# **The conjugation correction in the stabilizer Shapiro square**

For \(B\) a representation of \(H\), put \(V=\operatorname{Coind}_H^G B\).
Evaluation at \(t\) compares \(H\)-Shapiro with the stabilizer \(J_t\).
In every degree the precise correction is the inner-conjugation
map of \(V\). Its identity in degrees zero, one and two gives the
uncorrected stabilizer comparison in those degrees.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

/-- **Inner conjugation fixes the degree-zero class.** The invariants
reader gives \(H^0(c_t,\rho(t^{-1}))=\operatorname{id}_{H^0(G,A)}\).

Source: derived here.
-/
theorem map_innerConjugation_H0 (A : Rep k G) (t : G) :
    map (MulAut.conj t).toMonoidHom (innerConjugationCoefficient A t) 0 = 𝟙 (H0 A) := by
  apply (cancel_mono ((H0Iso A).hom ≫ (shortComplexH0 A).f)).mp
  rw [map_H0Iso_hom_f, Category.id_comp]
  congr 1
  ext x
  change A.ρ t⁻¹ (x : A) = (x : A)
  exact x.property t⁻¹

/-- **The full-degree Shapiro square has its conjugation correction.**
Writing \(\iota:J_t\to K\to G\),
\[
\operatorname{Sh}_H;H^n(c_t,1)
=H^n(c_t^G,\rho_V(t^{-1}));H^n(\iota,e_t).
\]
This is an equality of the given maps, in every \(n\ge0\).

Source: derived here.
-/
theorem schreierStabilizer_shapiro_twisted (B : Rep k H) (K : Subgroup G)
    (t : G) (n : ℕ) :
    (coindIso B n).hom ≫
        map (Subgroup.schreierStabilizerConjHom H K t)
          (𝟙 (res (Subgroup.schreierStabilizerConjHom H K t) B)) n =
      map (MulAut.conj t).toMonoidHom (innerConjugationCoefficient (coind H.subtype B) t) n ≫
        map (K.subtype.comp (Subgroup.schreierStabilizer H K t).subtype)
          (schreierCoinducedEvaluation B K t) n := by
  have he : (resFunctor (K.subtype.comp (Subgroup.schreierStabilizer H K t).subtype)).map
      (innerConjugationCoefficient (coind H.subtype B) t) ≫
        schreierCoinducedEvaluation B K t =
      (resFunctor (Subgroup.schreierStabilizerConjHom H K t)).map
        ((resCoindAdjunction k H.subtype).counit.app B) := by
    ext f
    change f.1 (t * t⁻¹) = f.1 1
    rw [mul_inv_cancel]
  rw [coindIso_hom_eq, ← map_comp, ← map_comp]
  change map (H.subtype.comp (Subgroup.schreierStabilizerConjHom H K t))
      ((resFunctor (Subgroup.schreierStabilizerConjHom H K t)).map
        ((resCoindAdjunction k H.subtype).counit.app B) ≫ 𝟙 _) n =
    map ((MulAut.conj t).toMonoidHom.comp
      (K.subtype.comp (Subgroup.schreierStabilizer H K t).subtype))
      ((resFunctor (K.subtype.comp (Subgroup.schreierStabilizer H K t).subtype)).map
        (innerConjugationCoefficient (coind H.subtype B) t) ≫
          schreierCoinducedEvaluation B K t) n
  rw [Category.comp_id, he]
  rfl

/-- **Restriction and stabilizer coinduction have their given evaluation map.**
For every \(n\), \(\operatorname{res}_K;H^n(\tau_t);\operatorname{Sh}_{J_t}
=H^n(\iota,e_t)\).

Source: derived here.
-/
theorem schreierStabilizer_restriction_coinduction_shapiro (B : Rep k H)
    (K : Subgroup G) (t : G) (n : ℕ) :
    map K.subtype (𝟙 (res K.subtype (coind H.subtype B))) n ≫
        map (MonoidHom.id K) (schreierCoinducedStabilizerMap B K t) n ≫
          (coindIso (res (Subgroup.schreierStabilizerConjHom H K t) B) n).hom =
      map (K.subtype.comp (Subgroup.schreierStabilizer H K t).subtype)
        (schreierCoinducedEvaluation B K t) n := by
  rw [schreierCoinducedStabilizerMap_comp_shapiro, ← map_comp]
  rfl

/-- **The stabilizer Shapiro comparison is uncorrected in low degrees.**
For \(n\in\{0,1,2\}\), the conjugation correction is the identity,
so \(\operatorname{Sh}_H;H^n(c_t,1)=H^n(\iota,e_t)\).

Source: derived here.
-/
theorem schreierStabilizer_shapiro_lowDegree (B : Rep k H) (K : Subgroup G)
    (t : G) (n : ℕ) (hn : n ≤ 2) :
    (coindIso B n).hom ≫
        map (Subgroup.schreierStabilizerConjHom H K t)
          (𝟙 (res (Subgroup.schreierStabilizerConjHom H K t) B)) n =
      map (K.subtype.comp (Subgroup.schreierStabilizer H K t).subtype)
        (schreierCoinducedEvaluation B K t) n := by
  rw [schreierStabilizer_shapiro_twisted]
  cases n with
  | zero => rw [map_innerConjugation_H0, Category.id_comp]
  | succ n =>
    cases n with
    | zero => rw [map_innerConjugation_H1, Category.id_comp]
    | succ n =>
      have h : n = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hn))
      subst n
      rw [map_innerConjugation_H2, Category.id_comp]

/-- **The inverse Shapiro chart gives the low-degree stabilizer map.**
For \(n\le2\),
\(\operatorname{Sh}_H^{-1};\operatorname{res}_K;H^n(\tau_t);
\operatorname{Sh}_{J_t}=H^n(c_t,1)\).

Source: derived here.
-/
@[reassoc]
theorem schreierStabilizer_inverse_shapiro_lowDegree (B : Rep k H)
    (K : Subgroup G) (t : G) (n : ℕ) (hn : n ≤ 2) :
    (coindIso B n).inv ≫ map K.subtype (𝟙 (res K.subtype (coind H.subtype B))) n ≫
        map (MonoidHom.id K) (schreierCoinducedStabilizerMap B K t) n ≫
          (coindIso (res (Subgroup.schreierStabilizerConjHom H K t) B) n).hom =
      map (Subgroup.schreierStabilizerConjHom H K t)
        (𝟙 (res (Subgroup.schreierStabilizerConjHom H K t) B)) n := by
  rw [schreierStabilizer_restriction_coinduction_shapiro,
    ← schreierStabilizer_shapiro_lowDegree B K t n hn, Iso.inv_hom_id_assoc]

end groupCohomology
