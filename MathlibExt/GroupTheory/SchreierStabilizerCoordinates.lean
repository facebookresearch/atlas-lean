/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierRepresentativeAction
public import Mathlib.Algebra.Group.Subgroup.MulOpposite
public import Mathlib.GroupTheory.Index

/-!
# **Conjugation coordinates of the Schreier subgroup stabilizer**

Let \(H,K\le G\), and let \(t\) lie in an \(H\)-right transversal \(T\).
The stabilizer of \(t\) under the right representative action of \(K\)
is \(J_t=\{k\in K\mid tkt^{-1}\in H\}\). Its conjugation map
\(c_t:J_t\to H\) is the restriction of \(k\mapsto tkt^{-1}\).
These are the subgroup preimage and restricted homomorphism. If \(H\)
has finite index, then so does \(J_t\) in \(K\).

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MulOpposite

namespace Subgroup

universe u
variable {G : Type u} [Group G]

/-- **The stabilizer subgroup is the conjugation preimage.** For
\(H,K\le G\) and \(t\in G\),
\(J_t=(c_t\circ\iota_K)^{-1}(H)=\{k\in K\mid tkt^{-1}\in H\}\).

Source: derived here.
-/
def schreierStabilizer (H K : Subgroup G) (t : G) : Subgroup K :=
  H.comap ((MulAut.conj t).toMonoidHom.comp K.subtype)

/-- **Membership in the original subgroup intersection.** For \(k\in K\),
\(k\in J_t\) if and only if \(tkt^{-1}\in H\).

Source: derived here.
-/
@[simp]
theorem mem_schreierStabilizer (H K : Subgroup G) (t : G) (k : K) :
    k ∈ schreierStabilizer H K t ↔ t * (k : G) * t⁻¹ ∈ H := Iff.rfl

/-- **The conjugation map uses the subgroup-preimage restriction.**
The homomorphism \(c_t:J_t\to H\) sends \(j\) to \(tjt^{-1}\).

Source: derived here.
-/
def schreierStabilizerConjHom (H K : Subgroup G) (t : G) :
    schreierStabilizer H K t →* H :=
  ((MulAut.conj t).toMonoidHom.comp K.subtype).subgroupComap H

/-- **The conjugation-map reader retains the ambient group element.**
For \(j\in J_t\), \(\iota_H(c_t(j))=t\iota_K(j)t^{-1}\).

Source: derived here.
-/
@[simp]
theorem schreierStabilizerConjHom_apply (H K : Subgroup G) (t : G)
    (j : schreierStabilizer H K t) :
    (schreierStabilizerConjHom H K t j : G) = t * ((j : K) : G) * t⁻¹ := rfl

/-- **The ambient image is the subgroup intersection.**
The inclusion in \(G\) gives
\(\iota_K(J_t)=K\cap c_t^{-1}(H)\).

Source: derived here.
-/
theorem schreierStabilizer_map_subtype (H K : Subgroup G) (t : G) :
    (schreierStabilizer H K t).map K.subtype = K ⊓ H.comap (MulAut.conj t).toMonoidHom := by
  ext x
  rw [mem_map, mem_inf]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.property, hj⟩
  · rintro ⟨hxK, hxH⟩
    exact ⟨⟨x, hxK⟩, hxH, rfl⟩

/-- **Finite index is earned by the subgroup preimage.**
If \([G:H]<\infty\), then \([K:J_t]<\infty\) for every \(t\in G\).

Source: derived here.
-/
instance schreierStabilizerFiniteIndex (H K : Subgroup G) [H.FiniteIndex] (t : G) :
    (schreierStabilizer H K t).FiniteIndex := by
  unfold schreierStabilizer
  infer_instance

/-- **A stabilizer element has its given conjugation factor.** For
\(j\in J_t\), the original step satisfies
\((a_T(t,j),r_T(t,j))=(c_t(j),t)\).

Source: derived here.
-/
theorem schreierStabilizer_step {H : Subgroup G} (K : Subgroup G)
    (T : H.RightTransversal) (t : (T : Set G)) (j : schreierStabilizer H K (t : G)) :
    (T.schreierFactor t ((j : K) : G), T.schreierRep t ((j : K) : G)) =
      (schreierStabilizerConjHom H K (t : G) j, t) := by
  apply T.schreierStep_eq_of_mul_eq
  simp only [schreierStabilizerConjHom_apply]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- **The stabilizer condition is exactly a fixed representative.**
For \(k\in K\), \(k\in J_t\) if and only if \(r_T(t,k)=t\).

Source: derived here.
-/
theorem mem_schreierStabilizer_iff_rep {H : Subgroup G} (K : Subgroup G)
    (T : H.RightTransversal) (t : (T : Set G)) (k : K) :
    k ∈ schreierStabilizer H K (t : G) ↔ T.schreierRep t (k : G) = t := by
  constructor
  · intro hk
    exact congrArg Prod.snd (schreierStabilizer_step K T t ⟨k, hk⟩)
  · intro hr
    have hmul : (T.schreierFactor t (k : G) : G) * (T.schreierRep t (k : G) : G) =
        (t : G) * (k : G) := T.2.equiv_fst_mul_equiv_snd _
    have hfactor : (T.schreierFactor t (k : G) : G) = (t : G) * (k : G) * (t : G)⁻¹ :=
      (eq_mul_inv_iff_mul_eq).mpr (by simpa only [hr] using hmul)
    rw [mem_schreierStabilizer, ← hfactor]
    exact (T.schreierFactor t (k : G)).property

/-- **The opposite-group action has the same stabilizer subgroup.**
The original right action gives
\(\operatorname{Stab}_{K^{\mathrm{op}}}(t)=J_t^{\mathrm{op}}\).

Source: derived here.
-/
theorem schreierStabilizer_action {H : Subgroup G} (K : Subgroup G)
    (T : H.RightTransversal) (t : (T : Set G)) :
    MulAction.stabilizer Kᵐᵒᵖ t = (schreierStabilizer H K (t : G)).op := by
  ext k
  change (T.schreierRep t (k.unop : G) = t) ↔ k.unop ∈ schreierStabilizer H K (t : G)
  exact (mem_schreierStabilizer_iff_rep K T t k.unop).symm

/-- **The original representative orbit has its stabilizer quotient chart.**
The orbit-stabilizer equivalence gives
\(\operatorname{Orb}_K(t)\simeq K^{\mathrm{op}}/J_t^{\mathrm{op}}\)
using the proved equality of stabilizers.

Source: derived here.
-/
def schreierStabilizerOrbitChart {H : Subgroup G} (K : Subgroup G)
    (T : H.RightTransversal) (t : (T : Set G)) :
    MulAction.orbit Kᵐᵒᵖ t ≃ Kᵐᵒᵖ ⧸ (schreierStabilizer H K (t : G)).op :=
  (MulAction.orbitEquivQuotientStabilizer Kᵐᵒᵖ t).trans
    (Subgroup.quotientEquivOfEq (schreierStabilizer_action K T t))

end Subgroup
