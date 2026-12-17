/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierDoubleCosetCoordinates

/-!
# **A stabilizer transversal parametrizes the original orbit**

For \(t\in T\), let \(J_t=\{k\in K\mid tkt^{-1}\in H\}\) and let
\(S\) be a \(J_t\)-right transversal in \(K\). Its representative \(s\)
maps to \(r_T(t,s)\). This is a bijection from \(S\) to the original
orbit labeled by \([t]\in T/K\). It retains the original factors and
does not change either transversal.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MulOpposite

namespace Subgroup.RightTransversal

universe u
variable {G : Type u} [Group G] {H : Subgroup G}

/-- **The stabilizer representative maps into the given orbit.** For
\(s\in S\), put \(q_t(s)=r_T(t,s)\in[t].\operatorname{orbit}\).

Source: derived here.
-/
def schreierStabilizerTransversalMap (K : Subgroup G) (T : H.RightTransversal)
    (t : (T : Set G)) (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal)
    (s : (S : Set K)) :
    (Quotient.mk'' t : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)).orbit :=
  ⟨T.schreierRep t ((s : K) : G), by
    rw [MulAction.orbitRel.Quotient.mem_orbit]
    change Quotient.mk'' ((op (s : K)) • t) = Quotient.mk'' t
    exact MulAction.orbitRel.Quotient.quotient_smul_eq⟩

/-- **The orbit coordinate map is injective.** If \(r_T(t,s_1)=r_T(t,s_2)\),
then \(s_1s_2^{-1}\in J_t\); the right-transversal property of \(S\)
therefore gives \(s_1=s_2\).

Source: derived here.
-/
theorem schreierStabilizerTransversalMap_injective (K : Subgroup G)
    (T : H.RightTransversal) (t : (T : Set G))
    (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal) :
    Function.Injective (schreierStabilizerTransversalMap K T t S) := by
  intro s₁ s₂ he
  have hr : T.schreierRep t ((s₁ : K) : G) = T.schreierRep t ((s₂ : K) : G) :=
    congrArg Subtype.val he
  let j : K := (s₁ : K) * (s₂ : K)⁻¹
  have hj : j ∈ Subgroup.schreierStabilizer H K (t : G) := by
    apply (Subgroup.mem_schreierStabilizer_iff_rep K T t j).mpr
    change T.schreierRep t (((s₁ : K) * (s₂ : K)⁻¹ : K) : G) = t
    rw [Subgroup.coe_mul, Subgroup.coe_inv, T.schreierRep_mul, hr,
      ← T.schreierRep_mul, mul_inv_cancel, T.schreierRep_one]
  have hs := congrArg Prod.snd (S.2.equiv_mul_left ⟨j, hj⟩ (s₂ : K))
  have hm : j * (s₂ : K) = (s₁ : K) := by simp only [j, mul_inv_cancel_right]
  rw [hm, S.2.equiv_snd_eq_self_of_mem_of_one_mem
      (Subgroup.schreierStabilizer H K (t : G)).one_mem s₁.property,
    S.2.equiv_snd_eq_self_of_mem_of_one_mem
      (Subgroup.schreierStabilizer H K (t : G)).one_mem s₂.property] at hs
  exact hs

/-- **Every original orbit representative has a stabilizer coordinate.**
For \(r=r_T(t,k)\), write \(k=js\) with \(j\in J_t\) and \(s\in S\).
Since \(r_T(t,j)=t\), the same representative is \(r_T(t,s)\).

Source: derived here.
-/
theorem schreierStabilizerTransversalMap_surjective (K : Subgroup G)
    (T : H.RightTransversal) (t : (T : Set G))
    (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal) :
    Function.Surjective (schreierStabilizerTransversalMap K T t S) := by
  intro r
  have hr : (r : (T : Set G)) ∈ MulAction.orbit Kᵐᵒᵖ t := by
    simpa only [MulAction.orbitRel.Quotient.orbit_mk] using r.property
  obtain ⟨k, hk⟩ := (MulAction.mem_orbit_iff).mp hr
  change T.schreierRep t (k.unop : G) = (r : (T : Set G)) at hk
  let j := (S.2.equiv k.unop).1
  let s := (S.2.equiv k.unop).2
  have hm : (j : K) * (s : K) = k.unop := S.2.equiv_fst_mul_equiv_snd k.unop
  have hj : T.schreierRep t ((j : K) : G) = t :=
    (Subgroup.mem_schreierStabilizer_iff_rep K T t (j : K)).mp j.property
  refine ⟨s, Subtype.ext ?_⟩
  change T.schreierRep t ((s : K) : G) = (r : (T : Set G))
  calc
    _ = T.schreierRep t (((j : K) * (s : K) : K) : G) := by
      rw [Subgroup.coe_mul, T.schreierRep_mul, hj]
    _ = T.schreierRep t (k.unop : G) := congrArg (fun x : K => T.schreierRep t (x : G)) hm
    _ = _ := hk

/-- **The original orbit is parametrized by the stabilizer transversal.**
The proved bijection gives \(S\simeq[t].\operatorname{orbit}\).

Source: derived here.
-/
def schreierStabilizerTransversalChart (K : Subgroup G) (T : H.RightTransversal)
    (t : (T : Set G)) (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal) :
    (S : Set K) ≃
      (Quotient.mk'' t : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)).orbit :=
  Equiv.ofBijective (schreierStabilizerTransversalMap K T t S)
    ⟨schreierStabilizerTransversalMap_injective K T t S,
      schreierStabilizerTransversalMap_surjective K T t S⟩

/-- **The chart reader is the same original representative.** For \(s\in S\),
the ambient transversal value of its chart image is \(r_T(t,s)\).

Source: derived here.
-/
@[simp]
theorem schreierStabilizerTransversalChart_apply (K : Subgroup G)
    (T : H.RightTransversal) (t : (T : Set G))
    (S : (Subgroup.schreierStabilizer H K (t : G)).RightTransversal) (s : (S : Set K)) :
    ((schreierStabilizerTransversalChart K T t S s : _).val : (T : Set G)) =
      T.schreierRep t ((s : K) : G) := rfl

end Subgroup.RightTransversal
