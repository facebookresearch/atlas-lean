/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import MathlibExt.Topology.Homotopy.SphereSimplyConnected

/-!
# The antipodal cover of real projective space

The unit sphere maps to the space of real lines by taking the span of a vector. This is a
two-sheeted cover. When the sphere is simply connected, the two elements of the fundamental
group of projective space are distinguished by the endpoint of a lifted loop: it returns to
the starting unit vector or arrives at its negative.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Example 0.4,
  p. 6, and §1.3, Example 1.43, p. 74. Page numbers here are those of that edition.
-/

open Metric Function Set Topology NormedSpace FundamentalGroup CategoryTheory
open scoped LinearAlgebra.Projectivization Topology

noncomputable section

namespace Projectivization

private abbrev Signs := sphere (0 : ℝ) 1

private lemma sign_cases (r : Signs) : r = 1 ∨ r = -1 := by
  have h := (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp (mem_sphere_zero_iff_norm.mp r.2)
  exact h.imp (fun e ↦ Subtype.ext e) (fun e ↦ Subtype.ext e)

private lemma neg_one_ne_one : (-1 : Signs) ≠ 1 := by
  intro h
  have e := congrArg Subtype.val h
  norm_num at e

private def signEquiv : Signs ≃* Multiplicative (ZMod 2) where
  toFun s := Multiplicative.ofAdd (if s = 1 then 0 else 1)
  invFun z := if z.toAdd = 0 then 1 else -1
  left_inv s := by rcases sign_cases s with rfl | rfl <;> simp [neg_one_ne_one]
  right_inv z := by
    apply Multiplicative.toAdd.injective
    change (if (if z.toAdd = 0 then (1 : Signs) else -1) = 1 then (0 : ZMod 2) else 1) = z.toAdd
    have hz : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases hz z.toAdd with h | h <;> simp [h, neg_one_ne_one]
  map_mul' r s := by
    apply Multiplicative.toAdd.injective
    change (if r * s = 1 then (0 : ZMod 2) else 1) =
      (if r = 1 then 0 else 1) + (if s = 1 then 0 else 1)
    have hm : (-1 : Signs) * -1 = 1 := Subtype.ext (by change (-1 : ℝ) * -1 = 1; norm_num)
    have hz : (1 : ZMod 2) + 1 = 0 := by decide
    rcases sign_cases r with rfl | rfl <;> rcases sign_cases s with rfl | rfl <;>
      simp [hm, neg_one_ne_one, hz]

variable {E : Type*} [NormedAddCommGroup E]

section

variable [NormedSpace ℝ E]

/-- **Projection of the unit sphere to the space of real lines.** For a real normed space $E$,
this is the continuous map sending each unit vector to the one-dimensional real subspace it spans.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=15),
online edition, Example 0.4, p. 6, for a finite-dimensional Euclidean space. -/
@[expose] public def sphereProjection : C(sphere (0 : E) 1, ℙ ℝ E) :=
  ⟨fun v ↦ mk ℝ v.val (ne_zero_of_mem_sphere one_ne_zero v), continuous_mk continuous_subtype_val _⟩

private lemma quotient_sphereProjection : IsQuotientMap (sphereProjection (E := E)) := by
  let N : {v : E // v ≠ 0} → sphere (0 : E) 1 := fun v ↦
    ⟨normalize v.val, mem_sphere_zero_iff_norm.mpr (norm_normalize_eq_one_iff.mpr v.2)⟩
  have hN : Continuous N := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.norm.inv₀ (fun v ↦ norm_ne_zero_iff.mpr v.2)).smul
      continuous_subtype_val
  apply IsQuotientMap.of_comp hN sphereProjection.continuous
  have h : sphereProjection ∘ N = mk' ℝ := by
    funext v
    exact (mk_eq_mk_iff' ..).mpr ⟨‖v.val‖⁻¹, rfl⟩
  rw [h]
  exact isQuotientMap_mk'

/-- **The antipodal action makes the unit sphere a cover of real projective space.**
For a real normed space $E$, the map from the unit sphere to the space of lines in $E$ is a
quotient covering map for the action of $\{1,-1\}$ by scalar multiplication. Its fibres are the
orbits, and every unit vector has a neighbourhood disjoint from its antipodal translate.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=83),
online edition, §1.3, Example 1.43, p. 74, for the Euclidean unit sphere and real projective
space; here no finite-dimensionality or inner product is required. -/
public theorem isQuotientCoveringMap_sphereProjection :
    IsQuotientCoveringMap (sphereProjection (E := E)) (sphere (0 : ℝ) 1) where
  __ := quotient_sphereProjection
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := by
    intro v w
    constructor
    · intro h
      obtain ⟨r, hr⟩ := (mk_eq_mk_iff' ..).mp h
      have hn : ‖r‖ = 1 := by
        simpa [norm_smul, mem_sphere_zero_iff_norm.mp v.2, mem_sphere_zero_iff_norm.mp w.2]
          using congrArg norm hr
      exact ⟨⟨r, mem_sphere_zero_iff_norm.mpr hn⟩, Subtype.ext hr⟩
    · rintro ⟨r, rfl⟩
      exact (mk_eq_mk_iff' ..).mpr ⟨r.val, rfl⟩
  disjoint v := by
    obtain ⟨U, V, hU, hV, hv, hn, hd⟩ := t2_separation (ne_neg_of_mem_unit_sphere ℝ v)
    refine ⟨U ∩ (fun w : sphere (0 : E) 1 ↦ -w) ⁻¹' V,
      (hU.inter (hV.preimage continuous_neg)).mem_nhds ⟨hv, hn⟩, ?_⟩
    intro r hr
    rcases sign_cases r with hh | rfl
    · exact hh
    · obtain ⟨_, ⟨w, hw, rfl⟩, hs⟩ := hr
      have eqn : (-1 : Signs) • w = -w := Subtype.ext (neg_one_smul ℝ _)
      have hu : -w ∈ U := by rw [← eqn]; exact hs.1
      exact False.elim (Set.disjoint_left.mp hd hu hw.2)

/-- **Each real projective point has two lifts to the unit sphere.** For each line in a real
normed space, the fibre of the unit-sphere projection over that line has cardinality two.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=15),
online edition, Example 0.4, p. 6, and §1.3, Example 1.43, p. 74, for real projective
$n$-space. The cardinality assertion here applies to lines in any real normed space. -/
public theorem natCard_fiber_sphereProjection (x : ℙ ℝ E) :
    Nat.card ((sphereProjection (E := E)) ⁻¹' {x}) = 2 := by
  let h := isQuotientCoveringMap_sphereProjection (E := E)
  obtain ⟨v, hv⟩ := h.surjective x
  rw [Nat.card_congr (h.fiberEquivGroup ⟨v, hv⟩), Nat.card_congr signEquiv.toEquiv]
  change Nat.card (ZMod 2) = 2
  simp

end

variable [InnerProductSpace ℝ E]

/-- **The antipodal lift detects the generator of the fundamental group of real projective space.**
Let $E$ be a real inner product space of dimension greater than two. At any line $x$ the
fundamental group of its real projective space is isomorphic to $\mathbb Z/2\mathbb Z$.
Under this isomorphism a loop represents the nonzero element if and only if a lift of the loop
to the unit sphere ends at the negative of its starting point, for any choice of lift.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=83),
online edition, §1.3, Example 1.43, p. 74, for $\mathbb{RP}^n$ with $n\ge 2$. Here $E$ may
also have infinite dimension, with projective space given its norm-quotient topology. -/
public theorem exists_fundamentalGroup_equiv_zmodTwo (hE : 2 < Module.rank ℝ E) (x : ℙ ℝ E) :
    ∃ F : FundamentalGroup (ℙ ℝ E) x ≃* Multiplicative (ZMod 2),
      ∀ (γ : Path x x) (Γ : C(unitInterval, sphere (0 : E) 1)), sphereProjection ∘ Γ = γ →
        ((F (fromPath (.mk γ))).toAdd = 1 ↔ Γ 1 = -Γ 0) := by
  have := simplyConnectedSpace_sphere (E := E) hE
  let hp := isQuotientCoveringMap_sphereProjection (E := E)
  obtain ⟨v, hv⟩ := hp.surjective x
  let e : sphereProjection ⁻¹' {x} := ⟨v, hv⟩
  let F := ((hp.fundamentalGroupEquiv e).trans MulOpposite.opMulEquiv.symm).trans signEquiv
  refine ⟨F, fun γ Γ hl ↦ ?_⟩
  let b : sphereProjection ⁻¹' {x} := ⟨Γ 0, (congrFun hl 0).trans γ.source⟩
  have hb := hp.fundamentalGroupEquiv_eq (e := e) b
  let g : Signs := ((hp.fundamentalGroupEquiv b) (fromPath (.mk γ))).unop
  have hg : g • Γ 0 = Γ 1 := by
    have hz := hp.unop_fundamentalGroupToMulOpposite_smul (e := b) (γ := fromPath (.mk γ))
    exact hz.trans (hp.isCoveringMap.monodromy_eq_apply_one hl rfl)
  change (signEquiv (((hp.fundamentalGroupEquiv e) _).unop)).toAdd = 1 ↔ _
  rw [hb]
  change (if g = 1 then (0 : ZMod 2) else 1) = 1 ↔ _
  rcases sign_cases g with h | h
  · rw [h, one_smul] at hg
    simp [h, ← hg, ne_neg_of_mem_unit_sphere ℝ (Γ 0)]
  · rw [h, ite_eq_right neg_one_ne_one]
    rw [h] at hg
    have neg : (-1 : Signs) • Γ 0 = -Γ 0 := Subtype.ext (neg_one_smul ℝ _)
    exact iff_of_true rfl (hg.symm.trans neg)

end Projectivization

end
