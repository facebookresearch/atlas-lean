/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Data.Set.Finite.Lattice

/-!
# Compact support for translates of lifted closed cells

A free quotient covering supplies locally separated sheets. Over a Hausdorff base the graphs
of the translations are locally finite even away from pairs of points in the same fiber.
Consequently a compact set can meet only finitely many translates of any compact carrier.
-/

public noncomputable section

open Topology Set Filter
open scoped Topology Pointwise

namespace CoverCochains

variable {G E X : Type*} [Group G] [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
variable [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
include hp

/-- **Local finiteness of translation graphs in a quotient cover.** For a quotient
covering $p:E\to X$ by $G$ with Hausdorff base, the graphs $\{(x,gx):x\in E\}$ form a
locally finite family in $E\times E$. In particular no local compactness assumption on the
total space is required for this assertion.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, proof of Proposition 3H.5, printed p. 335, for finiteness
along deck translates of lifted cells. The graph criterion for quotient covers is derived here. -/
theorem locallyFinite_graphs : LocallyFinite (fun g : G => {v : E × E | g • v.1 = v.2}) := by
  have := hp.toContinuousConstSMul
  rintro ⟨x,y⟩; by_cases he : p y = p x
  · obtain ⟨a,rfl⟩ := hp.apply_eq_iff_mem_orbit.mp he
    obtain ⟨U,hu,hs⟩ := hp.disjoint x
    refine ⟨U ×ˢ (a • U), prod_mem_nhds hu (smul_mem_nhds_smul a hu),
      (finite_singleton a).subset ?_⟩
    rintro g ⟨⟨v,w⟩,hvw,hv,hw⟩
    obtain ⟨z,hz,he⟩ := hw
    change a • z = w at he
    have e : (a⁻¹ * g) • v = z := by rw [mul_smul, show g • v = w from hvw, ← he, inv_smul_smul]
    exact inv_mul_eq_one.mp (hs _ ⟨z, ⟨v,hv,e⟩, hz⟩) |>.symm
  · let O := {z : E × E | p z.2 ≠ p z.1}
    have ho : IsOpen O := isOpen_ne_fun (hp.continuous.comp continuous_snd)
      (hp.continuous.comp continuous_fst)
    refine ⟨O, ho.mem_nhds he, finite_empty.subset ?_⟩
    rintro g ⟨⟨v,w⟩,hvw,hn⟩; exact (hn (hvw ▸ hp.map_smul g)).elim

lemma compact_translates {K L : Set E} (hK : IsCompact K) (hL : IsCompact L) :
    {g : G | (((g • ·) '' K) ∩ L).Nonempty}.Finite := by
  apply ((locallyFinite_graphs hp).finite_nonempty_inter_compact (hK.prod hL)).subset
  rintro g ⟨y,⟨x,hx,rfl⟩,hy⟩; exact ⟨(x,g • x), rfl, hx, hy⟩

variable {I : Type*} [Finite I]

/-- **Compact support is finite support on the translated cells.** Let a finite set of
nonempty compact carriers $D_i$ in a quotient cover over a Hausdorff space specify chosen
lifts. A scalar function on $I\times G$ has finite support if and only if some compact set
in the total space meets $gD_i$ for each nonzero entry $(i,g)$. No finiteness of $G$ is needed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Proposition 3H.5 and its proof, printed pp. 334–335, for finite
cellular cochains in the universal cover. The compact-carrier criterion is derived here. -/
theorem compact_support_iff {D : I → Set E} (hD : ∀ i, IsCompact (D i))
    (hne : ∀ i, (D i).Nonempty) (w : I × G → ℤ) :
    (Function.support w).Finite ↔ ∃ K : Set E, IsCompact K ∧ ∀ i g, w (i,g) ≠ 0 →
      (((g • ·) '' D i) ∩ K).Nonempty := by
  have := hp.toContinuousConstSMul
  constructor
  · intro h; let T (z : I × G) := (z.2 • ·) '' D z.1
    refine ⟨⋃ z ∈ Function.support w, T z, h.isCompact_biUnion fun z _ =>
      (hD z.1).image (continuous_const_smul z.2), ?_⟩
    intro i g hw; obtain ⟨x,hx⟩ := hne i
    refine ⟨g • x, mem_image_of_mem _ hx, mem_biUnion (x := (i,g)) hw ?_⟩
    exact (show g • x ∈ T (i,g) from mem_image_of_mem _ hx)
  · rintro ⟨K,hK,hw⟩
    apply (finite_iUnion (fun i : I => (compact_translates hp (hD i) hK).image (Prod.mk i))).subset
    rintro ⟨i,g⟩ hg; exact mem_iUnion.mpr ⟨i, ⟨g,hw i g hg,rfl⟩⟩

end CoverCochains
