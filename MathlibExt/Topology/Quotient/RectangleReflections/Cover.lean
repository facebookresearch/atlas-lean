/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.RectangleReflections.Fibers
public import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic

/-!
# The exact covering locus of the marked torus quotient
-/

public noncomputable section
open Set Filter Metric Function Topology
namespace Topology.RectangleReflections

local notation "T" => Circle × Circle
local notation "C₂" => Multiplicative (ZMod 2)

private def conjugate (s : C₂) (p : T) : T := if s.toAdd = 0 then p else p⁻¹

private abbrev flips : MulAction C₂ T where
  smul := conjugate
  one_smul _ := rfl
  mul_smul s t p := by
    obtain ⟨s,rfl⟩ := Multiplicative.ofAdd.surjective s
    obtain ⟨t,rfl⟩ := Multiplicative.ofAdd.surjective t
    fin_cases s <;> fin_cases t <;> first | rfl | change p = (p⁻¹)⁻¹; simp

private lemma free_locus : IsCoveringMapOn marks (marks '' corners)ᶜ := by
  let _ : MulAction C₂ T := flips
  have : ContinuousConstSMul C₂ T := ⟨fun s => by
    change Continuous (conjugate s); unfold conjugate; split <;> fun_prop⟩
  have orb {p q : T} : marks p = marks q ↔ p ∈ MulAction.orbit C₂ q := by
    rw [eq_comm,marks_eq]; constructor
    · rintro (rfl|rfl)
      · exact ⟨1,rfl⟩
      · exact ⟨Multiplicative.ofAdd 1,rfl⟩
    · rintro ⟨s,rfl⟩; obtain ⟨s,rfl⟩ := Multiplicative.ofAdd.surjective s
      fin_cases s <;> first | exact Or.inl rfl | exact Or.inr rfl
  apply (marks_quotient.isCoveringMapOn_of_properlyDiscontinuousSMul (G := C₂) orb).mono
  intro y hy; obtain ⟨p,rfl⟩ := marks_onto y
  refine ⟨p,bot_unique ?_,rfl⟩; intro s hs
  obtain ⟨s,rfl⟩ := Multiplicative.ofAdd.surjective s; fin_cases s
  · exact Subgroup.one_mem _
  · exact (hy ⟨p,(corner_iff p).mpr (MulAction.mem_stabilizer_iff.mp hs).symm,rfl⟩).elim

private lemma corner_collision {p : T} (hp : p ∈ corners) {U : Set T} (hu : U ∈ 𝓝 p) :
    ¬ InjOn marks U := by
  intro inj; have invp : p⁻¹ = p := ((corner_iff p).mp hp).symm
  have cont : Tendsto (fun q : T => q⁻¹) (𝓝 p) (𝓝 p) := by
    have t : Tendsto (fun q : T => q⁻¹) (𝓝 p) (𝓝 p⁻¹) := continuous_inv.continuousAt
    rwa [invp] at t
  have both := inter_mem hu (cont hu)
  have : ConnectedSpace T := (torus_open zero_lt_one zero_lt_one).surjective.connectedSpace
    (torus_open zero_lt_one zero_lt_one).continuous
  have : Nontrivial T := ⟨⟨(1,1),(-1,1),fun e => by
    have k := congrArg (fun w : T => w.1.val.re) e; norm_num at k⟩⟩
  have inf := infinite_of_mem_nhds p both
  have fin : corners.Finite := ((finite_singleton (-1 : Circle)).insert 1).prod
    ((finite_singleton (-1 : Circle)).insert 1)
  apply inf; apply fin.subset
  intro q hq; apply (corner_iff q).mpr
  exact inj hq.1 hq.2 ((marks_eq q q⁻¹).mpr (Or.inr rfl))

/-- **The torus quotient is evenly covered exactly away from the four marked corner values.**
Every noncorner point of the pillowcase has an evenly covered neighborhood for the torus
projection. At each of the four corner classes no neighborhood of its torus lift is even mapped
injectively. Thus no corner has an evenly covered neighborhood.

Source: Derived here for the orientation-preserving orbit space posed as an exercise in
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§29, Problem 29.7x, printed p. 158. -/
theorem evenly_covered_iff (y : pillow) :
    IsEvenlyCovered marks y (marks ⁻¹' {y}) ↔ y ∉ marks '' corners := by
  refine ⟨?_,fun h => free_locus y h⟩
  rintro h ⟨p,hp,rfl⟩
  have hc : IsCoveringMapOn marks {marks p} := fun _ hy => (mem_singleton_iff.mp hy).symm ▸ h
  obtain ⟨U,hu,emb⟩ := (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mp
    hc.isLocalHomeomorphOn p rfl
  exact corner_collision hp hu (injOn_iff_injective.mpr emb.injective)

end Topology.RectangleReflections
