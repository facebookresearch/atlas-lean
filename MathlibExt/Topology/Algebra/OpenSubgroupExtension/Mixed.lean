/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.OpenSubgroupExtension.Swap
import Mathlib.Tactic

/-!
# Open overlap domains do not suffice without conjugation continuity
-/

public noncomputable section
open Set Function Topology
namespace Topology.OpenSubgroupExtension

local notation "R" => Multiplicative ℝ
local notation "P" => Fin 2 → R
local notation "G" => P ⋊[permute] Equiv.Perm (Fin 2)

private def observed (j : Fin 2) (T : GroupTopology R) : GroupTopology P := by
  let _ := T.toTopologicalSpace; have : IsTopologicalGroup R := T.toIsTopologicalGroup
  exact ⟨_,isTopologicalGroup_induced (Pi.evalMonoidHom (fun _ : Fin 2 => R) j)⟩

/-- **Mixed topology on the plane.** The group topology on $\mathbb R^2$, written
multiplicatively, induced by the usual topology on the first coordinate together with the
discrete topology on the second (the infimum of the two induced topologies). -/
def mixed : GroupTopology P := observed 0 ⟨inferInstance,inferInstance⟩ ⊓ observed 1 ⊥

lemma mixed_read : mixed.toTopologicalSpace =
    TopologicalSpace.induced (fun f : P => f 0) (inferInstance : TopologicalSpace R) ⊓
    TopologicalSpace.induced (fun f : P => f 1) (⊥ : TopologicalSpace R) := by rfl

private lemma ordinary_axis : Continuous[inferInstance,mixed.toTopologicalSpace]
    (fun x : R => (![x,1] : P)) := by
  unfold mixed; rw [GroupTopology.toTopologicalSpace_inf]
  apply (continuous_inf_rng (f := fun x : R => (![x,1] : P))
    (t₁ := (inferInstance : TopologicalSpace R))
    (t₂ := (observed 0 ⟨inferInstance,inferInstance⟩).1) (t₃ := (observed 1 ⊥).1)).mpr
  constructor
  · apply continuous_induced_rng.mpr; exact continuous_id
  · apply continuous_induced_rng.mpr; exact @continuous_const R R _ ⊥ 1

private lemma observe_discrete : Continuous[mixed.toTopologicalSpace,⊥] (fun f : P => f 1) :=
  continuous_le_dom inf_le_right continuous_induced_dom

private lemma all_domains (g : G) : overlap (SemidirectProduct.inl : P →* G) g = ⊤ := by
  apply top_unique; intro x _; change g*SemidirectProduct.inl x*g⁻¹ ∈ SemidirectProduct.inl.range
  rw [SemidirectProduct.range_inl_eq_ker_rightHom,MonoidHom.mem_ker]; simp

/-- **Even a normal plane need not extend with its prescribed topology as an open subgroup.**
Give the additive real plane its usual topology on the first coordinate and the discrete topology
on the second. Inside the abstract semidirect product by coordinate interchange the plane is
normal, so all partial conjugation domains are the whole plane. Nevertheless no ambient group
topology makes this prescribed plane an open embedded subgroup: the swap is not continuous.

Source: Derived here for the abelian topology-extension problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.1x, printed p. 151.
-/
theorem mixed_obstruction : (∀ g, overlap (SemidirectProduct.inl : P →* G) g = ⊤) ∧
    ¬ ∃ T : GroupTopology G, @IsOpenEmbedding P G mixed.toTopologicalSpace T.1
      SemidirectProduct.inl := by
  refine ⟨all_domains,?_⟩; rintro ⟨T,e⟩
  let _ := mixed.toTopologicalSpace; let _ := T.toTopologicalSpace
  have : IsTopologicalGroup G := T.toIsTopologicalGroup
  let s := Equiv.swap (0 : Fin 2) 1
  have c : Continuous (permute s) := by
    apply e.isInducing.continuous_iff.mpr
    have h : ((SemidirectProduct.inl : P →* G) ∘ permute s) =
        fun x => flip*SemidirectProduct.inl x*flip⁻¹ := by
      funext x; rw [Function.comp_apply,SemidirectProduct.inl_aut,map_inv]; rfl
    rw [h]; exact (continuous_const.mul e.continuous).mul continuous_const
  have chk := @Continuous.comp R P R _ mixed.1 ⊥ _ _ observe_discrete (c.comp ordinary_axis)
  have idc : Continuous[(inferInstance : TopologicalSpace R),⊥] (id : R → R) := by
    convert! chk using 1
  exact not_isOpen_singleton (0 : ℝ) (@Continuous.isOpen_preimage R R _ ⊥ id idc {1} trivial)

end Topology.OpenSubgroupExtension
