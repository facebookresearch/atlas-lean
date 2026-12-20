/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FunProp

/-! # The complex characters of a countably generated discrete free abelian group -/

namespace MetaMathlibExt
open Filter Topology Set
private abbrev G := Multiplicative (ℕ →₀ ℤ)
private noncomputable abbrev gen (i : ℕ) : G := Multiplicative.ofAdd (Finsupp.single i 1)
private def hom (z : ℕ → ℂˣ) : G →* ℂˣ where
  toFun x := x.toAdd.prod (fun i n ↦ z i ^ n)
  map_one' := Finsupp.prod_zero_index
  map_mul' _ _ := Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add ..)

private lemma nocpt : ¬WeaklyLocallyCompactSpace (ℕ → ℂˣ) := by
  intro C
  obtain ⟨K,A,B⟩ := exists_compact_mem_nhds (1:ℕ → ℂˣ)
  rw [nhds_pi,Filter.mem_pi] at B
  obtain ⟨I,fin,t,H,S⟩ := B; obtain ⟨i,ni⟩ := fin.exists_notMem
  obtain ⟨b,bound⟩ := A.bddAbove_image (f:=fun z : ℕ → ℂˣ ↦ ‖((z i:ℂˣ):ℂ)‖) (by fun_prop)
  obtain ⟨n,hn⟩ := exists_nat_gt (max b 1)
  have pos : 0<(n:ℝ) := lt_trans (lt_max_of_lt_right (by norm_num : (0:ℝ)<1)) hn
  let u := Units.mk0 (n:ℂ) (by exact_mod_cast pos.ne')
  let z := Function.update (1:ℕ → ℂˣ) i u
  have zk : z∈K := S (fun j hj ↦ by
    have ne : j≠i := by rintro rfl; exact ni hj
    simpa [z,Function.update_of_ne ne] using mem_of_mem_nhds (H j))
  have L := bound (mem_image_of_mem _ zk)
  change ‖((z i:ℂˣ):ℂ)‖≤b at L
  simpa [z,u] using (not_le_of_gt ((le_max_left b 1).trans_lt hn)) (by simpa [z,u] using L)

/-- **The complex character group of a discrete free abelian group need not be locally compact.**
For the countable direct sum of copies of $\mathbb Z$ with the discrete topology, evaluation
on the free generators is a multiplicative homeomorphism from its group of continuous
$\mathbb C^\times$-valued characters in the compact-open topology onto the product of
countably many copies of $\mathbb C^\times$, and this character group is not locally compact.

Source: K. Conrad, [*Local compactness of character groups by Ascoli*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/loccptascoli.pdf),
Remark 2.6, p. 4. -/
public theorem free_abelian_complex_character_group_not_locally_compact :
    let G := Multiplicative (ℕ →₀ ℤ)
    letI : TopologicalSpace G := ⊥
    ∃ e : (G →ₜ* ℂˣ) ≃ₜ (ℕ → ℂˣ),
      (∀ (χ : G →ₜ* ℂˣ) i, e χ i = χ (Multiplicative.ofAdd (Finsupp.single i 1))) ∧
      (∀ (χ φ : G →ₜ* ℂˣ), e (χ * φ) = e χ * e φ) ∧ ¬LocallyCompactSpace (G →ₜ* ℂˣ) := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  let inv (z : ℕ → ℂˣ) : G →ₜ* ℂˣ := ⟨hom z,continuous_of_discreteTopology⟩
  let ev (χ : G →ₜ* ℂˣ) (i : ℕ) := χ (gen i)
  have right (z : ℕ → ℂˣ) : ev (inv z)=z := by
    funext i; change (Finsupp.single i (1:ℤ)).prod _ = _
    rw [Finsupp.prod_single_index (zpow_zero _),zpow_one]
  have left (χ : G →ₜ* ℂˣ) : inv (ev χ)=χ := by
    apply DFunLike.ext; intro x
    change (inv (ev χ)) (Multiplicative.ofAdd x.toAdd)=χ (Multiplicative.ofAdd x.toAdd)
    generalize x.toAdd=y; induction y using Finsupp.induction_linear with
    | zero => exact (map_one _).trans (map_one _).symm
    | add x y hx hy =>
      exact (map_mul _ _ _).trans ((congrArg₂ (·*·) hx hy).trans (map_mul _ _ _).symm)
    | single i n =>
      change (Finsupp.single i n).prod _ = _
      rw [Finsupp.prod_single_index (zpow_zero _)]
      have E : Multiplicative.ofAdd (Finsupp.single i n)=(gen i)^n := by
        change Finsupp.single i n=n • Finsupp.single i (1:ℤ); simp
      rw [E,map_zpow]
  have ci : Continuous inv := by
    apply (ContinuousMonoidHom.isInducing_toContinuousMap G ℂˣ).continuous_iff.mpr
    apply ContinuousMap.isHomeomorph_coe.isInducing.continuous_iff.mpr
    apply continuous_pi; intro v
    change Continuous (fun z : ℕ → ℂˣ ↦ ∏ i ∈ v.toAdd.support, z i ^ v.toAdd i)
    apply continuous_finsetProd; intro i _; exact (continuous_zpow _).comp (continuous_apply i)
  let e : (G →ₜ* ℂˣ) ≃ₜ (ℕ → ℂˣ) := ⟨⟨ev,inv,left,right⟩,
    continuous_pi (fun i ↦ continuous_eval_const (gen i)),ci⟩
  refine ⟨e,fun _ _ ↦ rfl,fun _ _ ↦ rfl,?_⟩
  intro L; exact nocpt (e.isOpenQuotientMap.weaklyLocallyCompactSpace)

end MetaMathlibExt
