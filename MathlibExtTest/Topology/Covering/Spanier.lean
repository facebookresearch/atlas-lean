/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.Spanier
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.Topology.Covering.BasedIsomorphism
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Tactic

noncomputable section

open OpenCoverSubgroup Function FundamentalGroup Set Topology
open scoped unitInterval

namespace SpanierTest

private instance : LocallyPathConnectedSpace UnitAddCircle :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap.locallyPathConnectedSpace

-- Use an ordinary product torus, not a space supplied with a universal cover. A loop in
-- any unrestricted tail coordinate survives in its circle projection.
private abbrev Base := UnitAddCircle × UnitAddTorus ℕ
private def insertTail (n : ℕ) : C(UnitAddCircle, Base) :=
  ⟨fun t ↦ (0, Pi.single n t), continuous_const.prodMk
    (continuous_single (A := fun _ : ℕ ↦ UnitAddCircle) n)⟩
private def turn := AddCircle.zsmulLoop 1 0 1
private def tailLoop (n : ℕ) : Path (0 : Base) 0 :=
  (turn.map (insertTail n).continuous).cast (by simp [insertTail]; rfl) (by simp [insertTail]; rfl)
private lemma tail_nonzero (n : ℕ) : fromPath (.mk (tailLoop n)) ≠ 1 := by
  intro he
  let v : C(Base, UnitAddCircle) := ⟨fun x ↦ x.2 n, (continuous_apply n).comp continuous_snd⟩
  have h := congrArg (map v 0) he
  rw [map_one] at h
  change fromPath (.mk ((tailLoop n).map v.continuous)) =
    (1 : FundamentalGroup UnitAddCircle 0) at h
  have hp : (tailLoop n).map v.continuous = turn := by
    apply Path.ext; funext t
    change Pi.single (M := fun _ : ℕ ↦ UnitAddCircle) n (turn t) n = _; simp
  rw [hp] at h
  have hh := AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 1
  change AddCircle.windingNumber (fromPath (.mk turn)) = 1 at hh
  rw [h] at hh; change (AddCircle.windingNumberIso (0 : UnitAddCircle) 1).toAdd = 1 at hh
  rw [map_one] at hh; exact (by decide : (0 : ℤ) ≠ 1) hh

private lemma no_trivial_image : ¬ Admits (⊥ : Subgroup (FundamentalGroup Base 0)) := by
  rintro ⟨𝒰, ho, hcover, hsub⟩; obtain ⟨V, hV, hv⟩ := hcover 0
  let slice : C(UnitAddTorus ℕ, Base) := ⟨fun x ↦ (0, x), continuous_const.prodMk continuous_id⟩
  have hO := (ho _ hV).preimage slice.continuous
  obtain ⟨F, U, hU, hUV⟩ := isOpen_pi_iff.mp hO 0 hv
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset F
  have hloop (t : I) : tailLoop n t ∈ V := by
    change (Pi.single (M := fun _ : ℕ ↦ UnitAddCircle) n (turn t)) ∈ slice ⁻¹' V
    apply hUV; intro j hj; change Pi.single (M := fun _ : ℕ ↦ UnitAddCircle) n (turn t) j ∈ U j
    have hne : j ≠ n := fun e ↦ hn (e ▸ hj)
    rw [Pi.single_eq_of_ne hne]; exact (hU j hj).2
  have hg := (group_le_iff _ 𝒰).mp hsub V hV 0 (.refl 0) (tailLoop n) hloop
  apply tail_nonzero n; change fromPath _ = 1 at hg
  change fromPath (((Path.Homotopic.Quotient.refl 0).trans (.mk (tailLoop n))).trans (.refl 0)) =
    1 at hg
  simpa only [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl] using hg

-- Despite that obstruction, unwrapping just the first circle is an infinite-sheeted cover.
private def unwrap : ℝ × UnitAddTorus ℕ → Base :=
  Prod.map ((↑) : ℝ → UnitAddCircle) id
private lemma cov : IsCoveringMap unwrap :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap (Homeomorph.refl (UnitAddTorus ℕ)).isCoveringMap
private def mark₀ : unwrap ⁻¹' {(0 : Base)} := ⟨0, rfl⟩
private abbrev K := imageGroup cov mark₀

example : ¬ SemilocallySimplyConnectedSpace Base ∧
    ¬ Realized (⊥ : Subgroup (FundamentalGroup Base 0)) ∧ Realized K := by
  refine ⟨fun h ↦ no_trivial_image (admits_of_semilocal _),
    fun h ↦ no_trivial_image ((realized_iff _).mp h), (realized_iff _).mpr (admissible_image ..)⟩

example : ∃ h : Space K ≃ₜ ℝ × UnitAddTorus ℕ, h (mark K) = 0 ∧ unwrap ∘ h = endpoint K := by
  let hc := covering K (admissible_image cov mark₀)
  apply (hc.exists_based_homeomorph_iff_range_eq cov ⟨mark K, endpoint_mark K⟩ mark₀).mpr
  exact marked_range K hc

-- Each single tail-coordinate turn belongs to the realized image, whereas the first turn
-- lifts from the mark to real coordinate one and does not close.
example (n : ℕ) : fromPath (.mk (tailLoop n)) ∈ K := by
  apply (cov.mem_range_mapOfEq_iff_monodromy_eq mark₀ _).mpr
  let l : C(I, ℝ × UnitAddTorus ℕ) :=
    ⟨fun t ↦ (0, (tailLoop n t).2),
      continuous_const.prodMk (continuous_snd.comp (tailLoop n).continuous)⟩
  have h₀ : l 0 = mark₀.val := Prod.ext rfl (congrArg (fun z : Base ↦ z.2) (tailLoop n).source)
  exact Subtype.ext ((cov.monodromy_eq_apply_one (Γ := l) rfl h₀).trans
    (Prod.ext rfl (congrArg (fun z : Base ↦ z.2) (tailLoop n).target)))
private def firstTurn : Path (0 : Base) 0 :=
  (turn.map (show Continuous fun z : UnitAddCircle ↦ (z, (0 : UnitAddTorus ℕ)) from
    continuous_id.prodMk continuous_const)).cast (by rfl) (by rfl)
example : fromPath (.mk firstTurn) ∉ K := by
  intro h; have hc := (cov.mem_range_mapOfEq_iff_monodromy_eq mark₀ _).mp h
  let l : C(I, ℝ × UnitAddTorus ℕ) := ⟨fun t ↦ ((t : ℝ), 0),
    continuous_subtype_val.prodMk continuous_const⟩
  have hl : unwrap ∘ l = firstTurn := by
    funext t; refine Prod.ext ?_ rfl; change (↑(t : ℝ) : UnitAddCircle) = turn t
    simp [turn, AddCircle.zsmulLoop]
  have he := cov.monodromy_eq_apply_one (Γ := l) hl (show l 0 = mark₀.val from rfl)
  have bad := congrArg Prod.fst ((congrArg Subtype.val hc).symm.trans he)
  exact (by norm_num : (0 : ℝ) ≠ 1) bad

-- Infinitely many distinct marked lifts lie over zero. The normal-core factor theorem
-- applies to this cover without a finiteness witness or a simply connected cover of Base.
private def intSheet (k : ℤ) : unwrap ⁻¹' {(0 : Base)} := ⟨((k : ℝ), 0), by
  change ((↑(k : ℝ) : UnitAddCircle), (0 : UnitAddTorus ℕ)) = (0, 0)
  exact Prod.ext ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩) rfl⟩
example : Infinite (unwrap ⁻¹' {(0 : Base)}) :=
  Infinite.of_injective intSheet (fun _ _ h ↦ Int.cast_injective (α := ℝ)
    (congrArg (fun z ↦ z.val.1) h))
example : IsQuotientCoveringMap (endpoint K.normalCore) (deck (endpoint K.normalCore)) ∧
    ∃! q : C(Space K.normalCore, ℝ × UnitAddTorus ℕ), q (mark K.normalCore) = 0 ∧
      unwrap ∘ q = endpoint K.normalCore ∧ IsCoveringMap q ∧ Surjective q :=
  core_dominates cov mark₀

end SpanierTest
