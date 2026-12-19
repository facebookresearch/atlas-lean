/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.CylinderPasting
import Mathlib.Analysis.Real.Cardinality

/-! # Tests of the cylinder pasting topology -/

open Set Topology Filter Function Topology.CylinderPasting
open scoped unitInterval
noncomputable section
namespace CylinderPastingTest

-- Every finite-support vector lies in this side of the Boolean cube. The all-true
-- vector does not, but is the limit along the directed system of finite coordinate sets.
private abbrev Cube := ℝ → Bool
private def support (x : Cube) := {i | x i = true}
private def sigmaSide : Set Cube := {x | (support x).Countable}

private theorem side_not_closed : ¬ IsClosed sigmaSide := by
  classical
  let f (s : Finset ℝ) : Cube := fun i ↦ decide (i ∈ s)
  have lim : Tendsto f atTop (𝓝 (fun _ : ℝ ↦ true)) := tendsto_pi_nhds.mpr fun i ↦
    tendsto_const_nhds.congr' ((eventually_ge_atTop ({i} : Finset ℝ)).mono fun s hs ↦ by
      simp [f, show i ∈ s from hs (Finset.mem_singleton_self i)])
  have hmem (s : Finset ℝ) : f s ∈ sigmaSide := by
    change (support (f s)).Countable
    exact s.finite_toSet.countable.mono fun i h ↦ of_decide_eq_true h
  intro hc; have h := hc.mem_of_tendsto lim (.of_forall hmem)
  exact Cardinal.not_countable_real ((show (support (fun _ ↦ true)).Countable from h).mono
    (fun _ _ ↦ rfl))

-- Any sequence eventually in the side is eventually confined to one compact subcube
-- with countably many active coordinates. Thus the general criterion really goes beyond
-- closed inclusions, even with a compact Hausdorff ambient space.
private theorem side_countablyCompact : IsCountablyCompact sigmaSide := by
  classical
  apply IsCountablyCompact.of_seq_clusterPt; intro u hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let S := ⋃ n : ℕ, support (u (n + N))
  have hS : S.Countable := countable_iUnion fun n ↦ (hN _ (by omega) : u (n + N) ∈ sigmaSide)
  let K : Set Cube := ⋂ i ∈ Sᶜ, (fun x : Cube ↦ x i) ⁻¹' {false}
  have hK : IsCompact K := (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_apply i)).isCompact
  have sub : K ⊆ sigmaSide := by
    intro x hx; apply hS.mono; intro i hi; by_contra h
    have e : x i = false := mem_iInter₂.mp hx i h
    exact Bool.noConfusion (e.symm.trans (show x i = true from hi))
  have ev : ∀ᶠ n in atTop, u n ∈ K := by
    filter_upwards [eventually_ge_atTop N] with n hn
    apply mem_iInter₂.mpr; intro i hi; change u n i = false
    cases h : u n i with
    | false => rfl
    | true =>
      apply (hi _).elim
      exact mem_iUnion.mpr ⟨n - N, by rwa [Nat.sub_add_cancel hn]⟩
  obtain ⟨a, ha, hl⟩ := hK.isCountablyCompact.seq_clusterPt u ev
  exact ⟨a, sub ha, hl⟩

example : IsQuotientMap (paste (0 : I) sigmaSide) ∧ ¬ IsClosed sigmaSide :=
  ⟨isQuotientMap_of_countablyCompact _ side_countablyCompact, side_not_closed⟩

-- An open real half-line fails, whereas its closure admits quotient pasting.
example : ¬ IsQuotientMap (paste (0 : I) (Ioi (0 : ℝ))) ∧
    IsQuotientMap (paste (0 : I) (Ici (0 : ℝ))) := by
  refine ⟨fun q ↦ ?_, isQuotientMap_of_isClosed _ _ isClosed_Ici⟩
  have e := ((isQuotientMap_iff_isClosed _).mp q).closure_eq
  rw [closure_Ioi] at e
  have mem : (0 : ℝ) ∈ Ioi 0 := e ▸ (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  exact (lt_irrefl (0 : ℝ)) mem

-- A two-point parameter space with the indiscrete topology: its chosen point is not closed,
-- yet a nonempty proper closed side still admits quotient pasting.
private def Indisc := Bool
private instance : TopologicalSpace Indisc := ⊤

example : ¬ IsClosed ({(true : Indisc)} : Set Indisc) ∧
    IsQuotientMap (paste (true : Indisc) (Icc (0 : ℝ) 1)) := by
  refine ⟨fun h ↦ ?_, isQuotientMap_of_isClosed _ _ isClosed_Icc⟩
  rcases (TopologicalSpace.isOpen_top_iff _).mp (isOpen_compl_iff.mpr h) with e | e
  · have hf : (false : Indisc) ∈ ({(true : Indisc)}ᶜ : Set Indisc) := fun h' ↦ Bool.noConfusion h'
    rw [e] at hf; exact hf
  · have ht : (true : Indisc) ∈ ({(true : Indisc)}ᶜ : Set Indisc) := e ▸ mem_univ _
    exact ht rfl

example : (Icc (0 : ℝ) 1).Nonempty ∧ Icc (0 : ℝ) 1 ≠ univ :=
  ⟨⟨0, le_rfl, zero_le_one⟩, fun e ↦ by
    have h : (2 : ℝ) ∈ Icc (0 : ℝ) 1 := e ▸ mem_univ _
    exact absurd h.2 (by norm_num)⟩

end CylinderPastingTest
