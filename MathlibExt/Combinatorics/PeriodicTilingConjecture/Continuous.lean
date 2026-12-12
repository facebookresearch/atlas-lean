/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Defs
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.ContinuousLib.Lattice
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.ContinuousLib.Rigidity

/-!
# From discrete to continuous aperiodic tilings

Section 2 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024): a rigid version `R_d` of the unit cube (Lemma 2.2), whose only tilings
of `ℝ^d` are translates of `ℤ^d`, turns an aperiodic tile `F ⊆ ℤ^d` into the aperiodic
continuous tile `F + R_d` (Theorem 2.1).

The rigid cube used here is `ContinuousLib.rigidCube`: the unit cube with `2d` small holes near
its centre, each moved by a unit vector `± e_j` to become a key in the neighbouring cube.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

open Set Bornology MeasureTheory
open scoped Pointwise
open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture
open MathlibExt.Combinatorics.PeriodicTiling.ContinuousLib

/-- **Lifting a discrete aperiodic tiling equation to a continuous one** (Greenfeld–Tao,
Theorem 2.1). If a finite non-empty set `F ⊆ ℤ^d` forms an aperiodic tiling equation, then some
bounded measurable set `σ ⊆ ℝ^d` of positive Lebesgue measure forms an aperiodic continuous tiling
equation. -/
theorem exists_aperiodicContinuous_of_aperiodic {d : ℕ} {F : Set (Fin d → ℤ)}
    (hfin : F.Finite) (hne : F.Nonempty) (h : IsAperiodicTilingEquation F) :
    ∃ σ : Set (Fin d → ℝ), IsBounded σ ∧ MeasurableSet σ ∧ 0 < volume σ ∧
      IsAperiodicContinuousTilingEquation σ := by
  classical
  set R := rigidCube d
  set σ : Set (Fin d → ℝ) := ⋃ f ∈ F, zcast f +ᵥ R
  have hmemσ : ∀ v x, x ∈ v +ᵥ σ ↔ ∃ f ∈ F, x ∈ (v + zcast f) +ᵥ R := by
    intro v x
    simp only [σ, mem_vadd_iff_sub_mem, mem_iUnion, exists_prop, sub_sub]
  obtain ⟨f₀, hf₀⟩ := hne
  refine ⟨σ, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · refine (isBounded_biUnion hfin).mpr fun f _ => ?_
    refine (isBounded_box (zcast f + fun _ => -1) 3).subset ?_
    rw [← vadd_box]
    exact vadd_set_mono rigidCube_subset_box
  · exact hfin.measurableSet_biUnion fun f _ => measurableSet_rigidCube.const_vadd _
  · refine lt_of_lt_of_le ?_ (measure_mono (subset_biUnion_of_mem (u := fun f => zcast f +ᵥ R) hf₀))
    rw [volume_vadd]
    exact pos_iff_ne_zero.mpr volume_rigidCube_ne_zero
  · -- A discrete tiling `F ⊕ A = ℤ^d` gives the continuous tiling `σ ⊕ A = ℝ^d`.
    obtain ⟨A, hA⟩ := h.solvable
    refine ⟨zcast '' A, Filter.Eventually.of_forall fun x => ?_⟩
    obtain ⟨m₀, hm₀⟩ := exists_mem_vadd_rigidCube x
    obtain ⟨⟨⟨a, ha⟩, ⟨f, hf⟩⟩, hsum, huniq⟩ := hA.existsUnique m₀
    refine ⟨zcast a, ⟨⟨a, ha, rfl⟩, (hmemσ _ _).mpr ⟨f, hf, ?_⟩⟩, ?_⟩
    · rw [← map_add]
      exact (show a + f = m₀ from hsum) ▸ hm₀
    · rintro w ⟨⟨a', ha', rfl⟩, hw⟩
      obtain ⟨f', hf', hx⟩ := (hmemσ _ _).mp hw
      rw [← map_add] at hx
      have hsum' : a' + f' = m₀ := eq_of_mem_vadd_rigidCube hx hm₀
      have := huniq ⟨⟨a', ha'⟩, ⟨f', hf'⟩⟩ hsum'
      rw [show a' = a from congrArg (fun p => (p.1 : Fin d → ℤ)) this]
  · -- Every continuous tiling set of `σ` comes from a discrete tiling set of `F`, hence is not
    -- periodic.
    intro Λ hΛ hper
    set T : Set (Fin d → ℝ) := {w | ∃ v ∈ Λ, ∃ f ∈ F, w = v + zcast f}
    have hT : IsContinuousTiling R T := by
      refine hΛ.mono fun x hx => ?_
      obtain ⟨v, ⟨hv, hxv⟩, huniq⟩ := hx
      obtain ⟨f, hf, hxf⟩ := (hmemσ v x).mp hxv
      refine ⟨v + zcast f, ⟨⟨v, hv, f, hf, rfl⟩, hxf⟩, ?_⟩
      rintro w ⟨⟨v', hv', f', hf', rfl⟩, hxw⟩
      have hvv : v' = v := huniq v' ⟨hv', (hmemσ v' x).mpr ⟨f', hf', hxw⟩⟩
      subst hvv
      have hff : f' = f := by
        refine eq_of_mem_vadd_rigidCube (x := x - v') ?_ ?_
        · rw [mem_vadd_iff_sub_mem, sub_sub, ← mem_vadd_iff_sub_mem]
          exact hxw
        · rw [mem_vadd_iff_sub_mem, sub_sub, ← mem_vadd_iff_sub_mem]
          exact hxf
      rw [hff]
    obtain ⟨t, ht⟩ := eq_range_of_isContinuousTiling_rigidCube hT
    have hΛsub : ∀ v ∈ Λ, ∃ a, v = t + zcast a := by
      intro v hv
      have : v + zcast f₀ ∈ T := ⟨v, hv, f₀, hf₀, rfl⟩
      rw [ht] at this
      obtain ⟨m, hm⟩ := this
      have hm' : t + zcast m = v + zcast f₀ := hm
      refine ⟨m - f₀, ?_⟩
      rw [map_sub, ← add_sub_assoc, hm', add_sub_cancel_right]
    -- Points of a set of positive measure at which the tiling condition holds.
    have hgood : ∀ B : Set (Fin d → ℝ), volume B ≠ 0 →
        ∃ x ∈ B, ∃! v, v ∈ Λ ∧ x ∈ v +ᵥ σ := by
      intro B hB
      by_contra hcon
      push Not at hcon
      exact hB (measure_mono_null (fun x hx => hcon x hx) (ae_iff.mp hΛ))
    set A : Set (Fin d → ℤ) := {a | t + zcast a ∈ Λ}
    have htile : IsTiling F A := by
      rw [IsTiling, AddSubgroup.isComplement_iff_existsUnique]
      intro n
      have hn : t + zcast n ∈ T := ht ▸ ⟨n, rfl⟩
      obtain ⟨v, hv, f, hf, hvf⟩ := hn
      obtain ⟨a, rfl⟩ := hΛsub v hv
      have hz : a + f = n := by
        apply zcast_injective
        rw [map_add, ← add_right_inj t, ← add_assoc, hvf]
      refine ⟨⟨⟨a, hv⟩, ⟨f, hf⟩⟩, hz, ?_⟩
      rintro ⟨⟨a', ha'⟩, ⟨f', hf'⟩⟩ hz'
      change a' + f' = n at hz'
      have hB : volume ((t + zcast n) +ᵥ R) ≠ 0 := by
        rw [volume_vadd]
        exact volume_rigidCube_ne_zero
      obtain ⟨x, hxB, hxP⟩ := hgood _ hB
      have h1 : x ∈ (t + zcast a) +ᵥ σ :=
        (hmemσ _ _).mpr ⟨f, hf, by rwa [add_assoc, ← map_add, hz]⟩
      have h2 : x ∈ (t + zcast a') +ᵥ σ :=
        (hmemσ _ _).mpr ⟨f', hf', by rwa [add_assoc, ← map_add, hz']⟩
      have haa : a' = a := zcast_injective (add_left_cancel (hxP.unique ⟨ha', h2⟩ ⟨hv, h1⟩))
      subst haa
      have hff : f' = f := add_left_cancel (hz'.trans hz.symm)
      subst hff
      rfl
    refine h.aperiodic A htile ?_
    obtain ⟨L, hdisc, hlat, s, hs⟩ := hper
    have hsΛ : ∀ x ∈ s, x ∈ Λ := fun x hx => by
      rw [hs]
      exact ⟨x, hx, 0, L.zero_mem, add_zero x⟩
    have hLint : ∀ l ∈ L, ∃ m, zcast m = l := by
      intro l hl
      have ht0 : t + zcast 0 ∈ T := ht ▸ ⟨0, rfl⟩
      obtain ⟨v, hv, -, -, -⟩ := ht0
      have hv' := hv
      rw [hs] at hv'
      obtain ⟨x, hx, -, -, -⟩ := hv'
      have hxl : x + l ∈ Λ := by
        rw [hs]
        exact ⟨x, hx, l, hl, rfl⟩
      obtain ⟨a₁, ha₁⟩ := hΛsub x (hsΛ x hx)
      obtain ⟨a₂, ha₂⟩ := hΛsub _ hxl
      refine ⟨a₂ - a₁, ?_⟩
      have hl' : l = (x + l) - x := by abel
      rw [map_sub, hl', ha₂, ha₁]
      abel
    set bfun : (Fin d → ℝ) → (Fin d → ℤ) := fun x =>
      if hx : ∃ a, x = t + zcast a then hx.choose else 0
    have hbfun : ∀ x ∈ Λ, x = t + zcast (bfun x) := by
      intro x hx
      have hex := hΛsub x hx
      simp only [bfun, hex, dite_true]
      exact hex.choose_spec
    refine ⟨L.toAddSubgroup.comap zcast, finiteIndex_comap_zcast L hLint, s.image bfun, ?_⟩
    ext a
    constructor
    · intro ha
      change t + zcast a ∈ Λ at ha
      rw [hs] at ha
      obtain ⟨x, hx, l, hl, hxl⟩ := ha
      have hxb := hbfun x (hsΛ x hx)
      refine ⟨bfun x, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx), a - bfun x, ?_,
        add_sub_cancel _ _⟩
      change zcast (a - bfun x) ∈ L
      have : zcast (a - bfun x) = l := by
        rw [hxb] at hxl
        change t + zcast (bfun x) + l = t + zcast a at hxl
        have hl' : l = (t + zcast (bfun x) + l) - (t + zcast (bfun x)) := by abel
        rw [map_sub, hl', hxl]
        abel
      rw [this]
      exact hl
    · rintro ⟨c, hc, z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
      change t + zcast (bfun x + z) ∈ Λ
      rw [map_add, ← add_assoc, ← hbfun x (hsΛ x hx), hs]
      exact ⟨x, hx, zcast z, hz, rfl⟩

end MathlibExt.Combinatorics.PeriodicTiling
