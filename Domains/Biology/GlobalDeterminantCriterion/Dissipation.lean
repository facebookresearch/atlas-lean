/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.GlobalDeterminantCriterion.Flow

/-!
# Consequences of dissipativity

For a dissipative admissible reaction system, on a class `P_c` with a compact absorbing set `K`:
points that the flow returns to after a positive time (in particular equilibria) lie in `K`, and
there is a compact set `A ⊆ P_c` into which the flow carries each compact subset of `P_c` from
some time on.

## References

* C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, "Identifying parameter regions for
  multistationarity", PLoS Computational Biology 13 (2017) e1005751, arXiv:1608.03993,
  Supporting Information, Definition 2 (dissipativity).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

namespace WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

variable {n ℓ d : ℕ} {G : ReactionSystem n ℓ} {W : Matrix (Fin d) (Fin n) ℝ} {c : Fin d → ℝ}

theorem isClosed_classSet : IsClosed (classSet W c) := by
  have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {x : Fin n → ℝ | W.mulVec x = c} :=
    isClosed_eq (Continuous.matrix_mulVec continuous_const continuous_id) continuous_const
  exact h1.inter h2

/-- A constant trajectory sits at each equilibrium. -/
theorem ReactionSystem.flow_eq_self_of_f_eq_zero (hG : G.Admissible) {x : Fin n → ℝ}
    (hx : G.f x = 0) {t : ℝ} (ht : 0 ≤ t) : G.flow t x = x :=
  G.flow_eq hG (y := fun _ => x) ⟨rfl, fun _ _ => by rw [hx]; exact hasDerivAt_const _ _⟩ ht

section Dissipative

variable (hG : G.Admissible) (hex : ∀ x ∈ classSet W c, ∃ y, G.IsTrajectory x y)
  {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKc : K ⊆ classSet W c)
  (habs : ∀ x ∈ classSet W c, ∀ᶠ t in atTop, G.flow t x ∈ K)
include hG hex habs

/-- **Periodic points lie in the absorbing set.** A point of `P_c` that the flow returns to after a
positive time lies in `K`. -/
theorem ReactionSystem.mem_of_flow_eq_self {x : Fin n → ℝ} (hx : x ∈ classSet W c) {τ : ℝ}
    (hτ : 0 < τ) (hfix : G.flow τ x = x) : x ∈ K := by
  have hk : ∀ k : ℕ, G.flow (k * τ) x = x := by
    intro k
    induction k with
    | zero => simpa using G.flow_zero (hex x hx)
    | succ k ih =>
      have := G.flow_add hG hex hx (s := k * τ) (t := τ) (by positivity) hτ.le
      rw [ih, hfix] at this
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, this]
  obtain ⟨T, hT⟩ := eventually_atTop.1 (habs x hx)
  obtain ⟨k, hk'⟩ := exists_nat_ge (T / τ)
  have : T ≤ k * τ := by rwa [div_le_iff₀ hτ] at hk'
  simpa [hk k] using hT _ this

/-- **Equilibria lie in the absorbing set.** -/
theorem ReactionSystem.mem_of_f_eq_zero {x : Fin n → ℝ} (hx : x ∈ classSet W c)
    (hf : G.f x = 0) : x ∈ K :=
  G.mem_of_flow_eq_self hG hex habs hx one_pos (G.flow_eq_self_of_f_eq_zero hG hf zero_le_one)

omit habs in
/-- Points of `P_c` near a point `x` whose image at time `s` lies in an open set `O` keep their
image at time `s` in `O`. -/
theorem ReactionSystem.exists_open_flow_mem {s : ℝ} (hs : 0 ≤ s) {O : Set (Fin n → ℝ)}
    (hO : IsOpen O) : ∃ U : Set (Fin n → ℝ), IsOpen U ∧
      ∀ z ∈ classSet W c, (z ∈ U ↔ G.flow s z ∈ O) := by
  have hcont : ContinuousOn (fun z => G.flow s z) (classSet W c) :=
    (G.continuousOn_flow hG hex).comp (continuousOn_const.prodMk continuousOn_id)
      (fun z hz => ⟨hs, hz⟩)
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hcont O hO
  refine ⟨U, hU, fun z hz => ?_⟩
  have := congrArg (z ∈ ·) hUeq
  simp only [mem_inter_iff, mem_preimage, hz, and_true] at this
  exact (Iff.of_eq this).symm

include hK hKc in
/-- **A compact set absorbing compact sets.** There is a compact set `A ⊆ P_c` containing `K` such
that, for each compact `C ⊆ P_c`, the flow carries `C` into `A` from some time on.

Source: derived here: every point of a compact neighbourhood `N₀` of `K` in `P_c` returns to
`N₀` after a time between `1` and a uniform `S`, so orbits from `N₀` stay in the image of
`[0, S] × N₀`. -/
theorem ReactionSystem.exists_absorbing (hWN : W * G.N = 0) : ∃ A : Set (Fin n → ℝ), IsCompact A ∧
    A ⊆ classSet W c ∧ K ⊆ A ∧ ∀ C, IsCompact C → C ⊆ classSet W c →
      ∃ T, ∀ t, T ≤ t → ∀ z ∈ C, G.flow t z ∈ A := by
  set N₀ := classSet W c ∩ cthickening 1 K with hN₀
  have hN₀c : IsCompact N₀ := (hK.cthickening).inter_left isClosed_classSet
  set O := thickening 1 K
  have hO : IsOpen O := isOpen_thickening
  have hKO : K ⊆ O := self_subset_thickening one_pos K
  have hON : ∀ z ∈ classSet W c, z ∈ O → z ∈ N₀ := fun z hz hzO =>
    ⟨hz, thickening_subset_cthickening _ _ hzO⟩
  -- a time and a neighbourhood for each point of `P_c`
  have htime : ∀ x ∈ classSet W c, ∃ s, 1 ≤ s ∧ ∀ t, s ≤ t → G.flow t x ∈ K := by
    intro x hx
    obtain ⟨T, hT⟩ := eventually_atTop.1 (habs x hx)
    exact ⟨max T 1, le_max_right _ _, fun t ht => hT t ((le_max_left _ _).trans ht)⟩
  choose! sx hsx1 hsxK using htime
  have hU : ∀ x, ∃ U : Set (Fin n → ℝ), IsOpen U ∧
      ∀ z ∈ classSet W c, (z ∈ U ↔ G.flow (max (sx x) 0) z ∈ O) :=
    fun x => G.exists_open_flow_mem hG hex (le_max_right _ _) hO
  choose U hUo hUiff using hU
  have hmemU : ∀ x ∈ classSet W c, x ∈ U x := by
    intro x hx
    refine (hUiff x x hx).2 (hKO ?_)
    rw [max_eq_left ((zero_le_one).trans (hsx1 x hx))]
    exact hsxK x hx _ le_rfl
  -- the uniform return time on `N₀`
  obtain ⟨tN, htN⟩ := hN₀c.elim_finite_subcover (fun x : N₀ => U x) (fun x => hUo x)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hmemU z hz.1⟩)
  set S := 1 + ∑ i ∈ tN, max (sx i) 0 with hS
  have hS_le : ∀ i ∈ tN, max (sx i) 0 ≤ S := by
    intro i hi
    have := Finset.single_le_sum (f := fun i : N₀ => max (sx i) 0)
      (fun j _ => le_max_right _ _) hi
    linarith
  set A := (fun p : ℝ × (Fin n → ℝ) => G.flow p.1 p.2) '' (Icc 0 S ×ˢ N₀) with hA
  have hAc : IsCompact A := (isCompact_Icc.prod hN₀c).image_of_continuousOn
    ((G.continuousOn_flow hG hex).mono fun p hp => ⟨hp.1.1, hp.2.1⟩)
  have hS0 : 0 ≤ S := by
    have := Finset.sum_nonneg (s := tN) (f := fun i : N₀ => max (sx i) 0)
      (fun j _ => le_max_right _ _)
    linarith
  have hstay : ∀ k : ℕ, ∀ z ∈ N₀, ∀ u ∈ Icc (0 : ℝ) k, G.flow u z ∈ A := by
    intro k
    induction k with
    | zero =>
      intro z hz u hu
      have : u = 0 := le_antisymm (by simpa using hu.2) hu.1
      subst this
      exact ⟨(0, z), ⟨⟨le_rfl, hS0⟩, hz⟩, rfl⟩
    | succ k ih =>
      intro z hz u hu
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (htN hz)
      have hi1 : 1 ≤ max (sx i) 0 := (hsx1 i i.2.1).trans (le_max_left _ _)
      by_cases hus : u ≤ max (sx i) 0
      · exact ⟨(u, z), ⟨⟨hu.1, hus.trans (hS_le i hi)⟩, hz⟩, rfl⟩
      · rw [not_le] at hus
        have hzO := (hUiff i z hz.1).1 hzi
        have hz' : G.flow (max (sx i) 0) z ∈ N₀ :=
          hON _ (G.flow_mem_classSet hG hWN hex hz.1 (le_max_right _ _)) hzO
        have hsplit := G.flow_add hG hex hz.1 (s := max (sx i) 0) (t := u - max (sx i) 0)
          (le_max_right _ _) (by linarith)
        rw [sub_add_cancel] at hsplit
        rw [hsplit]
        refine ih _ hz' _ ⟨by linarith, ?_⟩
        have := hu.2
        push_cast at this
        linarith
  have hstay' : ∀ z ∈ N₀, ∀ u, 0 ≤ u → G.flow u z ∈ A := by
    intro z hz u hu
    obtain ⟨k, hk⟩ := exists_nat_ge u
    exact hstay k z hz u ⟨hu, hk⟩
  refine ⟨A, hAc, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact G.flow_mem_classSet hG hWN hex hz.1 ht.1
  · intro z hz
    have hzN : z ∈ N₀ := ⟨hKc hz, self_subset_cthickening K hz⟩
    have := hstay' z hzN 0 le_rfl
    rwa [G.flow_zero (hex z (hKc hz))] at this
  · intro C hC hCc
    obtain ⟨tC, htC⟩ := hC.elim_finite_subcover (fun x : C => U x) (fun x => hUo x)
      (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hmemU z (hCc hz)⟩)
    refine ⟨∑ i ∈ tC, max (sx i) 0, fun t ht z hz => ?_⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (htC hz)
    have hle : max (sx i) 0 ≤ ∑ i ∈ tC, max (sx i) 0 :=
      Finset.single_le_sum (f := fun i : C => max (sx i) 0) (fun j _ => le_max_right _ _) hi
    have hzO := (hUiff i z (hCc hz)).1 hzi
    have hz' : G.flow (max (sx i) 0) z ∈ N₀ :=
      hON _ (G.flow_mem_classSet hG hWN hex (hCc hz) (le_max_right _ _)) hzO
    have hsplit := G.flow_add hG hex (hCc hz) (s := max (sx i) 0) (t := t - max (sx i) 0)
      (le_max_right _ _) (by linarith)
    rw [sub_add_cancel] at hsplit
    rw [hsplit]
    exact hstay' _ hz' _ (by linarith)

end Dissipative

end WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted
