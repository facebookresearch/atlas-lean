/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionCouplingModel
public import MathlibExt.Probability.Process.ReactionGridConvergence

/-! # Lattice support and measurable tests for reaction couplings -/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal BigOperators

namespace WantedExt.Biology.LocalCommonReactionPathWanted

open ProbabilityTheory.ReactionTimeChange

lemma IsPartition.exists_mem_cell {s : ℕ → ℝ≥0} (hs : IsPartition s) (t : ℝ≥0) :
    ∃ m, t ∈ Icc (s m) (s (m + 1)) := by
  classical
  have h : ∃ k, t < s k :=
    (hs.2.2.eventually_ge_atTop (t + 1)).exists.imp fun _ hk ↦
      (lt_add_of_pos_right t zero_lt_one).trans_le hk
  have hpos : 0 < Nat.find h := by
    by_contra! hn
    have hh := Nat.find_spec h
    rw [Nat.eq_zero_of_le_zero hn, hs.1] at hh
    exact hh.not_ge zero_le
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hl : s m ≤ t := le_of_not_gt (Nat.find_min h (by omega : m < Nat.find h))
  have hr : t ≤ s (m + 1) := (hm ▸ Nat.find_spec h).le
  exact ⟨m, hl, hr⟩

private lemma lattice_update {d R : ℕ} {z : Fin d → ℝ} (hz : z ∈ range (integerVector d))
    (c : Fin R → ℕ) (ζ : Fin R → Fin d → ℤ) :
    (fun j ↦ z j + ∑ k, (c k : ℝ) * (ζ k j : ℝ)) ∈ range (integerVector d) := by
  obtain ⟨a, rfl⟩ := hz
  refine ⟨a + ∑ k, c k • ζ k, ?_⟩
  rw [map_add, map_sum]
  funext j
  simp only [map_nsmul, Pi.add_apply, Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change c k • ((ζ k j : ℤ) : ℝ) = _
  rw [nsmul_eq_mul]

lemma IsSplitCoupling.ae_lattice_values {Ω : Type*} [MeasurableSpace Ω] {d R : ℕ}
    {P : Measure Ω} {x₀ : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {rate rate' : Fin R → (Fin d → ℝ) → ℝ≥0} {X Z : Ω → ReactionPath d}
    {Y : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} (h : IsSplitCoupling d R P x₀ ζ rate rate' X Z Y) :
    ∀ᵐ ω ∂P, (∀ t, X ω t ∈ range (integerVector d)) ∧ (∀ t, Z ω t ∈ range (integerVector d)) := by
  rcases h with ⟨_, _, _, _, _, _, _, hpath⟩
  filter_upwards [hpath] with ω hw
  have hbase : integerVector d (x₀ ω) ∈ range (integerVector d) := mem_range_self _
  let count (i : Fin 3) (t : ℝ≥0) (k : Fin R) := Y (i, k)
    (intensityClock (fun v ↦ splitRate d R rate rate' i k (X ω v) (Z ω v)) 0 t) ω
  constructor
  · intro t
    have he : X ω t = fun j ↦ (integerVector d (x₀ ω)) j +
        ∑ k, ((count 0 t k + count 1 t k : ℕ) : ℝ) * (ζ k j : ℝ) := funext fun j ↦ (hw t j).1
    rw [he]
    exact lattice_update hbase _ ζ
  · intro t
    have he : Z ω t = fun j ↦ (integerVector d (x₀ ω)) j +
        ∑ k, ((count 0 t k + count 2 t k : ℕ) : ℝ) * (ζ k j : ℝ) := funext fun j ↦ (hw t j).2
    rw [he]
    exact lattice_update hbase _ ζ

lemma IsLocalCRPCoupling.ae_lattice_values {Ω : Type*} [MeasurableSpace Ω] {d R : ℕ}
    {P : Measure Ω} {x₀ : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {rate rate' : Fin R → (Fin d → ℝ) → ℝ≥0} {s : ℕ → ℝ≥0} {X Z : Ω → ReactionPath d}
    {Y : Fin R × ℕ → ℝ≥0 → Ω → ℕ}
    (h : IsLocalCRPCoupling d R P x₀ ζ rate rate' s X Z Y) (hs : IsPartition s) :
    ∀ᵐ ω ∂P, (∀ t, X ω t ∈ range (integerVector d)) ∧ (∀ t, Z ω t ∈ range (integerVector d)) := by
  rcases h with ⟨_, _, _, _, _, _, _, hpath⟩
  filter_upwards [hpath] with ω hw
  let count (r : Fin R → (Fin d → ℝ) → ℝ≥0) (W : ReactionPath d)
      (m : ℕ) (t : ℝ≥0) (k : Fin R) :=
    Y (k, m) (intensityClock (fun v ↦ r k (W v)) (s m) t) ω
  have hpathX (m : ℕ) (t : ℝ≥0) (ht : t ∈ Icc (s m) (s (m + 1))) :
      X ω t = fun j ↦ X ω (s m) j + ∑ k, (count rate (X ω) m t k : ℝ) * (ζ k j : ℝ) :=
    funext fun j ↦ (hw.2 m t ht j).1
  have hpathZ (m : ℕ) (t : ℝ≥0) (ht : t ∈ Icc (s m) (s (m + 1))) :
      Z ω t = fun j ↦ Z ω (s m) j + ∑ k, (count rate' (Z ω) m t k : ℝ) * (ζ k j : ℝ) :=
    funext fun j ↦ (hw.2 m t ht j).2
  have hstart (m : ℕ) : X ω (s m) ∈ range (integerVector d) ∧
      Z ω (s m) ∈ range (integerVector d) := by
    induction m with
    | zero =>
      rw [hs.1]
      exact ⟨⟨x₀ ω, (funext fun j ↦ (hw.1 j).1).symm⟩,
        ⟨x₀ ω, (funext fun j ↦ (hw.1 j).2).symm⟩⟩
    | succ m h0 =>
      have hm : s (m + 1) ∈ Icc (s m) (s (m + 1)) := ⟨hs.2.1.monotone (Nat.le_succ _), le_rfl⟩
      exact ⟨hpathX m _ hm ▸ lattice_update h0.1 _ ζ,
        hpathZ m _ hm ▸ lattice_update h0.2 _ ζ⟩
  constructor
  · intro t
    obtain ⟨m, hm⟩ := hs.exists_mem_cell t
    exact hpathX m t hm ▸ lattice_update (hstart m).1 _ ζ
  · intro t
    obtain ⟨m, hm⟩ := hs.exists_mem_cell t
    exact hpathZ m t hm ▸ lattice_update (hstart m).2 _ ζ

lemma IsSplitCoupling.aemeasurable_test {Ω : Type*} [MeasurableSpace Ω] {d R : ℕ}
    {P : Measure Ω} {x₀ : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {rate rate' : Fin R → (Fin d → ℝ) → ℝ≥0} {X Z : Ω → ReactionPath d}
    {Y : Fin 3 × Fin R → ℝ≥0 → Ω → ℕ} (h : IsSplitCoupling d R P x₀ ζ rate rate' X Z Y)
    {f : ReactionPath d × ReactionPath d → ℝ} (hf : Continuous f) :
    AEMeasurable (fun ω ↦ f (X ω, Z ω)) P :=
  aemeasurable_test_of_ae_lattice_paths h.2.1 h.2.2.1 h.ae_lattice_values hf

lemma IsLocalCRPCoupling.aemeasurable_test {Ω : Type*} [MeasurableSpace Ω] {d R : ℕ}
    {P : Measure Ω} {x₀ : Ω → Fin d → ℤ} {ζ : Fin R → Fin d → ℤ}
    {rate rate' : Fin R → (Fin d → ℝ) → ℝ≥0} {s : ℕ → ℝ≥0} {X Z : Ω → ReactionPath d}
    {Y : Fin R × ℕ → ℝ≥0 → Ω → ℕ}
    (h : IsLocalCRPCoupling d R P x₀ ζ rate rate' s X Z Y) (hs : IsPartition s)
    {f : ReactionPath d × ReactionPath d → ℝ} (hf : Continuous f) :
    AEMeasurable (fun ω ↦ f (X ω, Z ω)) P :=
  aemeasurable_test_of_ae_lattice_paths h.2.1 h.2.2.1 (h.ae_lattice_values hs) hf

end WantedExt.Biology.LocalCommonReactionPathWanted
