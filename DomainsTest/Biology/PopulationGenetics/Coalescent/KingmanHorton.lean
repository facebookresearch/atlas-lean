/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Tests for Kingman and white-noise shapes -/

@[expose] public section

open Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
open MathlibExt.Combinatorics.Horton MathlibExt.Biology.PopulationGenetics.Coalescent

-- The unique one-leaf history has no fork, and order-one frequency one at every sample size.
example (h : RankedHistory 1) : kingmanShape h = leaf := rfl

example {n : ℕ} (h : RankedHistory (n + 1)) : kingmanFraction 1 h = 1 := by
  rw [kingmanFraction, branchCount_one, leafCount_kingmanShape, div_self (by positivity)]

-- Four leaves: among 18 equally likely histories, six are balanced and twelve are combs.
-- This checks which live lineages are joined, not just conservation of the number of leaves.
example : (Finset.univ.filter (fun h : RankedHistory 4 =>
    branchCount (some (kingmanShape h)) 2 = 2)).card = 6 ∧
    (Finset.univ.filter (fun h : RankedHistory 4 =>
    branchCount (some (kingmanShape h)) 2 = 1)).card = 12 := by decide +kernel

-- Empty, monotone, single-peak, and two-peak ordinary samples, including boundary peaks.
example : noiseShape ([] : List ℕ) = none := rfl
example : noiseShape [1, 2, 3] = some leaf := rfl
example : noiseShape [1, 3, 2] = some leaf := rfl
example : noiseShape [3, 1, 2] = some (fork leaf leaf) := rfl

-- The same three values produce four extended peaks but only two ordinary peaks.
example : leafCount (extendedShape [3, 1, 2]) = 4 ∧
    branchCount (noiseShape [3, 1, 2]) 1 = 2 := by decide

-- Of all six strict rank orders of three white-noise values, exactly two give a balanced tree.
example : (([[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] :
    List (List ℕ)).map (fun xs => branchCount (some (extendedShape xs)) 2)) = [1, 1, 2, 1, 2, 1] :=
  by decide

namespace DomainsTest.KingmanHorton

open Filter Topology MeasureTheory

-- Two peaks, not three sample values, supply the denominator of the order-two fraction.
example : noiseFraction 2 ![3, 1, 2] = 1 / 2 := by
  have ht : noiseShape ([3, 1, 2] : List ℝ) = some (fork leaf leaf) := by
    norm_num [noiseShape, Cslib.Algorithms.Lean.CartesianTree.build,
      Cslib.Algorithms.Lean.CartesianTree.buildFuel, Cslib.Algorithms.Lean.CartesianTree.listMin,
      Cslib.Algorithms.Lean.CartesianTree.splitAtFirst, reduceSample, suppress, min_def]
  rw [noiseFraction, show List.ofFn (![3, 1, 2] : Fin 3 → ℝ) = [3, 1, 2] from rfl, ht]
  change ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2
  norm_num

-- With no samples the denominator is zero, so the fraction is zero at every order.
example (j : ℕ) (w : Fin 0 → ℝ) : noiseFraction j w = 0 := by
  unfold noiseFraction
  change (branchCount none j : ℝ) / ((0 : ℕ) : ℝ) = 0
  simp

-- A constant sequence of observables concentrates at that value: at any positive
-- tolerance its deviation event is empty, also when the sample spaces vary with n.
example {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : (n : ℕ) → Measure (Ω n)) (a : ℝ) :
    Concentrates P (fun _ _ => a) a := by
  intro ε hε
  simp [not_le.mpr hε]

-- With no noise coordinates the extended tree is one leaf, as is the one-lineage tree.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] : SameShapeLaw μ 0 := by
  intro A
  change randomJoining 1 {_h | leaf ∈ A} = (Measure.pi fun _ : Fin 0 => μ) {_w | leaf ∈ A}
  by_cases h : leaf ∈ A <;> simp [h]

-- The comb with n + 1 leaves grows by attaching one leaf to the existing tree.
private def comb : ℕ → Shape
  | 0 => leaf
  | n + 1 => fork leaf (comb n)

private theorem leaves_comb (n : ℕ) : leafCount (comb n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [comb, leafCount_fork, leafCount_leaf, ih]; omega

private theorem prune_comb (n : ℕ) : prune (some (comb (n + 1))) = some leaf := by
  induction n with
  | zero => rfl
  | succ n ih => rw [comb, prune_fork, prune_leaf, ih]; rfl

private theorem higher_comb (n k : ℕ) : branchCount (some (comb (n + 1))) (k + 3) = 0 := by
  rw [← branchCount_prune _ (k + 1), prune_comb, ← branchCount_prune _ k, prune_leaf,
    branchCount, Function.iterate_fixed (show prune none = none from rfl) k]
  rfl

private def combLimit (j : ℕ) : ℝ := if j = 1 then 1 else 0

-- Derive the limiting frequencies from the actual growing combs. Order two contributes just
-- one branch before normalization, rather than zero branches in every finite tree.
private theorem comb_frequency_limit (j : ℕ) (hj : 0 < j) :
    Tendsto (fun n : ℕ => (branchCount (some (comb n)) j : ℝ) / (n + 1 : ℕ)) atTop
      (𝓝 (combLimit j)) := by
  rcases j with _ | j
  · omega
  rcases j with _ | j
  · change Tendsto _ atTop (𝓝 (1 : ℝ))
    apply tendsto_const_nhds.congr
    intro n
    rw [branchCount_one, leaves_comb, div_self (by positivity)]
  rcases j with _ | k
  · apply (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [← branchCount_prune _ 0, prune_comb, branchCount_one, leafCount_leaf]
    push_cast
    rfl
  · apply (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [higher_comb]

/-- No real exponent satisfies the root-Horton law for the limiting frequencies of
the growing combs. The real-power expression alone tends to zero. -/
theorem no_rootLaw_comb_profile : ¬ ∃ R, RootLaw (fun j => if j = 1 then 1 else 0) R := by
  change ¬ ∃ R, RootLaw combLimit R
  have hz : Tendsto (fun j : ℕ => combLimit j ^ (-1 / (j : ℝ))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 1] with j hj
    have hn : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    simp [combLimit, ne_of_gt hj, Real.zero_rpow, hn]
  rintro ⟨R, h⟩
  exact h.1.ne (tendsto_nhds_unique hz h.2)

#print axioms comb_frequency_limit
#print axioms no_rootLaw_comb_profile

end DomainsTest.KingmanHorton

#print axioms RootLaw.pruned
#print axioms leafCount_kingmanShape
#print axioms prune_extendedShape
#print axioms leafCount_extendedShape
#print axioms pruned_law_of_sameShapeLaw
#print axioms whiteNoise_rootHorton_of_kingman
