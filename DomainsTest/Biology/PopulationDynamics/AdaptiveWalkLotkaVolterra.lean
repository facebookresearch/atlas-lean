/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.AdaptiveWalkLotkaVolterra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One-locus check of the initial-condition witnesses

The initial masses `(1, μ)` satisfy the printed bounds both with exponents `(0, 1/2)` and
with `(0, 1)`. All ecological parameters below are positive, mutation always flips the sole
bit, and the competition matrix is positive definite. The two clocks separate the same
observation time `3/4`. This checks the predictions of the two witnesses, not a numerical
integration of the differential equation.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationDynamics.AdaptiveWalkLotkaVolterra

open Domains.Biology.PopulationDynamics.AdaptiveWalkLotkaVolterra
open Filter Topology
open scoped BigOperators

private abbrev a : Genotype 1 := fun _ => false
private abbrev b : Genotype 1 := fun _ => true

private theorem cases_one (x : Genotype 1) : x = a ∨ x = b := by
  cases h : x 0 with
  | false =>
    left
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  | true =>
    right
    funext i
    rw [Subsingleton.elim i 0]
    exact h

private theorem ab : a ≠ b := by decide
private theorem hab : hammingDist a b = 1 := by decide
private theorem hba : hammingDist b a = 1 := by decide

private theorem cube : (Finset.univ : Finset (Genotype 1)) = {a, b} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact cases_one x

private noncomputable def ecology : Model 1 where
  birth := fun _ => 3
  death := fun _ => 1
  competition := fun x y => if x 0 = y 0 then 2 else 1
  mutation := fun x y => if x 0 = y 0 then 0 else 1
  birth_nonneg := by intro x; norm_num
  death_nonneg := by intro x; norm_num
  competition_nonneg := by intro x y; split <;> norm_num
  mutation_nonneg := by intro x y; split <;> norm_num
  mutation_sum := by
    intro x
    rcases cases_one x with rfl | rfl <;> rw [cube] <;> norm_num [ab, a, b]
  mutation_pos_iff := by
    intro x y
    rcases cases_one x with rfl | rfl <;> rcases cases_one y with rfl | rfl <;>
      norm_num [hab, hba, a, b]

private def pair (p q : ℝ) (x : Genotype 1) : ℝ := if x 0 then q else p
private abbrev S : Finset (Genotype 1) := {a}
private abbrev resident := pair 1 0
private abbrev initial (μ : ℝ) := pair 1 μ
private noncomputable abbrev coexist : Genotype 1 → ℝ := fun _ => 2 / 3

private theorem resident_eq : ecology.IsResidentEquilibrium S resident := by
  constructor
  · intro x hx
    rcases cases_one x with rfl | rfl
    · exact (hx (Finset.mem_singleton_self _)).elim
    · rfl
  · intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    norm_num [Model.fitness, ecology, S, pair, a]

private theorem unique_resident (v : Genotype 1 → ℝ) (h : ecology.IsResidentEquilibrium S v) :
    v = resident := by
  funext x
  rcases cases_one x with rfl | rfl
  · have fit := h.fitness_eq_zero (Finset.mem_singleton_self a)
    change v a = 1
    norm_num [Model.fitness, S, ecology] at fit
    linarith
  · exact h.1 b (by simpa only [S, Finset.mem_singleton] using ab.symm)

private theorem coexist_eq : ecology.IsResidentEquilibrium Finset.univ coexist := by
  constructor
  · simp
  · intro x _
    rcases cases_one x with rfl | rfl <;>
      norm_num [Model.fitness, cube, ecology, ab, a, b, coexist]

private theorem unique_coexist (v : Genotype 1 → ℝ)
    (h : ecology.IsResidentEquilibrium Finset.univ v) : v = coexist := by
  have ha := h.fitness_eq_zero (Finset.mem_univ a)
  have hb := h.fitness_eq_zero (Finset.mem_univ b)
  norm_num [Model.fitness, cube, ecology, ab, a, b] at ha hb
  funext x
  rcases cases_one x with rfl | rfl <;> dsimp [coexist] <;> linarith

private theorem weighted : ecology.WeightedPositive Finset.univ := by
  refine ⟨fun _ => 1, by simp, ?_, ?_⟩
  · intro x _ y _
    simp [ecology, eq_comm]
  · intro u _ hu
    have hn : u a ≠ 0 ∨ u b ≠ 0 := by
      by_contra! h
      apply hu
      funext x
      rcases cases_one x with rfl | rfl
      · exact h.1
      · exact h.2
    norm_num [cube, ecology, ab, a, b]
    rcases hn with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (u b), sq_nonneg (u a + u b)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (u a), sq_nonneg (u a + u b)]

private theorem initial_ok {s η cbar : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hη : 0 < η) (hc : 0 < cbar) :
    ecology.InitialCondition S resident (pair 0 s) η cbar initial := by
  refine ⟨hη, hc, resident_eq, unique_resident, 1, ⟨zero_lt_one, le_rfl⟩, resident,
    fun _ => 1, ?_⟩
  intro y
  rcases cases_one y with rfl | rfl
  · have hp : 0 ≤ η * cbar := (mul_pos hη hc).le
    refine ⟨by norm_num [pair, a], ?_, ?_, ?_, ?_⟩
    · intro μ _
      simp [pair, a]
    · intro _
      simpa [S, pair, a] using And.intro hp hp
    · simp [S]
    · intro hz
      have := hz 1 ⟨zero_lt_one, le_rfl⟩
      norm_num [pair, a] at this
  · refine ⟨by simp [pair, b, hs.le], ?_, ?_, fun _ => Or.inl hs, ?_⟩
    · intro μ hμ
      have hu := Real.rpow_le_rpow_of_exponent_ge hμ.1 hμ.2 hs'
      rw [Real.rpow_one] at hu
      simpa [pair, b] using And.intro hμ.1.le hu
    · simp [S, Ne.symm ab]
    · intro hz
      have := hz 1 ⟨zero_lt_one, le_rfl⟩
      norm_num [pair, b] at this

private theorem effective {s : ℝ} (hs : s ≤ 1) : initialExponent (pair 0 s) b = s := by
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ b)).trans (by simp [pair, b])
  · apply Finset.le_inf'
    intro x _
    rcases cases_one x with rfl | rfl
    · simpa [pair, hab, a] using hs
    · simp [pair, b]

private theorem clock {s : ℝ} (hs : s ≤ 1) (x : Genotype 1) (T : ℝ) :
    ecology.IsFirstInvader S resident (initialExponent (pair 0 s)) x T ↔ x = b ∧ T = s := by
  have fa := resident_eq.fitness_eq_zero (Finset.mem_singleton_self a)
  have fb : ecology.fitness S resident b = 1 := by norm_num [Model.fitness, ecology, pair, S, a, b]
  constructor
  · intro h
    rcases cases_one x with rfl | rfl
    · exact (lt_irrefl 0 (fa ▸ h.1)).elim
    · exact ⟨rfl, by simpa [fb, effective hs] using h.2.1⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by rw [fb]; exact zero_lt_one, by simp [fb, effective hs], ?_⟩
    intro z hz
    rcases cases_one z with rfl | rfl
    · exact (lt_irrefl 0 (fa ▸ hz)).elim
    · simp [fb, effective hs]

/-- There is a one-locus model satisfying (A) and (B) on the whole cube, with a resident set
`S`, unique resident equilibrium `v`, invader `y` and unique positive full-cube equilibrium `w`.
Adjoining `y` fills the cube, `v(y) = 0`, and `w(y) = 2/3`. For every positive tolerance and
positive radius constant, there is no real-valued observation `L(μ)` whose right limit at zero
agrees at time `3/4` with the before/after prediction for *every* admissible exponent witness
and its unique finite first invasion. The same initial masses `(1, μ)` permit both clocks
`1/2` and `1`. No assertion about the actual solution's limit is needed for this incompatibility.

Sources: Counterexample derived here from Kraut and Bovier, arXiv:1810.13188v2, Definition 2.7,
equations (2.18), (2.20)–(2.21), and the piecewise prediction (2.23). -/
theorem oneLocus_incompatible_predictions :
    ∃ (M : Model 1) (s : Finset (Genotype 1)) (v w : Genotype 1 → ℝ) (y : Genotype 1)
      (ξ₀ : ℝ → Genotype 1 → ℝ), M.WeightedPositive Finset.univ ∧
      insert y s = Finset.univ ∧ M.IsResidentEquilibrium s v ∧
      M.IsResidentEquilibrium Finset.univ w ∧ (∀ u, M.IsResidentEquilibrium Finset.univ u → u = w) ∧
      v y = 0 ∧ w y = 2 / 3 ∧ ∀ η > 0, ∀ cbar > 0, ¬ ∃ L : ℝ → ℝ,
        ∀ (e : Genotype 1 → ℝ) (T : ℝ), M.InitialCondition s v e η cbar ξ₀ →
          (∀ z t, M.IsFirstInvader s v (initialExponent e) z t ↔ z = y ∧ t = T) →
          Tendsto L (𝓝[>] 0) (𝓝 (if (3 / 4 : ℝ) < T then v y else w y)) := by
  refine ⟨ecology, S, resident, coexist, b, initial, weighted, ?_, resident_eq, coexist_eq,
    unique_coexist, rfl, rfl, ?_⟩
  · ext x
    rcases cases_one x with rfl | rfl <;> simp [S]
  · intro η hη cbar hc h
    obtain ⟨L, hL⟩ := h
    have h₁ := hL (pair 0 (1 / 2)) (1 / 2) (initial_ok (by norm_num) (by norm_num) hη hc)
      (clock (by norm_num))
    have h₂ := hL (pair 0 1) 1 (initial_ok zero_lt_one le_rfl hη hc) (clock le_rfl)
    have heq := tendsto_nhds_unique h₁ h₂
    norm_num [pair, b, coexist] at heq

end DomainsTest.Biology.PopulationDynamics.AdaptiveWalkLotkaVolterra
