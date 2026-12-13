/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PengLawOfLargeNumbers
import MathlibExtTest.Probability.SublinearExpectationSpace
import Mathlib.Tactic.NormNum

/-! # A nondegenerate interval of means

Observe the binary coordinate sequence and take the largest payoff attainable on any path.
The interval of means is $[0,1]$. A payoff peaking at $1/2$ distinguishes the interval limit
from a maximization over its two endpoints alone.
-/

namespace MathlibExtTest.Probability.PengLawOfLargeNumbers

open Set Filter Topology Finset
open MathlibExt.Probability.SublinearExpectation

private abbrev Paths := ℕ → Bool
private noncomputable def upper (f : Paths → ℝ) := sSup (Set.range f)

private lemma dominates {f : Paths → ℝ} (hf : (Set.range f).Finite) (ω : Paths) : f ω ≤ upper f :=
  le_csSup hf.bddAbove (Set.mem_range_self _)

private lemma attained {f : Paths → ℝ} (hf : (Set.range f).Finite) : ∃ ω, f ω = upper f :=
  (range_nonempty f).csSup_mem hf

private lemma finite_test {n : ℕ} (X : Fin n → Paths → ℝ) (h : ∀ i, (Set.range (X i)).Finite)
    (g : (Fin n → ℝ) → ℝ) : (Set.range (fun ω ↦ g (fun i ↦ X i ω))).Finite :=
  ((Set.Finite.pi' h).image g).subset fun _ ⟨ω, eq⟩ ↦
    ⟨fun i ↦ X i ω, fun _ ↦ Set.mem_range_self _, eq⟩

private noncomputable def model : SublinearExpectationSpace Paths where
  H := {f | (Set.range f).Finite}
  comp_mem _ X h g _ := finite_test X h g
  E := upper
  mono _ hf g _ le := csSup_le (range_nonempty g) fun _ ⟨ω, eq⟩ ↦ eq ▸ (le ω).trans (dominates hf ω)
  const c := by simp [upper]
  subadd f hf g hg := csSup_le (range_nonempty _) fun _ ⟨ω, eq⟩ ↦
    eq ▸ add_le_add (dominates hf ω) (dominates hg ω)
  pos_hom f hf c hc := by
    apply le_antisymm
    · exact csSup_le (range_nonempty _) fun _ ⟨ω, eq⟩ ↦
        eq ▸ mul_le_mul_of_nonneg_left (dominates hf ω) hc
    · obtain ⟨ω, eq⟩ := attained hf
      have h : (Set.range (c • f)).Finite := by
        change (Set.range ((fun x : ℝ ↦ c * x) ∘ f)).Finite
        rw [range_comp]; exact hf.image _
      simpa only [Pi.smul_apply, smul_eq_mul, eq] using dominates h ω

private def bit (i : ℕ) (ω : Paths) : ℝ := if ω i then 1 else 0

private lemma bit_payoff (g : ℝ → ℝ) (i : ℕ) :
    model.E (fun ω ↦ g (bit i ω)) = max (g 0) (g 1) := by
  have range_eq : Set.range (fun ω ↦ g (bit i ω)) = {g 0, g 1} := by
    ext y; constructor
    · rintro ⟨ω, rfl⟩; cases h : ω i <;> simp [bit, h]
    · rintro (rfl | h)
      · exact ⟨fun _ ↦ false, rfl⟩
      · rw [mem_singleton_iff] at h; subst y; exact ⟨fun _ ↦ true, rfl⟩
  change sSup _ = _; rw [range_eq, csSup_pair]

private lemma bit_mem (i : ℕ) : bit i ∈ model.H := by
  apply (Set.toFinite ({0, 1} : Set ℝ)).subset
  rintro _ ⟨ω, rfl⟩; cases h : ω i <;> simp [bit, h]

-- The supremum over the next bit can be taken after fixing the past: splicing that bit
-- into a path leaves every earlier coordinate unchanged.
private lemma fresh (i : ℕ) :
    model.IndepFrom (bit (i + 1)) (fun ω (j : Fin (i + 1)) ↦ bit j ω) := by
  intro φ _
  let history (ω : Paths) (j : Fin (i + 1)) := bit j ω
  let g (ω : Paths) (b : Bool) := φ (history ω, if b then 1 else 0)
  let joint (ω : Paths) := g ω (ω (i + 1))
  have finite : (Set.range joint).Finite := by
    let F (p : (Fin (i + 1) → Bool) × Bool) :=
      φ (fun j ↦ if p.1 j then 1 else 0, if p.2 then 1 else 0)
    exact (Set.finite_range F).subset fun _ ⟨ω, eq⟩ ↦ ⟨(fun j ↦ ω j, ω (i + 1)), eq⟩
  have hmax : (Set.range (fun ω ↦ max (g ω false) (g ω true))).Finite := by
    let F (p : Fin (i + 1) → Bool) :=
      let v := fun j ↦ if p j then (1 : ℝ) else 0
      max (φ (v, 0)) (φ (v, 1))
    exact (Set.finite_range F).subset fun _ ⟨ω, eq⟩ ↦ ⟨fun j ↦ ω j, eq⟩
  have inner (ω : Paths) : model.E (fun ω' ↦ φ (history ω, bit (i + 1) ω')) =
      max (g ω false) (g ω true) := bit_payoff (fun z ↦ φ (history ω, z)) _
  change upper joint = upper (fun ω ↦ model.E (fun ω' ↦ φ (history ω, bit (i + 1) ω')))
  simp_rw [inner]
  apply le_antisymm
  · apply csSup_le (range_nonempty _); rintro _ ⟨ω, rfl⟩
    apply le_trans _ (dominates hmax ω)
    dsimp only [joint]; cases ω (i + 1) <;> simp
  · apply csSup_le (range_nonempty _); rintro _ ⟨ω, rfl⟩
    have bound (b : Bool) : g ω b ≤ upper joint := by
      let ω' := Function.update ω (i + 1) b
      have keep : history ω' = history ω := by
        funext j; simp [history, bit, ω', Function.update_of_ne j.isLt.ne]
      simpa [joint, g, keep, ω', Function.update_self] using dominates finite ω'
    exact max_le (bound false) (bound true)

-- The upper mean of one bit is one, and its lower mean is zero. Neither endpoint maximizes
-- this test. Under the maximal interval law its expectation is zero.
example : Tendsto (fun n : ℕ ↦ model.E (fun ω ↦ -|((∑ i ∈ range n, bit i ω) / n) - 1 / 2|))
    atTop (𝓝 0) := by
  let φ (x : ℝ) := -|x - 1 / 2|
  have lip : LipschitzWith 1 φ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := abs_abs_sub_abs_le_abs_sub (x - 1 / 2) (y - 1 / 2)
    simpa [φ, Real.dist_eq, neg_sub_neg, abs_sub_comm |y - 1 / 2| |x - 1 / 2|] using h
  have l := PengLimitTheoremsWanted.lln model bit bit_mem
    (fun i g _ ↦ (bit_payoff g (i + 1)).trans (bit_payoff g i).symm) fresh lip
  have up : model.E (bit 0) = 1 := by simpa using bit_payoff id 0
  have dn : model.E (fun ω ↦ -bit 0 ω) = 0 := by simpa using bit_payoff Neg.neg 0
  have maxVal : IsGreatest (φ '' Icc (0 : ℝ) 1) 0 := by
    refine ⟨⟨1 / 2, by constructor <;> norm_num, by simp [φ]⟩, ?_⟩
    rintro _ ⟨x, _, rfl⟩; exact neg_nonpos.mpr (abs_nonneg _)
  simpa only [up, dn, neg_zero, maxVal.csSup_eq] using l

-- When the means agree, the same theorem evaluates the test at that single mean.
example (c : ℝ) {φ : ℝ → ℝ} {K : NNReal} (hφ : LipschitzWith K φ) :
    let S := MathlibExtTest.Probability.SublinearExpectationSpace.dirac false
    let Y := fun (i : ℕ) (b : Bool) ↦ if b then (i : ℝ) else c
    Tendsto (fun n : ℕ ↦ S.E (fun b ↦ φ ((∑ i ∈ range n, Y i b) / n))) atTop (𝓝 (φ c)) := by
  let S := MathlibExtTest.Probability.SublinearExpectationSpace.dirac false
  let Y := fun (i : ℕ) (b : Bool) ↦ if b then (i : ℝ) else c
  have l := PengLimitTheoremsWanted.lln S Y (fun _ ↦ Set.mem_univ _)
    (fun _ _ _ ↦ rfl) (fun _ ↦ MathlibExtTest.Probability.SublinearExpectationSpace.dirac_indepFrom
      false _ _) hφ
  have ec : S.E (Y 0) = c := rfl
  have en : S.E (fun b ↦ -Y 0 b) = -c := rfl
  simpa only [ec, en, neg_neg, Set.Icc_self, Set.image_singleton, csSup_singleton] using l

end MathlibExtTest.Probability.PengLawOfLargeNumbers
