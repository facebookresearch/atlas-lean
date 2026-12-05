/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.BasePairQueries
import MathlibExt.Probability.ProbabilityMassFunction.MapBind
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Maximum-entropy base-pair query tests

The sequence `(1, 0, 1)` over `Bool`, with `a` pairing `b` exactly when `a ≠ b` and minimum
hairpin `m = 0`, has the candidate pairs `(0, 1)` and `(1, 2)`, which share position `1`: its
secondary structures are `∅`, `{(0, 1)}` and `{(1, 2)}`. The weights `wt a b` give the pair
`(0, 1)` the weight `a`, the pair `(1, 2)` the weight `b` and every other pair the weight `1`, so
the product-weight law gives the three structures the probabilities `(1, a, b) / (1 + a + b)`.

* `a = 2`, `b = 1`: the law `(1/4, 1/2, 1/4)`, of structural entropy `3/2` bits. The base-pair
  probabilities are `1/2` for `(0, 1)` and `1/4` for `(1, 2)`. The query of `(0, 1)` splits the
  ensemble into `{∅, {(1, 2)}}`, renormalized to `(1/2, 1/2)` with entropy `1`, and
  `{{(0, 1)}}`, of entropy `0`: from the definitions, `H(Ω | X₀₁) = 1/2` and
  `R(Ω, X₀₁) = 3/2 - 1/2 = 1`, the binary entropy of `1/2`. It is a maximum-entropy query; the
  query of `(1, 2)` reduces the entropy by `h₂(1/4) < 1` only, and splits the ensemble less
  evenly (`|3/4 - 1/4| = 1/2` against `0`).
* `a = 1`, `b = 0`: the law `(1/2, 1/2, 0)`, of entropy exactly `1` (the boundary case `E = 1`);
  the bound `f(1) = 1/2` is attained by `∅` and `{(0, 1)}`. The pair `(1, 2)` has probability
  `0`: its query has entropy reduction `0`, and its block `{{(1, 2)}}` has probability `0` and
  entropy `0`.
* `a = 14`, `b = 1`: the law `(1/16, 7/8, 1/16)`, of entropy `25/8 - (7/8) log₂ 7 ≤ 1`, since
  `2^17 ≤ 7^7`; its distinguished structure, of probability at least `f(H(Ω)) ≥ 1/2`, is
  `{(0, 1)}`.
-/

open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.PartitionFunction
  Cslib.Bioinformatics.RNA.BasePairQueries Real InformationTheory

namespace Cslib.Bioinformatics.RNA.BasePairQueries.Test

/-- Complementarity on `Bool`: `a` pairs with `b` exactly when `a ≠ b`. -/
abbrev pairB (a b : Bool) : Prop := a ≠ b

/-- The sequence `(1, 0, 1)`. -/
def s₃ : List Bool := [true, false, true]

-- The secondary structures of `(1, 0, 1)`: `(0, 2)` joins two equal bases, and `(0, 1)` and
-- `(1, 2)` share position `1`.
theorem structures_s₃ : structures pairB 0 s₃ = {∅, {(0, 1)}, {(1, 2)}} := by
  ext P
  rw [mem_structures]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hP
    have hsub : ∀ q ∈ P, q = (0, 1) ∨ q = (1, 2) := by
      intro q hq
      have hl := hP.loop q hq
      obtain ⟨a, b, ha, hb, hab⟩ := hP.compl q hq
      have h1 : q.1 < 3 := (List.getElem?_eq_some_iff.mp ha).choose
      have h2 : q.2 < 3 := (List.getElem?_eq_some_iff.mp hb).choose
      obtain ⟨x, y⟩ := q
      simp only at hl h1 h2 ha hb
      interval_cases x <;> interval_cases y <;> simp_all [s₃]
    have hnot : ¬((0, 1) ∈ P ∧ (1, 2) ∈ P) := fun ⟨h01, h12⟩ ↦
      (hP.disjoint (0, 1) h01 (1, 2) h12 (by decide)).2.2.1 rfl
    by_cases h01 : (0, 1) ∈ P <;> by_cases h12 : (1, 2) ∈ P
    · exact absurd ⟨h01, h12⟩ hnot
    · refine Or.inr (Or.inl (Finset.ext fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩))
      · rcases hsub q hq with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact absurd hq h12
      · rw [Finset.mem_singleton.mp hq]
        exact h01
    · refine Or.inr (Or.inr (Finset.ext fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩))
      · rcases hsub q hq with rfl | rfl
        · exact absurd hq h01
        · exact Finset.mem_singleton_self _
      · rw [Finset.mem_singleton.mp hq]
        exact h12
    · refine Or.inl (Finset.eq_empty_of_forall_notMem fun q hq ↦ ?_)
      rcases hsub q hq with rfl | rfl
      · exact h01 hq
      · exact h12 hq
  · rintro (rfl | rfl | rfl)
    · exact ⟨by simp, by simp, by simp, by simp⟩
    · refine ⟨by simp, ?_, by simp, by simp⟩
      simp only [Finset.mem_singleton, forall_eq]
      exact ⟨true, false, rfl, rfl, by decide⟩
    · refine ⟨by simp, ?_, by simp, by simp⟩
      simp only [Finset.mem_singleton, forall_eq]
      exact ⟨false, true, rfl, rfl, by decide⟩

-- A sum over the secondary structures of `(1, 0, 1)` has three terms.
theorem sum_structures_s₃ (g : Finset (ℕ × ℕ) → ℝ) :
    ∑ P : structures pairB 0 s₃, g (P : Finset (ℕ × ℕ)) = g ∅ + g {(0, 1)} + g {(1, 2)} := by
  rw [Finset.sum_coe_sort (structures pairB 0 s₃) g, structures_s₃, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

/-- Weight `a` for the pair `(0, 1)`, `b` for the pair `(1, 2)` and `1` for every other pair. -/
noncomputable def wt (a b : ℝ) (i j : ℕ) : ℝ :=
  if (i, j) = (0, 1) then a else if (i, j) = (1, 2) then b else 1

theorem wt_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ i j, 0 ≤ wt a b i j := by
  intro i j
  unfold wt
  split_ifs <;> linarith

theorem weight_wt (a b : ℝ) :
    weight (wt a b) ∅ = 1 ∧ weight (wt a b) {(0, 1)} = a ∧ weight (wt a b) {(1, 2)} = b := by
  refine ⟨by simp [weight], by simp [weight, wt], by simp [weight, wt]⟩

-- The total weight `1 + a + b`.
theorem total_wt (a b : ℝ) : ∑ Q ∈ structures pairB 0 s₃, weight (wt a b) Q = 1 + a + b := by
  obtain ⟨h0, h1, h2⟩ := weight_wt a b
  rw [structures_s₃, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h0, h1, h2, add_assoc]

-- The product-weight law of `wt a b`, as a function of the structure.
theorem law_wt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (P : structures pairB 0 s₃) :
    (productWeightLaw pairB 0 s₃ (wt a b) (wt_nonneg ha hb) P).toReal =
      weight (wt a b) (P : Finset (ℕ × ℕ)) / (1 + a + b) := by
  rw [productWeightLaw_apply, total_wt]

-- The base-pair probabilities: `a / (1 + a + b)` for `(0, 1)` and `b / (1 + a + b)` for `(1, 2)`.
theorem pairProb_wt (a b : ℝ) :
    pairProb pairB 0 s₃ (wt a b) 0 1 = a / (1 + a + b) ∧
      pairProb pairB 0 s₃ (wt a b) 1 2 = b / (1 + a + b) := by
  obtain ⟨-, h1, h2⟩ := weight_wt a b
  rw [pairProb, pairProb, total_wt, structures_s₃]
  constructor
  · rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    simp [h1]
  · rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    simp [h2]

/-! ### The law `(1/4, 1/2, 1/4)` -/

/-- The product-weight law of the weights `2` for `(0, 1)` and `1` otherwise. -/
noncomputable def Ω₁ : PMF (structures pairB 0 s₃) :=
  productWeightLaw pairB 0 s₃ (wt 2 1) (wt_nonneg (by norm_num) (by norm_num))

theorem Ω₁_apply (P : structures pairB 0 s₃) :
    (Ω₁ P).toReal = weight (wt 2 1) (P : Finset (ℕ × ℕ)) / (1 + 2 + 1) :=
  law_wt (by norm_num) (by norm_num) P

/-- The query of `(0, 1)` answers `1` with probability `1/2`, McCaskill's `pairProb`. -/
theorem query01_Ω₁ : ((Ω₁.map (basePairQuery pairB 0 s₃ 0 1)) true).toReal = 1 / 2 := by
  rw [Ω₁, (maxEntropy_basePairQueries pairB 0 s₃).1, (pairProb_wt 2 1).1]
  norm_num

/-- The query of `(1, 2)` answers `1` with probability `1/4`. -/
theorem query12_Ω₁ : ((Ω₁.map (basePairQuery pairB 0 s₃ 1 2)) true).toReal = 1 / 4 := by
  rw [Ω₁, (maxEntropy_basePairQueries pairB 0 s₃).1, (pairProb_wt 2 1).2]
  norm_num

/-- The same probability as the total probability of the structures containing `(0, 1)`: only
`{(0, 1)}`, of probability `2/4`. -/
example : ((Ω₁.map (basePairQuery pairB 0 s₃ 0 1)) true).toReal = 1 / 2 := by
  rw [((maxEntropy_basePairQueries pairB 0 s₃).2.2.2.2.2.2 Ω₁).1 0 1, Finset.sum_filter]
  simp only [Ω₁_apply]
  rw [sum_structures_s₃ fun Q ↦ if (0, 1) ∈ Q then weight (wt 2 1) Q / (1 + 2 + 1) else 0]
  obtain ⟨-, h1, -⟩ := weight_wt (2 : ℝ) 1
  norm_num [h1]

/-- The structural entropy of `(1/4, 1/2, 1/4)` is `3/2` bits. -/
theorem shannonEntropy_Ω₁ : shannonEntropy Ω₁ = 3 / 2 := by
  rw [shannonEntropy]
  simp only [Ω₁_apply]
  rw [sum_structures_s₃ fun Q ↦ negMulLog (weight (wt 2 1) Q / (1 + 2 + 1))]
  obtain ⟨h0, h1, h2⟩ := weight_wt (2 : ℝ) 1
  rw [h0, h1, h2]
  norm_num [negMulLog]
  rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, log_inv, log_pow,
    show (1 / 2 : ℝ) = 2⁻¹ by norm_num, log_inv]
  field_simp
  ring

/-- From the definitions: `H(Ω | X₀₁) = (1/2) · 1 + (1/2) · 0 = 1/2` and `R(Ω, X₀₁) = 1`. -/
theorem entropyReduction_01_Ω₁ :
    featureConditionalEntropy Ω₁ (basePairQuery pairB 0 s₃ 0 1) = 1 / 2 ∧
      entropyReduction Ω₁ (basePairQuery pairB 0 s₃ 0 1) = 1 := by
  have hfalse : ((Ω₁.map (basePairQuery pairB 0 s₃ 0 1)) false).toReal = 1 / 2 := by
    rw [PMF.toReal_map_apply_of_fintype]
    simp only [Ω₁_apply]
    change (∑ P : structures pairB 0 s₃, weight (wt 2 1) (P : Finset (ℕ × ℕ)) / (1 + 2 + 1) *
      if decide ((0, 1) ∈ (P : Finset (ℕ × ℕ))) = false then 1 else 0) = 1 / 2
    rw [sum_structures_s₃ fun Q ↦ weight (wt 2 1) Q / (1 + 2 + 1) *
      if decide ((0, 1) ∈ Q) = false then 1 else 0]
    obtain ⟨h0, h1, h2⟩ := weight_wt (2 : ℝ) 1
    rw [h0, h1, h2]
    norm_num
  have hblock (b : Bool) : blockEntropy Ω₁ (basePairQuery pairB 0 s₃ 0 1) b =
      if b then 0 else 1 := by
    rw [blockEntropy, Finset.sum_filter]
    simp only [Ω₁_apply]
    change (∑ P : structures pairB 0 s₃, if decide ((0, 1) ∈ (P : Finset (ℕ × ℕ))) = b then
      negMulLog (weight (wt 2 1) (P : Finset (ℕ × ℕ)) / (1 + 2 + 1) /
        ((Ω₁.map (basePairQuery pairB 0 s₃ 0 1)) b).toReal) else 0) / log 2 = _
    rw [sum_structures_s₃ fun Q ↦ if decide ((0, 1) ∈ Q) = b then
      negMulLog (weight (wt 2 1) Q / (1 + 2 + 1) /
        ((Ω₁.map (basePairQuery pairB 0 s₃ 0 1)) b).toReal) else 0]
    obtain ⟨h0, h1, h2⟩ := weight_wt (2 : ℝ) 1
    rw [h0, h1, h2]
    cases b
    · rw [hfalse]
      norm_num [negMulLog]
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, log_inv]
      field_simp
      ring
    · rw [query01_Ω₁]
      norm_num
  have h : featureConditionalEntropy Ω₁ (basePairQuery pairB 0 s₃ 0 1) = 1 / 2 := by
    rw [featureConditionalEntropy, Fintype.sum_bool, query01_Ω₁, hfalse, hblock, hblock]
    norm_num
  refine ⟨h, ?_⟩
  rw [entropyReduction, h, shannonEntropy_Ω₁]
  norm_num

/-- The stating theorem gives the same value: `R(Ω, X₀₁) = h₂(1/2) = 1`. -/
example : entropyReduction Ω₁ (basePairQuery pairB 0 s₃ 0 1) =
    -(1 / 2) * logb 2 (1 / 2) - (1 - 1 / 2) * logb 2 (1 - 1 / 2) := by
  obtain ⟨-, h2, h3⟩ := ((maxEntropy_basePairQueries pairB 0 s₃).2.2.2.2.2.2 Ω₁).2.2.1 0 1
  rw [h2, h3, query01_Ω₁]

-- Every base-pair query has entropy at most one bit, the entropy of the query of `(0, 1)`.
theorem query01_max (i j : ℕ) :
    shannonEntropy (Ω₁.map (basePairQuery pairB 0 s₃ i j)) ≤
      shannonEntropy (Ω₁.map (basePairQuery pairB 0 s₃ 0 1)) := by
  rw [shannonEntropy_eq_binEntropy_div_log_two, shannonEntropy_eq_binEntropy_div_log_two,
    query01_Ω₁, one_div, binEntropy_two_inv]
  exact div_le_div_of_nonneg_right binEntropy_le_log_two (log_pos one_lt_two).le

/-- `(0, 1)` is a maximum-entropy pair, so its query splits most evenly and reduces the entropy
most; here against the pair `(1, 2)`: `0 ≤ 1/2` and `h₂(1/4) ≤ 1`. -/
example : |((Ω₁.map (basePairQuery pairB 0 s₃ 0 1)) false).toReal -
      ((Ω₁.map (basePairQuery pairB 0 s₃ 0 1)) true).toReal| ≤
      |((Ω₁.map (basePairQuery pairB 0 s₃ 1 2)) false).toReal -
        ((Ω₁.map (basePairQuery pairB 0 s₃ 1 2)) true).toReal| ∧
    entropyReduction Ω₁ (basePairQuery pairB 0 s₃ 1 2) ≤
      entropyReduction Ω₁ (basePairQuery pairB 0 s₃ 0 1) :=
  ((maxEntropy_basePairQueries pairB 0 s₃).2.2.2.2.2.2 Ω₁).2.2.2 0 1 query01_max 1 2

/-- The query of `(1, 2)` is not a maximum-entropy query: `R(Ω, X₁₂) = h₂(1/4) < 1`. -/
example : entropyReduction Ω₁ (basePairQuery pairB 0 s₃ 1 2) < 1 := by
  obtain ⟨-, h2, -⟩ := ((maxEntropy_basePairQueries pairB 0 s₃).2.2.2.2.2.2 Ω₁).2.2.1 1 2
  rw [h2, shannonEntropy_eq_binEntropy_div_log_two, query12_Ω₁, div_lt_one (log_pos one_lt_two)]
  exact binEntropy_lt_log_two.mpr (by norm_num)

/-! ### The law `(1/2, 1/2, 0)`: the boundary cases -/

/-- The product-weight law of the weights `1` for `(0, 1)`, `0` for `(1, 2)` and `1` otherwise. -/
noncomputable def Ω₂ : PMF (structures pairB 0 s₃) :=
  productWeightLaw pairB 0 s₃ (wt 1 0) (wt_nonneg (by norm_num) le_rfl)

theorem Ω₂_apply (P : structures pairB 0 s₃) :
    (Ω₂ P).toReal = weight (wt 1 0) (P : Finset (ℕ × ℕ)) / (1 + 1 + 0) :=
  law_wt (by norm_num) le_rfl P

theorem shannonEntropy_Ω₂ : shannonEntropy Ω₂ = 1 := by
  rw [shannonEntropy]
  simp only [Ω₂_apply]
  rw [sum_structures_s₃ fun Q ↦ negMulLog (weight (wt 1 0) Q / (1 + 1 + 0))]
  obtain ⟨h0, h1, h2⟩ := weight_wt (1 : ℝ) 0
  rw [h0, h1, h2]
  norm_num [negMulLog]
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, log_inv]
  field_simp
  ring

/-- Boundary case `E = 1`: a structure has probability at least `f(1) = 1/2`, and both `∅` and
`{(0, 1)}` have exactly that probability. -/
example : (∃ P, (1 / 2 : ℝ) ≤ (Ω₂ P).toReal) ∧
    ∀ P : structures pairB 0 s₃, (Ω₂ P).toReal ≤ 1 / 2 := by
  obtain ⟨-, -, -, hone, -, -, hlaw⟩ := maxEntropy_basePairQueries pairB 0 s₃
  obtain ⟨P, hP⟩ := (hlaw Ω₂).2.1 shannonEntropy_Ω₂.le
  rw [shannonEntropy_Ω₂, hone] at hP
  refine ⟨⟨P, by linarith⟩, fun Q ↦ ?_⟩
  rw [Ω₂_apply]
  obtain ⟨h0, h1, h2⟩ := weight_wt (1 : ℝ) 0
  have hQ : (Q : Finset (ℕ × ℕ)) ∈ ({∅, {(0, 1)}, {(1, 2)}} : Finset (Finset (ℕ × ℕ))) := by
    rw [← structures_s₃]
    exact Q.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
  rcases hQ with hQ | hQ | hQ <;> rw [hQ] <;> norm_num [h0, h1, h2]

/-- The pair `(1, 2)` has probability `0`: its query reduces the entropy by `0`, and its block of
the structures containing `(1, 2)` has probability `0` and entropy `0`. -/
example : ((Ω₂.map (basePairQuery pairB 0 s₃ 1 2)) true).toReal = 0 ∧
    entropyReduction Ω₂ (basePairQuery pairB 0 s₃ 1 2) = 0 ∧
    blockEntropy Ω₂ (basePairQuery pairB 0 s₃ 1 2) true = 0 := by
  have hp : ((Ω₂.map (basePairQuery pairB 0 s₃ 1 2)) true).toReal = 0 := by
    rw [Ω₂, (maxEntropy_basePairQueries pairB 0 s₃).1, (pairProb_wt 1 0).2]
    norm_num
  obtain ⟨-, h2, h3⟩ := ((maxEntropy_basePairQueries pairB 0 s₃).2.2.2.2.2.2 Ω₂).2.2.1 1 2
  refine ⟨hp, by rw [h2, h3, hp]; simp, ?_⟩
  rw [blockEntropy, hp]
  simp

/-! ### The law `(1/16, 7/8, 1/16)`: a distinguished structure -/

/-- The product-weight law of the weights `14` for `(0, 1)` and `1` otherwise. -/
noncomputable def Ω₃ : PMF (structures pairB 0 s₃) :=
  productWeightLaw pairB 0 s₃ (wt 14 1) (wt_nonneg (by norm_num) (by norm_num))

theorem Ω₃_apply (P : structures pairB 0 s₃) :
    (Ω₃ P).toReal = weight (wt 14 1) (P : Finset (ℕ × ℕ)) / (1 + 14 + 1) :=
  law_wt (by norm_num) (by norm_num) P

-- `H(Ω₃) = 25/8 - (7/8) log₂ 7 ≤ 1`, since `2^17 ≤ 7^7`.
theorem shannonEntropy_Ω₃_le : shannonEntropy Ω₃ ≤ 1 := by
  have hH : shannonEntropy Ω₃ = (2 * negMulLog (1 / 16) + negMulLog (7 / 8)) / log 2 := by
    rw [shannonEntropy]
    simp only [Ω₃_apply]
    rw [sum_structures_s₃ fun Q ↦ negMulLog (weight (wt 14 1) Q / (1 + 14 + 1))]
    obtain ⟨h0, h1, h2⟩ := weight_wt (14 : ℝ) 1
    rw [h0, h1, h2]
    norm_num
    ring
  have h16 : log (1 / 16 : ℝ) = -4 * log 2 := by
    rw [show (1 / 16 : ℝ) = (2 ^ 4)⁻¹ by norm_num, log_inv, log_pow]
    push_cast
    ring
  have h78 : log (7 / 8 : ℝ) = log 7 - 3 * log 2 := by
    rw [log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    push_cast
    ring
  have h7 : 17 * log 2 ≤ 7 * log 7 := by
    have := log_le_log (by norm_num) (show (2 : ℝ) ^ 17 ≤ 7 ^ 7 by norm_num)
    rwa [log_pow, log_pow] at this
  rw [hH, div_le_one (log_pos one_lt_two), negMulLog, negMulLog, h16, h78]
  nlinarith

/-- The distinguished structure: some structure has probability at least `f(H(Ω₃)) ≥ 1/2`, and
only `{(0, 1)}`, of probability `7/8`, has probability `1/2` or more. -/
example : ∃ P : structures pairB 0 s₃,
    distinguishedBound (shannonEntropy Ω₃) ≤ (Ω₃ P).toReal ∧
      (P : Finset (ℕ × ℕ)) = {(0, 1)} ∧ (Ω₃ P).toReal = 7 / 8 := by
  obtain ⟨-, -, hspec, -, -, -, hlaw⟩ := maxEntropy_basePairQueries pairB 0 s₃
  obtain ⟨P, hP⟩ := (hlaw Ω₃).2.1 shannonEntropy_Ω₃_le
  have hhalf : 1 / 2 ≤ (Ω₃ P).toReal :=
    ((hspec _ (shannonEntropy_nonneg _) shannonEntropy_Ω₃_le).1.1).trans hP
  obtain ⟨h0, h1, h2⟩ := weight_wt (14 : ℝ) 1
  have hP3 : (P : Finset (ℕ × ℕ)) ∈ ({∅, {(0, 1)}, {(1, 2)}} : Finset (Finset (ℕ × ℕ))) := by
    rw [← structures_s₃]
    exact P.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP3
  refine ⟨P, hP, ?_⟩
  rcases hP3 with hQ | hQ | hQ
  · rw [Ω₃_apply, hQ, h0] at hhalf
    norm_num at hhalf
  · refine ⟨hQ, ?_⟩
    rw [Ω₃_apply, hQ, h1]
    norm_num
  · rw [Ω₃_apply, hQ, h2] at hhalf
    norm_num at hhalf

end Cslib.Bioinformatics.RNA.BasePairQueries.Test
