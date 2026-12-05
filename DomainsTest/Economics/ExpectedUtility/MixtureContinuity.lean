/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ExpectedUtility.AffineTransformations
import Domains.Economics.ExpectedUtility.Allais
public import Domains.Economics.ExpectedUtility.MixtureContinuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for expected utility with closed mixture contours

Worked examples for `Domains.Economics.ExpectedUtility.MixtureContinuity`, on the prizes
`0, 1, 2` of `Fin 3` with Bernoulli utilities `0, 1, 2`:

* the weight `0` erases a strict comparison, and independence at weight `0` fails;
* a closed contour with cutoff `1 / 2`, and the unique calibration of the middle prize;
* identification of the affine transformation from a strict comparison, its failure for the
  flat order, and two normalized representations that coincide;
* the fair lottery on the outer prizes and the sure middle prize are indifferent; squaring keeps
  every pure comparison but breaks the tie; positive affine changes keep it; a decreasing change
  reverses the order;
* two separating examples: a lexicographic order satisfies independence but not continuity, and
  a quadratic order on `Fin 2` satisfies continuity but not independence; neither has an
  expected-utility representation;
* a bundled preference with the Allais pattern has no expected-utility representation.
-/

namespace MathlibExt.Economics.ExpectedUtility.MixtureContinuityTest

open Convexity MathlibExt.Economics MathlibExt.Economics.ExpectedUtility

/-- The degenerate lottery at prize `i`. -/
@[expose] public noncomputable def δ {n : ℕ} (i : Fin n) : StdSimplex ℝ (Fin n) :=
  StdSimplex.single i

@[simp] theorem expectedUtility_δ {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    expectedUtility v (δ i) = v i :=
  expectedUtility_single v i

/-- Bernoulli utilities `0, 1, 2` on the prizes of `Fin 3`. -/
@[expose] public noncomputable def u3 : Fin 3 → ℝ := ![0, 1, 2]

@[simp] theorem u3_zero : u3 0 = 0 := rfl
@[simp] theorem u3_one : u3 1 = 1 := rfl
@[simp] theorem u3_two : u3 2 = 2 := rfl

/-- The preference on lotteries over `Fin 3` induced by `u3`. -/
public noncomputable abbrev P3 : Preference (StdSimplex ℝ (Fin 3)) :=
  Preference.ofExpectedUtility u3

theorem hu3 : IsExpectedUtilityRepresentation P3.R u3 :=
  Preference.isExpectedUtilityRepresentation_ofExpectedUtility u3

/-! ### Proposition 5.1 applied to `P3` -/

example : SatisfiesIndependence P3.R ∧ SatisfiesMixtureContinuity P3.R :=
  (P3.exists_isExpectedUtilityRepresentation_iff).1 ⟨u3, hu3⟩

/-- The Archimedean property of `P3`, through the closed-contour bridge. -/
example : SatisfiesArchimedean P3.R :=
  satisfiesArchimedean_of_mixtureContinuity P3.complete hu3.satisfiesMixtureContinuity

/-! ### Endpoints of independence -/

/-- Independence of `P3` with weights in the open interval `(0, 1)`. -/
example (p q r : StdSimplex ℝ (Fin 3)) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    P3.R p q ↔ P3.R (mix α h0.le h1.le p r) (mix α h0.le h1.le q r) :=
  satisfiesIndependence_iff_lt_one.1 hu3.satisfiesIndependence p q r α h0 h1

/-- Zero mixing weight erases a strict comparison: prize `2` is strictly preferred to prize `0`,
but both zero-weight mixtures with prize `1` are prize `1`, hence indifferent. -/
public theorem zero_weight_loses_strict :
    P3.StrictPref (δ 2) (δ 0) ∧
      P3.Indiff (mix 0 le_rfl zero_le_one (δ 2) (δ 1))
        (mix 0 le_rfl zero_le_one (δ 0) (δ 1)) := by
  refine ⟨(hu3.strictPref_iff (δ 2) (δ 0)).2 (by simp), ?_⟩
  rw [mix_zero, mix_zero]
  exact ⟨P3.trans (P3.complete _ _ |>.elim id id) (P3.complete _ _ |>.elim id id),
    (P3.complete _ _).elim id id⟩

/-- `P3` violates independence at weight `0`: requiring it would make prize `0` weakly preferred
to prize `2`. -/
theorem not_independence_at_zero :
    ¬ ∀ p q r : StdSimplex ℝ (Fin 3),
      P3.R p q ↔ P3.R (mix 0 le_rfl zero_le_one p r) (mix 0 le_rfl zero_le_one q r) := by
  intro h
  have h02 := forall_of_independence_zero (fun p => (P3.complete p p).elim id id) h (δ 0) (δ 2)
  rw [hu3] at h02
  norm_num at h02

/-! ### A closed contour with a cutoff -/

/-- The weights `α` with `α ⬝ prize 2 + (1 - α) ⬝ prize 0 ≿ prize 1` form `[1/2, 1]`. -/
public theorem upperMixtureContour_cutoff :
    upperMixtureContour P3.R (δ 2) (δ 0) (δ 1) = Set.Icc (1 / 2) 1 := by
  rw [hu3.upperMixtureContour_eq]
  ext α
  simp only [expectedUtility_δ, u3_zero, u3_one, u3_two, Set.mem_inter_iff, Set.mem_Icc,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨-, h1⟩, h⟩
    exact ⟨by linarith, h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨by linarith, h1⟩, by linarith⟩

/-- The weights `α` with `prize 1 ≿ α ⬝ prize 2 + (1 - α) ⬝ prize 0` form `[0, 1/2]`. -/
public theorem lowerMixtureContour_cutoff :
    lowerMixtureContour P3.R (δ 2) (δ 0) (δ 1) = Set.Icc 0 (1 / 2) := by
  rw [hu3.lowerMixtureContour_eq]
  ext α
  simp only [expectedUtility_δ, u3_zero, u3_one, u3_two, Set.mem_inter_iff, Set.mem_Icc,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h0, -⟩, h⟩
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨h0, by linarith⟩, by linarith⟩

/-- The cutoff weight `1/2` itself lies in both contours. -/
example : (1 / 2 : ℝ) ∈ upperMixtureContour P3.R (δ 2) (δ 0) (δ 1) ∧
    (1 / 2 : ℝ) ∈ lowerMixtureContour P3.R (δ 2) (δ 0) (δ 1) := by
  rw [upperMixtureContour_cutoff, lowerMixtureContour_cutoff]
  norm_num

/-! ### Calibration of the middle prize -/

/-- The middle prize is indifferent to exactly one mixture of the best and worst prizes, the one
with weight `1/2` on the best. -/
public theorem middle_calibration (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    P3.Indiff (mix α h0 h1 (δ 2) (δ 0)) (δ 1) ↔ α = 1 / 2 := by
  unfold Preference.Indiff
  rw [hu3, hu3, expectedUtility_mix]
  simp only [expectedUtility_δ, u3_zero, u3_one, u3_two]
  constructor
  · rintro ⟨h, h'⟩
    linarith
  · rintro rfl
    constructor <;> norm_num

/-- **Fair endpoints versus the sure middle.** The equal mixture of prizes `0` and `2` is
indifferent to prize `1` under `P3`. -/
theorem fair_indiff_middle :
    P3.Indiff (mix (1 / 2) (by norm_num) (by norm_num) (δ 0) (δ 2)) (δ 1) := by
  unfold Preference.Indiff
  rw [hu3, hu3, expectedUtility_mix]
  simp only [expectedUtility_δ, u3_zero, u3_one, u3_two]
  constructor <;> norm_num

/-! ### The flat order: representable, but no unique calibration -/

/-- The flat relation: every lottery is weakly preferred to every other. -/
def flatR : StdSimplex ℝ (Fin 3) → StdSimplex ℝ (Fin 3) → Prop := fun _ _ => True

theorem flat_rep : IsExpectedUtilityRepresentation flatR (0 : Fin 3 → ℝ) := by
  intro p q
  simp [flatR, expectedUtility]

/-- The flat order satisfies independence and has closed contours. -/
example : SatisfiesIndependence flatR ∧ SatisfiesMixtureContinuity flatR :=
  (exists_isExpectedUtilityRepresentation_iff.1 ⟨0, flat_rep⟩).2

/-- In the flat order every weight calibrates the middle prize. -/
example (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    flatR (mix α h0 h1 (δ 2) (δ 0)) (δ 1) ∧ flatR (δ 1) (mix α h0 h1 (δ 2) (δ 0)) :=
  ⟨trivial, trivial⟩

/-- The flat order has no strict comparison. -/
example (p q : StdSimplex ℝ (Fin 3)) : ¬ StrictPref flatR p q := fun h => h.2 trivial

/-- Without a strict comparison the affine transformation is not identified: both `(1, 0)` and
`(2, 0)` relate the zero representation of the flat order to itself. -/
public theorem flat_not_unique :
    ¬ ∃! ab : ℝ × ℝ, 0 < ab.1 ∧ ∀ x, (0 : Fin 3 → ℝ) x = ab.1 * (0 : Fin 3 → ℝ) x + ab.2 := by
  rintro ⟨ab, -, huniq⟩
  have h1 := huniq (1, 0) ⟨one_pos, fun _ => by simp⟩
  have h2 := huniq (2, 0) ⟨two_pos, fun _ => by simp⟩
  have := congrArg Prod.fst (h1.trans h2.symm)
  norm_num at this

/-! ### Identification under a strict comparison -/

theorem strict_two_zero : StrictPref P3.R (δ 2) (δ 0) :=
  (hu3.strictPref_iff (δ 2) (δ 0)).2 (by simp)

/-- The representation `2 u3 + 3` of `P3`, obtained from positive affine sufficiency. -/
theorem hv3 : IsExpectedUtilityRepresentation P3.R (fun x => 2 * u3 x + 3) :=
  (expectedUtility_affine_invariance_and_cubic_counterexample.1 hu3 two_pos 3).1

/-- Under the strict comparison of prizes `2` and `0`, the unique affine pair relating `u3` to
`2 u3 + 3` is `(2, 3)`. -/
example : ∃! ab : ℝ × ℝ, 0 < ab.1 ∧ ∀ x, 2 * u3 x + 3 = ab.1 * u3 x + ab.2 :=
  hu3.existsUnique_pos_affine hv3 strict_two_zero

example (a b : ℝ) (h : ∀ x, 2 * u3 x + 3 = a * u3 x + b) : a = 2 ∧ b = 3 := by
  obtain ⟨ha, hb⟩ := hu3.affine_coeffs_eq strict_two_zero h
  simp only [expectedUtility_δ, u3_zero, u3_two] at ha hb
  constructor
  · rw [ha]; norm_num
  · rw [hb]; norm_num

/-- **Two normalized representations coincide.** Any representation of `P3` that gives prize `0`
utility `0` and prize `2` utility `2` is `u3`. -/
theorem normalized_eq (v : Fin 3 → ℝ) (hv : IsExpectedUtilityRepresentation P3.R v)
    (h0 : v 0 = 0) (h2 : v 2 = 2) : v = u3 :=
  (hu3.eq_of_strictPref hv strict_two_zero (by simpa using h2) (by simpa using h0)).symm

/-- In particular the middle prize gets utility `1` under every such normalization. -/
example (v : Fin 3 → ℝ) (hv : IsExpectedUtilityRepresentation P3.R v)
    (h0 : v 0 = 0) (h2 : v 2 = 2) : v 1 = 1 := by
  rw [normalized_eq v hv h0 h2, u3_one]

/-! ### Cardinal content: squares, positive affine maps, decreasing maps -/

/-- Squaring the utilities gives the fair lottery expected utility `2` against `1` for the sure
middle, keeps every comparison of pure prizes, and so is not a representation of `P3`. -/
theorem square_breaks_tie :
    expectedUtility (fun x => u3 x ^ 2)
        (mix (1 / 2) (by norm_num) (by norm_num) (δ 0) (δ 2)) = 2 ∧
      expectedUtility (fun x => u3 x ^ 2) (δ 1) = 1 ∧
      (∀ x y, u3 x ≤ u3 y ↔ u3 x ^ 2 ≤ u3 y ^ 2) ∧
      ¬ IsExpectedUtilityRepresentation P3.R (fun x => u3 x ^ 2) := by
  have hp : expectedUtility (fun x => u3 x ^ 2)
      (mix (1 / 2) (by norm_num) (by norm_num) (δ 0) (δ 2)) = 2 := by
    rw [expectedUtility_mix]
    simp only [expectedUtility_δ, u3_zero, u3_two]
    norm_num
  have hq : expectedUtility (fun x => u3 x ^ 2) (δ 1) = 1 := by simp
  refine ⟨hp, hq, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [u3]
  · intro h
    have := (h (δ 1) (mix (1 / 2) (by norm_num) (by norm_num) (δ 0) (δ 2))).1
      fair_indiff_middle.2
    rw [hp, hq] at this
    norm_num at this

/-- Every positive affine change of `u3` keeps the tie between the fair lottery and the sure
middle prize. -/
example (a b : ℝ) (ha : 0 < a) :
    expectedUtility (fun x => a * u3 x + b)
        (mix (1 / 2) (by norm_num) (by norm_num) (δ 0) (δ 2)) =
      expectedUtility (fun x => a * u3 x + b) (δ 1) := by
  have h := (expectedUtility_affine_invariance_and_cubic_counterexample.1 hu3 ha b).2
  rw [h, h, expectedUtility_mix]
  simp only [expectedUtility_δ, u3_zero, u3_one, u3_two]
  ring

/-- A decreasing change of utility reverses the orientation and is not a representation. -/
example : ¬ IsExpectedUtilityRepresentation P3.R (fun x => - u3 x) := by
  intro h
  have := (h (δ 2) (δ 0)).1 strict_two_zero.1
  simp only [expectedUtility_δ, u3_zero, u3_two] at this
  norm_num at this

/-! ### Independence without continuity: a lexicographic order -/

/-- Indicator utilities of prizes `0` and `1` on `Fin 3`. -/
@[expose] public noncomputable def e0 : Fin 3 → ℝ := ![1, 0, 0]

@[expose] public noncomputable def e1 : Fin 3 → ℝ := ![0, 1, 0]

@[simp] theorem e0_zero : e0 0 = 1 := rfl
@[simp] theorem e0_one : e0 1 = 0 := rfl
@[simp] theorem e0_two : e0 2 = 0 := rfl
@[simp] theorem e1_zero : e1 0 = 0 := rfl
@[simp] theorem e1_one : e1 1 = 1 := rfl
@[simp] theorem e1_two : e1 2 = 0 := rfl

/-- Lexicographic comparison: first by the probability of prize `0`, then by that of prize `1`. -/
@[expose] public def lexR (p q : StdSimplex ℝ (Fin 3)) : Prop :=
  expectedUtility e0 q < expectedUtility e0 p ∨
    (expectedUtility e0 q = expectedUtility e0 p ∧ expectedUtility e1 q ≤ expectedUtility e1 p)

/-- The lexicographic order is a complete transitive preference. -/
@[expose] public noncomputable def lexPref : Preference (StdSimplex ℝ (Fin 3)) where
  R := lexR
  complete p q := by
    rcases lt_trichotomy (expectedUtility e0 p) (expectedUtility e0 q) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total (expectedUtility e1 q) (expectedUtility e1 p) with h' | h'
      · exact Or.inl (Or.inr ⟨h.symm, h'⟩)
      · exact Or.inr (Or.inr ⟨h, h'⟩)
    · exact Or.inl (Or.inl h)
  trans {p q r} hpq hqr := by
    rcases hpq with h1 | ⟨h1, h1'⟩ <;> rcases hqr with h2 | ⟨h2, h2'⟩
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩

public theorem lex_independence : SatisfiesIndependence lexPref.R := by
  intro p q r α h0 h1
  change lexR p q ↔ lexR _ _
  simp only [lexR, expectedUtility_mix]
  rw [add_lt_add_iff_right, mul_lt_mul_iff_of_pos_left h0, add_left_inj,
    mul_right_inj' h0.ne', add_le_add_iff_right, mul_le_mul_iff_of_pos_left h0]

/-- The upper contour of prize `1` along the segment from prize `0` to prize `2` is `(0, 1]`. -/
theorem lex_upperMixtureContour :
    upperMixtureContour lexPref.R (δ 0) (δ 2) (δ 1) = Set.Ioc 0 1 := by
  ext α
  constructor
  · rintro ⟨h0, h1, h⟩
    change lexR _ _ at h
    simp only [lexR, expectedUtility_mix, expectedUtility_δ, e0_zero, e0_one, e0_two,
      e1_zero, e1_one, e1_two] at h
    rcases h with h | ⟨-, h⟩
    · exact ⟨by linarith, h1⟩
    · norm_num at h
  · rintro ⟨h0, h1⟩
    refine ⟨h0.le, h1, ?_⟩
    change lexR _ _
    simp only [lexR, expectedUtility_mix, expectedUtility_δ, e0_zero, e0_one, e0_two]
    left
    linarith

/-- The lexicographic order fails mixture continuity: `(0, 1]` is not closed. -/
public theorem lex_not_continuity : ¬ SatisfiesMixtureContinuity lexPref.R := by
  intro h
  have hcl := (h (δ 0) (δ 2) (δ 1)).1
  rw [lex_upperMixtureContour] at hcl
  have h0 : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  rw [hcl.closure_eq] at h0
  exact lt_irrefl _ h0.1

/-- Independence alone does not give an expected-utility representation. -/
example : SatisfiesIndependence lexPref.R ∧
    ¬ ∃ u : Fin 3 → ℝ, IsExpectedUtilityRepresentation lexPref.R u := by
  refine ⟨lex_independence, fun hu => ?_⟩
  exact lex_not_continuity ((lexPref.exists_isExpectedUtilityRepresentation_iff).1 hu).2

/-! ### Continuity without independence: a quadratic order on `Fin 2` -/

/-- Indicator utility of prize `0` on `Fin 2`. -/
@[expose] public noncomputable def w2 : Fin 2 → ℝ := ![1, 0]

@[simp] theorem w2_zero : w2 0 = 1 := rfl
@[simp] theorem w2_one : w2 1 = 0 := rfl

/-- Squared distance of the probability of prize `0` from `1/2`. -/
@[expose] public noncomputable def V (p : StdSimplex ℝ (Fin 2)) : ℝ :=
  (expectedUtility w2 p - 1 / 2) ^ 2

/-- Rank lotteries on `Fin 2` by `V`. -/
@[expose] public noncomputable def quadPref : Preference (StdSimplex ℝ (Fin 2)) where
  R p q := V q ≤ V p
  complete _ _ := le_total _ _
  trans hpq hqr := hqr.trans hpq

public theorem quad_continuity : SatisfiesMixtureContinuity quadPref.R := by
  intro p q r
  have hU : upperMixtureContour quadPref.R p q r = Set.Icc 0 1 ∩
      {α | V r ≤ (α * expectedUtility w2 p + (1 - α) * expectedUtility w2 q - 1 / 2) ^ 2} := by
    ext α
    constructor
    · rintro ⟨h0, h1, h⟩
      change V r ≤ V _ at h
      simp only [V, expectedUtility_mix] at h
      exact ⟨⟨h0, h1⟩, h⟩
    · rintro ⟨⟨h0, h1⟩, h⟩
      refine ⟨h0, h1, ?_⟩
      change V r ≤ V _
      simp only [V, expectedUtility_mix]
      exact h
  have hL : lowerMixtureContour quadPref.R p q r = Set.Icc 0 1 ∩
      {α | (α * expectedUtility w2 p + (1 - α) * expectedUtility w2 q - 1 / 2) ^ 2 ≤ V r} := by
    ext α
    constructor
    · rintro ⟨h0, h1, h⟩
      change V _ ≤ V r at h
      simp only [V, expectedUtility_mix] at h
      exact ⟨⟨h0, h1⟩, h⟩
    · rintro ⟨⟨h0, h1⟩, h⟩
      refine ⟨h0, h1, ?_⟩
      change V _ ≤ V r
      simp only [V, expectedUtility_mix]
      exact h
  rw [hU, hL]
  exact ⟨isClosed_Icc.inter (isClosed_le continuous_const (by fun_prop)),
    isClosed_Icc.inter (isClosed_le (by fun_prop) continuous_const)⟩

public theorem quad_not_independence : ¬ SatisfiesIndependence quadPref.R := by
  intro h
  have hpq : quadPref.R (δ 0) (δ 1) := by
    change V _ ≤ V _
    simp only [V, expectedUtility_δ, w2_zero, w2_one]
    norm_num
  have hmix := (h (δ 0) (δ 1) (δ 1) (1 / 2) (by norm_num) (by norm_num)).1 hpq
  change V _ ≤ V _ at hmix
  simp only [V, expectedUtility_mix, expectedUtility_δ, w2_zero, w2_one] at hmix
  norm_num at hmix

/-- Closed mixture contours alone do not give an expected-utility representation. -/
example : SatisfiesMixtureContinuity quadPref.R ∧
    ¬ ∃ u : Fin 2 → ℝ, IsExpectedUtilityRepresentation quadPref.R u := by
  refine ⟨quad_continuity, fun hu => ?_⟩
  exact quad_not_independence ((quadPref.exists_isExpectedUtilityRepresentation_iff).1 hu).1

/-! ### The Allais pattern -/

/-- A bundled preference with the Allais pattern `L₁ ≻ L₂`, `L₄ ≻ L₃` has no expected-utility
representation, whatever its continuity: Proposition 5.1 would give independence. -/
example (P : Preference (StdSimplex ℝ Allais.Prize))
    (h12 : StrictPref P.R Allais.L1 Allais.L2) (h43 : StrictPref P.R Allais.L4 Allais.L3) :
    ¬ ∃ u : Allais.Prize → ℝ, IsExpectedUtilityRepresentation P.R u := fun hu =>
  Allais.not_satisfiesIndependence_of_allais h12 h43
    ((P.exists_isExpectedUtilityRepresentation_iff).1 hu).1

end MathlibExt.Economics.ExpectedUtility.MixtureContinuityTest
