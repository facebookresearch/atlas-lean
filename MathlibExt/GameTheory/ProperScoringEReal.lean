/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import MathlibExt.GameTheory.ProperScoringCharacterization

/-!
# Proper scoring rules with scores in `[-∞, ∞)`

The regular-score case of the Savage representation on a finite outcome type, following Tilmann
Gneiting and Adrian E. Raftery, *Strictly Proper Scoring Rules, Prediction, and Estimation*,
Journal of the American Statistical Association 102 (2007), 359–378,
<https://doi.org/10.1198/016214506000001437>: Section 3.1, Definition 2 (regularity) and
Theorem 2 (attributed there to McCarthy (1956) and Savage (1971)), with the remark after it.

Scores take values in `EReal`. A rule is regular (`ERealScoringRule.IsRegular`) when, at every
probability distribution `q` (the report), no score is `⊤` and a score is `⊥` only at an outcome
to which `q` gives probability zero. Expected scores are `∑ i, (p i : EReal) * S q i` in `EReal`
arithmetic: a zero weight contributes `0` even against `⊥` (`0 * ⊥ = 0`), a positive weight on a
`⊥` score contributes `⊥`, and `⊥` absorbs a sum. So an expected score is `⊥` exactly when the
belief puts positive mass on an outcome scored `⊥` (`ERealScoringRule.expectedScore_eq_bot_iff`),
and the self-expected score of a regular rule is finite
(`ERealScoringRule.exists_expectedScore_self_eq_coe`).

The convex function `G` is real-valued. Its generalized subgradient selection `G'` takes values in
`EReal`, is never `⊤`, and is `⊥` only where its base point has probability zero; then the
supporting inequality `G p + ∑ i, G' p i * (q i - p i) ≤ G q` (inequality (9) of the source,
relative to the simplex) never multiplies `⊥` by a negative number, and the representation
`S p i = G p - ∑ j, G' p j * p j + G' p i` (equation (10)) subtracts a finite sum. No existence
theorem for boundary subgradients is stated: the forward directions take `G' = S`.

Real-valued rules embed through `ERealScoringRule.ofReal`, which preserves expected scores,
propriety and strict propriety; their characterization is
`MathlibExt.GameTheory.ProperScoring.isProper_iff_exists_convexOn_subgradient`.

Clause map (specification clause to declaration):

- X1 (Definition 2; scores in `[-∞, ∞)`, expected scores with the convention
  `0 · (-∞) = 0`, propriety):
  `ERealScoringRule`, `ERealScoringRule.IsRegular`, `ERealScoringRule.expectedScore`,
  `ERealScoringRule.IsProper`, `ERealScoringRule.IsStrictlyProper`.
- X2 (real-valued rules as the special case without `-∞` scores): `ERealScoringRule.ofReal`,
  `ERealScoringRule.expectedScore_ofReal`, `ERealScoringRule.isRegular_ofReal`,
  `ERealScoringRule.isProper_ofReal_iff`, `ERealScoringRule.isStrictlyProper_ofReal_iff`.
- X3 (expectation arithmetic: support violations, finiteness):
  `ERealScoringRule.expectedScore_eq_bot_iff`, `ERealScoringRule.expectedScore_ne_top`,
  `ERealScoringRule.exists_expectedScore_self_eq_coe`.
- X4 (Theorem 2, propriety): `ERealScoringRule.isProper_iff_exists_convexOn_subgradient`.
- X5 (Theorem 2, strict propriety):
  `ERealScoringRule.isStrictlyProper_iff_exists_strictConvexOn_subgradient`.
- X6 (the remark after Theorem 2, and the strict case from the proof of Theorem 1):
  `ERealScoringRule.isProper_iff_convexOn_expectedScore_subgradient`,
  `ERealScoringRule.isStrictlyProper_iff_isProper_and_strictConvexOn`.
- X7 (the logarithmic rule with value `-∞` at probability zero): `ERealScoringRule.logRule`,
  `ERealScoringRule.logRule_of_eq_zero`, `ERealScoringRule.logRule_of_pos`,
  `ERealScoringRule.isRegular_logRule`, `ERealScoringRule.expectedScore_logRule_eq_bot_iff`,
  `ERealScoringRule.isStrictlyProper_logRule`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.GameTheory.ProperScoring

open scoped BigOperators
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)

/-- X1: a scoring rule with scores in the extended real line maps a reported distribution and an
outcome to a score in `EReal`. -/
abbrev ERealScoringRule (X : Type*) : Type _ := (X → ℝ) → X → EReal

namespace ERealScoringRule

/-- X1: regularity (Definition 2 of the source). At every probability distribution `q` on `X`
(the report) and outcome `i`, the score `S q i` is not `⊤`, and it is `⊥` only if `q i = 0`. -/
def IsRegular (X : Type*) [Fintype X] (S : ERealScoringRule X) : Prop :=
  ∀ q, IsSimplex q → ∀ i, S q i ≠ ⊤ ∧ (S q i = ⊥ → q i = 0)

/-- X1: the score `∑ i, (p i : EReal) * S q i` of reporting `q` under the weights `p`, computed
in `EReal`; when `p` is a probability distribution on `X` (the belief), it is the expected score
of reporting `q`, with a zero weight contributing `0` even against a `⊥` score. -/
noncomputable def expectedScore (X : Type*) [Fintype X] (S : ERealScoringRule X)
    (p q : X → ℝ) : EReal :=
  ∑ i, (p i : EReal) * S q i

/-- X1: propriety. For all probability distributions `p` (the belief) and `q` (the report) on
`X`, `expectedScore X S p q ≤ expectedScore X S p p` in `EReal`. -/
def IsProper (X : Type*) [Fintype X] (S : ERealScoringRule X) : Prop :=
  ∀ p q, IsSimplex p → IsSimplex q →
    expectedScore X S p q ≤ expectedScore X S p p

/-- X1: strict propriety. `S` is proper, and for probability distributions `p` and `q` on `X`,
`expectedScore X S p q = expectedScore X S p p` forces `q = p`. -/
def IsStrictlyProper (X : Type*) [Fintype X] (S : ERealScoringRule X) : Prop :=
  IsProper X S ∧ ∀ p q, IsSimplex p → IsSimplex q →
    expectedScore X S p q = expectedScore X S p p → q = p

/-! ### Private EReal sum toolkit -/

/-- A sum in `EReal` is `⊥` iff some term is. -/
private theorem ereal_sum_eq_bot_iff {ι : Type*} (s : Finset ι)
    (f : ι → EReal) :
    ∑ i ∈ s, f i = ⊥ ↔ ∃ i ∈ s, f i = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      have h0 : (0 : EReal) ≠ ⊥ := by
        have h := EReal.coe_ne_bot (0 : ℝ)
        rwa [EReal.coe_zero] at h
      constructor
      · intro hcon
        exact absurd hcon h0
      · rintro ⟨i, hi, -⟩
        exact absurd hi (Finset.notMem_empty i)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, EReal.add_eq_bot_iff, ih, Finset.exists_mem_insert]

/-- A sum of terms below `⊤` stays below `⊤`. -/
private theorem ereal_sum_ne_top_of_forall {ι : Type*} (s : Finset ι)
    (f : ι → EReal) :
    (∀ i ∈ s, f i ≠ ⊤) → ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _
      rw [Finset.sum_empty]
      have h := EReal.coe_ne_top (0 : ℝ)
      rwa [EReal.coe_zero] at h
  | insert a s ha ih =>
      intro htop
      rw [Finset.sum_insert ha]
      apply EReal.add_ne_top
      · exact htop a (Finset.mem_insert_self a s)
      · apply ih
        intro i hi
        exact htop i (Finset.mem_insert_of_mem hi)

/-- A sum of finite terms is finite. -/
private theorem ereal_exists_sum_eq_coe {ι : Type*} (s : Finset ι)
    (f : ι → EReal) :
    (∀ i ∈ s, ∃ r : ℝ, f i = r) → ∃ r : ℝ, ∑ i ∈ s, f i = r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨0, by rw [Finset.sum_empty]; exact EReal.coe_zero.symm⟩
  | insert a s ha ih =>
      intro hco
      obtain ⟨ra, hra⟩ := hco a (Finset.mem_insert_self a s)
      obtain ⟨rs, hrs⟩ := ih (fun i hi => hco i (Finset.mem_insert_of_mem hi))
      refine ⟨ra + rs, ?_⟩
      rw [Finset.sum_insert ha, hra, hrs, EReal.coe_add]

/-- Multiplication by a positive real is strictly monotone on `EReal`. -/
private theorem ereal_coe_mul_lt_mul_left_of_pos (a : ℝ) (ha : 0 < a) {u v : EReal}
    (h : u < v) : (a : EReal) * u < (a : EReal) * v := by
  have haE : (0 : EReal) < (a : EReal) := EReal.coe_pos.mpr ha
  cases hu : u with
  | bot =>
      subst hu
      rw [EReal.mul_bot_of_pos haE]
      cases hv : v with
      | bot =>
          subst hv
          exact absurd h (lt_irrefl _)
      | coe r =>
          subst hv
          rw [← EReal.coe_mul]
          exact bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)
      | top =>
          subst hv
          rw [EReal.mul_top_of_pos haE]
          exact bot_lt_top
  | coe s =>
      subst hu
      cases hv : v with
      | bot =>
          subst hv
          exact absurd h not_lt_bot
      | coe t =>
          subst hv
          rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
          rw [EReal.coe_lt_coe_iff] at h
          exact mul_lt_mul_of_pos_left h ha
      | top =>
          subst hv
          rw [← EReal.coe_mul, EReal.mul_top_of_pos haE]
          exact EReal.coe_lt_top _
  | top =>
      subst hu
      exact absurd h not_top_lt

/-! ### Real-valued rules (X2) -/

/-- X2: the real-valued scoring rule `S` read as a rule with scores in `EReal`. -/
def ofReal (X : Type*) (S : ScoringRule X) : ERealScoringRule X :=
  fun q i => (S q i : EReal)

/-- X2: on a finite outcome type, the expected scores of `ofReal X S` are the real expected
scores of `S`. -/
theorem expectedScore_ofReal (X : Type*) [Fintype X] (S : ScoringRule X) (p q : X → ℝ) :
    expectedScore X (ofReal X S) p q = (ProperScoring.expectedScore X S p q : EReal) := by
  simp only [expectedScore, ofReal, ← EReal.coe_mul, ← EReal.coe_finsetSum,
    ProperScoring.expectedScore]

/-- X2: a real-valued rule is regular. -/
theorem isRegular_ofReal (X : Type*) [Fintype X] (S : ScoringRule X) :
    IsRegular X (ofReal X S) := by
  intro q _ i
  refine ⟨?_, ?_⟩
  · change ((S q i : ℝ) : EReal) ≠ ⊤
    exact EReal.coe_ne_top _
  · intro hcon
    have hcon' : ((S q i : ℝ) : EReal) = ⊥ := hcon
    exact absurd hcon' (EReal.coe_ne_bot _)

/-- X2: `ofReal X S` is proper if and only if the real-valued rule `S` is proper. -/
theorem isProper_ofReal_iff (X : Type*) [Fintype X] (S : ScoringRule X) :
    IsProper X (ofReal X S) ↔ ProperScoring.IsProper X S := by
  constructor
  · intro h p q hp hq
    rw [← EReal.coe_le_coe_iff, ← expectedScore_ofReal, ← expectedScore_ofReal]
    exact h p q hp hq
  · intro h p q hp hq
    rw [expectedScore_ofReal, expectedScore_ofReal, EReal.coe_le_coe_iff]
    exact h p q hp hq

/-- X2: `ofReal X S` is strictly proper if and only if the real-valued rule `S` is strictly
proper. -/
theorem isStrictlyProper_ofReal_iff (X : Type*) [Fintype X] (S : ScoringRule X) :
    IsStrictlyProper X (ofReal X S) ↔ ProperScoring.IsStrictlyProper X S := by
  constructor
  · intro h
    refine ⟨(isProper_ofReal_iff X S).mp h.1, ?_⟩
    intro p q hp hq heq
    apply h.2 p q hp hq
    rw [expectedScore_ofReal, expectedScore_ofReal, heq]
  · intro h
    refine ⟨(isProper_ofReal_iff X S).mpr h.1, ?_⟩
    intro p q hp hq heq
    apply h.2 p q hp hq
    rw [expectedScore_ofReal, expectedScore_ofReal] at heq
    exact EReal.coe_eq_coe_iff.mp heq

/-! ### Expectation arithmetic (X3) -/

/-- X3: support violations, on a finite outcome type. For a probability distribution `p` (the
belief), the expected score of reporting `q` is `⊥` if and only if `p i > 0` and `S q i = ⊥`
for some outcome `i`. -/
theorem expectedScore_eq_bot_iff (X : Type*) [Fintype X] (S : ERealScoringRule X)
    (p q : X → ℝ) (hp : IsSimplex p) :
    expectedScore X S p q = ⊥ ↔ ∃ i, 0 < p i ∧ S q i = ⊥ := by
  classical
  have hp0 : ∀ i, 0 ≤ p i := ((isSimplex_iff p).mp hp).1
  have hexp : expectedScore X S p q = ∑ i, (p i : EReal) * S q i := rfl
  rw [hexp, ereal_sum_eq_bot_iff]
  constructor
  · rintro ⟨i, -, hi⟩
    rw [EReal.mul_eq_bot] at hi
    rcases hi with ⟨hbot, -⟩ | ⟨hpos, hSq⟩ | ⟨htop, -⟩ | ⟨hneg, -⟩
    · exact absurd hbot (EReal.coe_ne_bot _)
    · exact ⟨i, EReal.coe_pos.mp hpos, hSq⟩
    · exact absurd htop (EReal.coe_ne_top _)
    · exact absurd (EReal.coe_neg'.mp hneg) (not_lt.mpr (hp0 i))
  · rintro ⟨i, hpos, hSq⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [hSq]
    exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr hpos)

/-- X3: on a finite outcome type, for a regular rule and probability distributions `p` (the
belief) and `q` (the report), the expected score is not `⊤`. -/
theorem expectedScore_ne_top (X : Type*) [Fintype X] (S : ERealScoringRule X)
    (hS : IsRegular X S) (p q : X → ℝ) (hp : IsSimplex p) (hq : IsSimplex q) :
    expectedScore X S p q ≠ ⊤ := by
  classical
  have hp0 : ∀ i, 0 ≤ p i := ((isSimplex_iff p).mp hp).1
  have hexp : expectedScore X S p q = ∑ i, (p i : EReal) * S q i := rfl
  rw [hexp]
  apply ereal_sum_ne_top_of_forall
  intro i _
  have hSq : S q i ≠ ⊤ := (hS q hq i).1
  rw [EReal.mul_ne_top]
  exact ⟨Or.inl (EReal.coe_ne_bot _), Or.inl (EReal.coe_nonneg.mpr (hp0 i)),
    Or.inl (EReal.coe_ne_top _), Or.inr hSq⟩

/-- X3: on a finite outcome type, the self-expected score of a regular rule at a probability
distribution is finite. -/
theorem exists_expectedScore_self_eq_coe (X : Type*) [Fintype X] (S : ERealScoringRule X)
    (hS : IsRegular X S) (p : X → ℝ) (hp : IsSimplex p) :
    ∃ r : ℝ, expectedScore X S p p = r := by
  classical
  have hp0 : ∀ i, 0 ≤ p i := ((isSimplex_iff p).mp hp).1
  have hterm : ∀ i ∈ Finset.univ, ∃ r : ℝ, (p i : EReal) * S p i = r := by
    intro i _
    by_cases hpi : p i = 0
    · refine ⟨0, ?_⟩
      rw [hpi, EReal.coe_zero, zero_mul]
    · cases hSi : S p i with
      | bot =>
          have h0 : p i = 0 := (hS p hp i).2 hSi
          exact absurd h0 hpi
      | coe r =>
          exact ⟨p i * r, by rw [← EReal.coe_mul]⟩
      | top =>
          exact absurd hSi (hS p hp i).1
  have h := ereal_exists_sum_eq_coe Finset.univ (fun i => (p i : EReal) * S p i) hterm
  have hexp : expectedScore X S p p = ∑ i, (p i : EReal) * S p i := rfl
  rw [hexp]
  exact h

/-! ### Private Savage-representation toolkit -/

open Classical in
/-- The real-valued diagonal of a regular rule's self-expected score. -/
private noncomputable def erealDiagReal (X : Type*) [Fintype X] (S : ERealScoringRule X)
    (hS : IsRegular X S) : (X → ℝ) → ℝ :=
  fun p => if h : IsSimplex p then (exists_expectedScore_self_eq_coe X S hS p h).choose else 0

/-- The diagonal agrees with self-expected scores on the simplex. -/
private theorem erealDiagReal_spec (X : Type*) [Fintype X] (S : ERealScoringRule X)
    (hS : IsRegular X S) (p : X → ℝ) (hp : IsSimplex p) :
    expectedScore X S p p = (erealDiagReal X S hS p : EReal) := by
  unfold erealDiagReal
  rw [dite_eq_left hp]
  exact (exists_expectedScore_self_eq_coe X S hS p hp).choose_spec

/-- The probability-simplex weight functions form a convex set. -/
private theorem ereal_convex_simplexSet (X : Type*) [Finite X] :
    Convex ℝ {p : X → ℝ | IsSimplex p} := by
  let _ : Fintype X := Fintype.ofFinite X
  intro x hx y hy a b ha hb hab
  have hxS : IsSimplex x := hx
  have hyS : IsSimplex y := hy
  obtain ⟨hx0, hx1⟩ := (isSimplex_iff x).mp hxS
  obtain ⟨hy0, hy1⟩ := (isSimplex_iff y).mp hyS
  change IsSimplex (a • x + b • y)
  rw [isSimplex_iff]
  constructor
  · intro i
    show (0 : ℝ) ≤ (a • x + b • y) i
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i))
  · show (∑ i, (a • x + b • y) i) = 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx1, hy1,
      mul_one, mul_one, hab]

/-- A positive mixture of two distinct points differs from each. -/
private theorem ereal_mixture_ne_of_ne (X : Type*)
    (x y : X → ℝ) (hxy : x ≠ y)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ≠ x ∧ a • x + b • y ≠ y := by
  constructor
  · intro hcon
    apply hxy
    funext i
    have hi := congrFun hcon i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have ha1 : a = 1 - b := by linarith [hab]
    have hexpand : (1 - b) * x i = x i - b * x i := by ring
    rw [ha1, hexpand] at hi
    have hmul : b * y i = b * x i := by linarith [hi]
    have hb0 : b ≠ 0 := ne_of_gt hb
    exact (mul_left_cancel₀ hb0 hmul).symm
  · intro hcon
    apply hxy
    funext i
    have hi := congrFun hcon i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have hb1 : b = 1 - a := by linarith [hab]
    have hexpand : (1 - a) * y i = y i - a * y i := by ring
    rw [hb1, hexpand] at hi
    have hmul : a * x i = a * y i := by linarith [hi]
    have ha0 : a ≠ 0 := ne_of_gt ha
    exact mul_left_cancel₀ ha0 hmul

/-- Expected scores are affine in the belief weights when the weights and coefficients are
nonnegative. -/
private theorem ereal_expectedScore_mixture (X : Type*) [Fintype X] (S : ERealScoringRule X)
    (x y m : X → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    expectedScore X S (a • x + b • y) m
      = (a : EReal) * expectedScore X S x m + (b : EReal) * expectedScore X S y m := by
  have hterm : ∀ i, (((a • x + b • y) i : ℝ) : EReal) * S m i
      = (a : EReal) * ((x i : EReal) * S m i) + (b : EReal) * ((y i : EReal) * S m i) := by
    intro i
    have hmi : (a • x + b • y) i = a * x i + b * y i := by
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hmi, EReal.coe_add,
      EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr (mul_nonneg ha (hx i)))
        (EReal.coe_nonneg.mpr (mul_nonneg hb (hy i))),
      EReal.coe_mul, EReal.coe_mul, mul_assoc, mul_assoc]
  unfold expectedScore
  rw [EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ha) (EReal.coe_ne_top a),
    EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hb) (EReal.coe_ne_top b),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => hterm i)

/-- The diagonal of a proper rule is convex on the simplex. -/
private theorem ereal_convexOn_diagReal_of_isProper (X : Type*) [Fintype X]
    (S : ERealScoringRule X) (hS : IsRegular X S) (hP : IsProper X S) :
    ConvexOn ℝ {p | IsSimplex p} (erealDiagReal X S hS) := by
  refine ⟨ereal_convex_simplexSet X, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxS : IsSimplex x := hx
  have hyS : IsSimplex y := hy
  have hmS : IsSimplex (a • x + b • y) :=
    ereal_convex_simplexSet X hx hy ha hb hab
  have hx0 : ∀ i, 0 ≤ x i := ((isSimplex_iff x).mp hxS).1
  have hy0 : ∀ i, 0 ≤ y i := ((isSimplex_iff y).mp hyS).1
  have hdecomp := ereal_expectedScore_mixture X S x y (a • x + b • y) a b ha hb hx0 hy0
  have hle1 : expectedScore X S x (a • x + b • y) ≤ expectedScore X S x x :=
    hP x (a • x + b • y) hxS hmS
  have hle2 : expectedScore X S y (a • x + b • y) ≤ expectedScore X S y y :=
    hP y (a • x + b • y) hyS hmS
  have hGx := erealDiagReal_spec X S hS x hxS
  have hGy := erealDiagReal_spec X S hS y hyS
  have hGm := erealDiagReal_spec X S hS (a • x + b • y) hmS
  rw [← EReal.coe_le_coe_iff, smul_eq_mul, smul_eq_mul, EReal.coe_add, EReal.coe_mul,
    EReal.coe_mul, ← hGx, ← hGy, ← hGm, hdecomp]
  exact add_le_add (mul_le_mul_of_nonneg_left hle1 (EReal.coe_nonneg.mpr ha))
    (mul_le_mul_of_nonneg_left hle2 (EReal.coe_nonneg.mpr hb))

/-- Propriety gives the subgradient inequality for the diagonal with selection `S`. -/
private theorem ereal_diagReal_subgradient_of_isProper (X : Type*) [Fintype X]
    (S : ERealScoringRule X) (hS : IsRegular X S) (hP : IsProper X S) :
    ∀ p q, IsSimplex p → IsSimplex q →
      (erealDiagReal X S hS p : EReal) + ∑ i, S p i * ((q i - p i : ℝ) : EReal)
        ≤ (erealDiagReal X S hS q : EReal) := by
  classical
  intro p q hp hq
  have hGp := erealDiagReal_spec X S hS p hp
  have hGq := erealDiagReal_spec X S hS q hq
  have hq0 : ∀ i, 0 ≤ q i := ((isSimplex_iff q).mp hq).1
  rw [← hGp, ← hGq]
  by_cases hBot : ∑ i, S p i * ((q i - p i : ℝ) : EReal) = ⊥
  · rw [hBot, EReal.add_bot]
    exact bot_le
  · have hterm_ne : ∀ i, S p i * ((q i - p i : ℝ) : EReal) ≠ ⊥ := by
      intro i hi
      exact hBot ((ereal_sum_eq_bot_iff Finset.univ _).mpr ⟨i, Finset.mem_univ i, hi⟩)
    have hrep3 : ∀ i, ∃ g a b : ℝ,
        S p i * ((q i - p i : ℝ) : EReal) = g ∧ (q i : EReal) * S p i = a ∧
        (p i : EReal) * S p i = b ∧ g = a - b := by
      intro i
      cases hSi : S p i with
      | bot =>
          have hpi0 : p i = 0 := (hS p hp i).2 hSi
          have hle : q i - p i ≤ 0 := by
            by_contra hcon
            have hpos : 0 < q i - p i := not_le.mp hcon
            have hcon2 : S p i * ((q i - p i : ℝ) : EReal) = ⊥ := by
              rw [hSi]
              exact EReal.bot_mul_coe_of_pos hpos
            exact hterm_ne i hcon2
          have hqi0 : q i = 0 := by
            rw [hpi0, sub_zero] at hle
            exact le_antisymm hle (hq0 i)
          refine ⟨0, 0, 0, ?_, ?_, ?_, by ring⟩
          · rw [hpi0, hqi0, sub_zero, EReal.coe_zero, mul_zero]
          · rw [hqi0, EReal.coe_zero, zero_mul]
          · rw [hpi0, EReal.coe_zero, zero_mul]
      | coe r =>
          refine ⟨r * (q i - p i), q i * r, p i * r, ?_, ?_, ?_, by ring⟩
          · rw [← EReal.coe_mul]
          · rw [← EReal.coe_mul]
          · rw [← EReal.coe_mul]
      | top =>
          exact absurd hSi (hS p hp i).1
    choose g a b hg using hrep3
    have hsumG : ∑ i, S p i * ((q i - p i : ℝ) : EReal) = ((∑ i, g i : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      exact Finset.sum_congr rfl (fun i _ => (hg i).1)
    have hsumA : expectedScore X S q p = ((∑ i, a i : ℝ) : EReal) := by
      have hexp : expectedScore X S q p = ∑ i, (q i : EReal) * S p i := rfl
      rw [hexp, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl (fun i _ => (hg i).2.1)
    have hsumB : expectedScore X S p p = ((∑ i, b i : ℝ) : EReal) := by
      have hexp : expectedScore X S p p = ∑ i, (p i : EReal) * S p i := rfl
      rw [hexp, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl (fun i _ => (hg i).2.2.1)
    have hgab : ∑ i, g i = ∑ i, a i - ∑ i, b i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => (hg i).2.2.2)
    have hb_eq : ∑ i, b i = erealDiagReal X S hS p := by
      have h := hsumB.symm.trans hGp
      exact EReal.coe_eq_coe_iff.mp h
    have ha_le : ∑ i, a i ≤ erealDiagReal X S hS q := by
      have hle : expectedScore X S q p ≤ expectedScore X S q q := hP q p hq hp
      rw [hsumA, hGq] at hle
      exact EReal.coe_le_coe_iff.mp hle
    rw [hsumG, hGp, hGq, ← EReal.coe_add, EReal.coe_le_coe_iff, hgab, hb_eq]
    linarith [ha_le]

/-- The diagonal with selection `S` satisfies the representation equation. -/
private theorem ereal_hasRepresentation_diagReal (X : Type*) [Fintype X]
    (S : ERealScoringRule X) (hS : IsRegular X S) :
    ∀ p, IsSimplex p → ∀ i,
      S p i = (erealDiagReal X S hS p : EReal) - ∑ j, S p j * (p j : EReal) + S p i := by
  intro p hp i
  have hGp := erealDiagReal_spec X S hS p hp
  have hT : ∑ j, S p j * (p j : EReal) = (erealDiagReal X S hS p : EReal) := by
    rw [← hGp]
    unfold expectedScore
    apply Finset.sum_congr rfl
    intro j _
    exact EReal.mul_comm _ _
  rw [hT, ← EReal.coe_sub, sub_self, EReal.coe_zero, zero_add]

/-- Under a Savage representation, the expected score at an arbitrary belief, assuming the
`G'` side conditions. -/
private theorem ereal_expectedScore_eq_of_hasRepresentation (X : Type*) [Fintype X]
    (S : ERealScoringRule X)
    {G : (X → ℝ) → ℝ} {G' : (X → ℝ) → X → EReal}
    (p r : X → ℝ) (hp : IsSimplex p) (hr : IsSimplex r)
    (hGreg : ∀ i, G' r i ≠ ⊤ ∧ (G' r i = ⊥ → r i = 0))
    (hrep : ∀ i, S r i = (G r : EReal) - ∑ j, G' r j * (r j : EReal) + G' r i) :
    expectedScore X S p r = (G r : EReal) + ∑ i, G' r i * ((p i - r i : ℝ) : EReal) := by
  classical
  have hp0 : ∀ i, 0 ≤ p i := ((isSimplex_iff p).mp hp).1
  have hr0 : ∀ i, 0 ≤ r i := ((isSimplex_iff r).mp hr).1
  have hp1 : ∑ i, p i = 1 := ((isSimplex_iff p).mp hp).2
  have hTterm : ∀ j ∈ Finset.univ, ∃ t : ℝ, G' r j * (r j : EReal) = t := by
    intro j _
    by_cases hrj : r j = 0
    · refine ⟨0, ?_⟩
      rw [hrj, EReal.coe_zero, mul_zero]
    · cases hGj : G' r j with
      | bot =>
          exact absurd ((hGreg j).2 hGj) hrj
      | coe g =>
          exact ⟨g * r j, by rw [← EReal.coe_mul]⟩
      | top =>
          exact absurd hGj (hGreg j).1
  obtain ⟨tSum, hTsum⟩ := ereal_exists_sum_eq_coe Finset.univ _ hTterm
  have hmain : ∀ i, (p i : EReal) * S r i
      = (p i : EReal) * ((G r - tSum : ℝ) : EReal)
        + (G' r i * (r i : EReal) + G' r i * ((p i - r i : ℝ) : EReal)) := by
    intro i
    rw [hrep i, hTsum, ← EReal.coe_sub,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (hp0 i))
        (EReal.coe_ne_top _)]
    congr 1
    cases hGi : G' r i with
    | bot =>
        have hri0 : r i = 0 := (hGreg i).2 hGi
        rw [hri0, sub_zero, EReal.coe_zero, mul_zero, zero_add]
        exact EReal.mul_comm _ _
    | coe g =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
        congr 1
        ring
    | top =>
        exact absurd hGi (hGreg i).1
  have hsumX : ∑ i, (p i : EReal) * ((G r - tSum : ℝ) : EReal)
      = ((G r - tSum : ℝ) : EReal) := by
    calc ∑ i, (p i : EReal) * ((G r - tSum : ℝ) : EReal)
        = ∑ i, ((p i * (G r - tSum) : ℝ) : EReal) :=
          Finset.sum_congr rfl (fun i _ => (EReal.coe_mul _ _).symm)
      _ = ((∑ i, p i * (G r - tSum) : ℝ) : EReal) := (EReal.coe_finsetSum _ _).symm
      _ = ((G r - tSum : ℝ) : EReal) := by
            congr 1
            rw [← Finset.sum_mul, hp1, one_mul]
  have hexp : expectedScore X S p r = ∑ i, (p i : EReal) * S r i := rfl
  rw [hexp]
  calc ∑ i, (p i : EReal) * S r i
      = ∑ i, ((p i : EReal) * ((G r - tSum : ℝ) : EReal)
          + (G' r i * (r i : EReal) + G' r i * ((p i - r i : ℝ) : EReal))) :=
        Finset.sum_congr rfl (fun i _ => hmain i)
    _ = (∑ i, (p i : EReal) * ((G r - tSum : ℝ) : EReal))
          + (∑ i, G' r i * (r i : EReal) + ∑ i, G' r i * ((p i - r i : ℝ) : EReal)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (G r : EReal) + ∑ i, G' r i * ((p i - r i : ℝ) : EReal) := by
          rw [hsumX, hTsum, ← add_assoc, ← EReal.coe_add]
          congr 1
          congr 1
          ring

/-- Under a Savage representation, the diagonal agrees with `G`. -/
private theorem ereal_expectedScore_self_eq_of_hasRepresentation (X : Type*) [Fintype X]
    (S : ERealScoringRule X)
    {G : (X → ℝ) → ℝ} {G' : (X → ℝ) → X → EReal}
    (r : X → ℝ) (hr : IsSimplex r)
    (hGreg : ∀ i, G' r i ≠ ⊤ ∧ (G' r i = ⊥ → r i = 0))
    (hrep : ∀ i, S r i = (G r : EReal) - ∑ j, G' r j * (r j : EReal) + G' r i) :
    expectedScore X S r r = (G r : EReal) := by
  have h := ereal_expectedScore_eq_of_hasRepresentation X S r r hr hr hGreg hrep
  have hzero : (∑ i, G' r i * ((r i - r i : ℝ) : EReal)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [sub_self, EReal.coe_zero, mul_zero]
  rw [hzero, add_zero] at h
  exact h

/-- A Savage representation with the subgradient inequality gives propriety. -/
private theorem ereal_isProper_of_hasRepresentation (X : Type*) [Fintype X]
    (S : ERealScoringRule X)
    {G : (X → ℝ) → ℝ} {G' : (X → ℝ) → X → EReal}
    (hGreg : ∀ p, IsSimplex p → ∀ i, G' p i ≠ ⊤ ∧ (G' p i = ⊥ → p i = 0))
    (hrep : ∀ p, IsSimplex p → ∀ i,
      S p i = (G p : EReal) - ∑ j, G' p j * (p j : EReal) + G' p i)
    (hsub : ∀ p q, IsSimplex p → IsSimplex q →
      (G p : EReal) + ∑ i, G' p i * ((q i - p i : ℝ) : EReal) ≤ (G q : EReal)) :
    IsProper X S := by
  intro p q hp hq
  show expectedScore X S p q ≤ expectedScore X S p p
  have hEq := ereal_expectedScore_eq_of_hasRepresentation X S p q hp hq (hGreg q hq) (hrep q hq)
  have hDiag := ereal_expectedScore_self_eq_of_hasRepresentation X S p hp (hGreg p hp) (hrep p hp)
  rw [hEq, hDiag]
  exact hsub q p hq hp

/-- The diagonal of a strictly proper rule is strictly convex on the simplex. -/
private theorem ereal_strictConvexOn_diagReal_of_isStrictlyProper (X : Type*) [Fintype X]
    (S : ERealScoringRule X) (hS : IsRegular X S) (hSP : IsStrictlyProper X S) :
    StrictConvexOn ℝ {p | IsSimplex p} (erealDiagReal X S hS) := by
  obtain ⟨hProper, huniq⟩ := hSP
  refine ⟨ereal_convex_simplexSet X, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hxS : IsSimplex x := hx
  have hyS : IsSimplex y := hy
  have hmS : IsSimplex (a • x + b • y) :=
    ereal_convex_simplexSet X hx hy ha.le hb.le hab
  obtain ⟨hrex, hrey⟩ := ereal_mixture_ne_of_ne X x y hxy a b ha hb hab
  have hlt1 : expectedScore X S x (a • x + b • y) < expectedScore X S x x := by
    have hle := hProper x (a • x + b • y) hxS hmS
    have hne : expectedScore X S x (a • x + b • y) ≠ expectedScore X S x x := by
      intro heq
      exact hrex (huniq x (a • x + b • y) hxS hmS heq)
    exact lt_of_le_of_ne hle hne
  have hlt2 : expectedScore X S y (a • x + b • y) < expectedScore X S y y := by
    have hle := hProper y (a • x + b • y) hyS hmS
    have hne : expectedScore X S y (a • x + b • y) ≠ expectedScore X S y y := by
      intro heq
      exact hrey (huniq y (a • x + b • y) hyS hmS heq)
    exact lt_of_le_of_ne hle hne
  have hx0 : ∀ i, 0 ≤ x i := ((isSimplex_iff x).mp hxS).1
  have hy0 : ∀ i, 0 ≤ y i := ((isSimplex_iff y).mp hyS).1
  have hdecomp := ereal_expectedScore_mixture X S x y (a • x + b • y) a b ha.le hb.le hx0 hy0
  have hGx := erealDiagReal_spec X S hS x hxS
  have hGy := erealDiagReal_spec X S hS y hyS
  have hGm := erealDiagReal_spec X S hS (a • x + b • y) hmS
  rw [← EReal.coe_lt_coe_iff, smul_eq_mul, smul_eq_mul, EReal.coe_add, EReal.coe_mul,
    EReal.coe_mul, ← hGx, ← hGy, ← hGm, hdecomp]
  exact EReal.add_lt_add (ereal_coe_mul_lt_mul_left_of_pos a ha hlt1)
    (ereal_coe_mul_lt_mul_left_of_pos b hb hlt2)

/-- Propriety with a strictly convex diagonal forces unique optimal reports. -/
private theorem ereal_eq_of_expectedScore_eq_of_isProper_of_strictConvexOn
    (X : Type*) [Fintype X] (S : ERealScoringRule X) (hS : IsRegular X S)
    (hProper : IsProper X S)
    (hconv : StrictConvexOn ℝ {p | IsSimplex p} (erealDiagReal X S hS))
    (p q : X → ℝ) (hp : IsSimplex p) (hq : IsSimplex q)
    (heq : expectedScore X S p q = expectedScore X S p p) :
    q = p := by
  by_contra hne
  have hne' : p ≠ q := fun h => hne h.symm
  have hmem_p : p ∈ {p : X → ℝ | IsSimplex p} := hp
  have hmem_q : q ∈ {p : X → ℝ | IsSimplex p} := hq
  have hmS : IsSimplex ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) :=
    hconv.1 hmem_p hmem_q (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hstrict : erealDiagReal X S hS ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)
      < (1 / 2 : ℝ) • erealDiagReal X S hS p + (1 / 2 : ℝ) • erealDiagReal X S hS q :=
    hconv.2 hmem_p hmem_q hne' (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hGp := erealDiagReal_spec X S hS p hp
  have hGq := erealDiagReal_spec X S hS q hq
  have hGm := erealDiagReal_spec X S hS ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) hmS
  have hp0 : ∀ i, 0 ≤ p i := ((isSimplex_iff p).mp hp).1
  have hq0 : ∀ i, 0 ≤ q i := ((isSimplex_iff q).mp hq).1
  have hAm : expectedScore X S ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) q
      = ((1 / 2 : ℝ) : EReal) * expectedScore X S p q
        + ((1 / 2 : ℝ) : EReal) * expectedScore X S q q :=
    ereal_expectedScore_mixture X S p q q (1 / 2) (1 / 2) (by norm_num) (by norm_num) hp0 hq0
  have hAale : expectedScore X S ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) q
      ≤ expectedScore X S ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)
        ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) :=
    hProper _ q hmS hq
  rw [heq, hGp, hGq] at hAm
  have hcontra : ((1 / 2 : ℝ) : EReal) * (erealDiagReal X S hS p : EReal)
      + ((1 / 2 : ℝ) : EReal) * (erealDiagReal X S hS q : EReal)
      ≤ (erealDiagReal X S hS ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) : EReal) := by
    rw [← hAm, ← hGm]
    exact hAale
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcontra
  rw [smul_eq_mul, smul_eq_mul] at hstrict
  linarith [hstrict, hcontra]

/-! ### Theorem 2 (X4, X5) -/

/-- X4: a regular scoring rule `S` with scores in `EReal` on a finite outcome type is proper if
and only if there are a real function `G`, convex on the probability simplex, and a generalized
subgradient selection `G'` of `G` on the simplex, with `G' p i ≠ ⊤` and `G' p i = ⊥` only if
`p i = 0`, and `G p + ∑ i, G' p i * (q i - p i) ≤ G q` in `EReal` for all probability
distributions `p` and `q`, such that `S p i = G p - ∑ j, G' p j * p j + G' p i` for every
probability distribution `p` and outcome `i`. -/
theorem isProper_iff_exists_convexOn_subgradient (X : Type*) [Fintype X]
    (S : ERealScoringRule X) (hS : IsRegular X S) :
    IsProper X S ↔
      ∃ G : (X → ℝ) → ℝ, ∃ G' : (X → ℝ) → X → EReal,
        ConvexOn ℝ {p | IsSimplex p} G ∧
        (∀ p, IsSimplex p → ∀ i, G' p i ≠ ⊤ ∧ (G' p i = ⊥ → p i = 0)) ∧
        (∀ p q, IsSimplex p → IsSimplex q →
          (G p : EReal) + ∑ i, G' p i * ((q i - p i : ℝ) : EReal) ≤ (G q : EReal)) ∧
        ∀ p, IsSimplex p → ∀ i,
          S p i = (G p : EReal) - ∑ j, G' p j * (p j : EReal) + G' p i := by
  constructor
  · intro hP
    exact ⟨erealDiagReal X S hS, S,
      ereal_convexOn_diagReal_of_isProper X S hS hP,
      hS,
      ereal_diagReal_subgradient_of_isProper X S hS hP,
      ereal_hasRepresentation_diagReal X S hS⟩
  · rintro ⟨G, G', -, hGreg, hsub, hrep⟩
    exact ereal_isProper_of_hasRepresentation X S hGreg hrep hsub

/-- X5: a regular scoring rule `S` with scores in `EReal` on a finite outcome type is strictly
proper if and only if there are a real function `G`, strictly convex on the probability simplex,
and a generalized subgradient selection `G'` of `G` on the simplex, with `G' p i ≠ ⊤` and
`G' p i = ⊥` only if `p i = 0`, and `G p + ∑ i, G' p i * (q i - p i) ≤ G q` in `EReal` for all
probability distributions `p` and `q`, such that `S p i = G p - ∑ j, G' p j * p j + G' p i` for
every probability distribution `p` and outcome `i`. -/
theorem isStrictlyProper_iff_exists_strictConvexOn_subgradient (X : Type*) [Fintype X]
    (S : ERealScoringRule X) (hS : IsRegular X S) :
    IsStrictlyProper X S ↔
      ∃ G : (X → ℝ) → ℝ, ∃ G' : (X → ℝ) → X → EReal,
        StrictConvexOn ℝ {p | IsSimplex p} G ∧
        (∀ p, IsSimplex p → ∀ i, G' p i ≠ ⊤ ∧ (G' p i = ⊥ → p i = 0)) ∧
        (∀ p q, IsSimplex p → IsSimplex q →
          (G p : EReal) + ∑ i, G' p i * ((q i - p i : ℝ) : EReal) ≤ (G q : EReal)) ∧
        ∀ p, IsSimplex p → ∀ i,
          S p i = (G p : EReal) - ∑ j, G' p j * (p j : EReal) + G' p i := by
  constructor
  · intro hSP
    have hP : IsProper X S := hSP.1
    exact ⟨erealDiagReal X S hS, S,
      ereal_strictConvexOn_diagReal_of_isStrictlyProper X S hS hSP,
      hS,
      ereal_diagReal_subgradient_of_isProper X S hS hP,
      ereal_hasRepresentation_diagReal X S hS⟩
  · rintro ⟨G, G', hconv, hGreg, hsub, hrep⟩
    have hP : IsProper X S := ereal_isProper_of_hasRepresentation X S hGreg hrep hsub
    have hEqOn : Set.EqOn G (erealDiagReal X S hS) {p | IsSimplex p} := by
      intro r hr
      have hrS : IsSimplex r := hr
      have hself :=
        ereal_expectedScore_self_eq_of_hasRepresentation X S r hrS (hGreg r hrS) (hrep r hrS)
      have hspec := erealDiagReal_spec X S hS r hrS
      rw [hself] at hspec
      exact EReal.coe_eq_coe_iff.mp hspec
    have hconvD : StrictConvexOn ℝ {p | IsSimplex p} (erealDiagReal X S hS) :=
      hconv.congr hEqOn
    refine ⟨hP, ?_⟩
    intro p q hp hq heq
    exact ereal_eq_of_expectedScore_eq_of_isProper_of_strictConvexOn X S hS hP hconvD p q hp hq heq

/-! ### The remark after Theorem 2 (X6) -/

/-- X6: a regular scoring rule `S` with scores in `EReal` on a finite outcome type is proper if
and only if its self-expected score is a real function `G` on the probability simplex that is
convex there and, at every probability distribution `p`, has the score vector `S p` as a
generalized subgradient: `G p + ∑ i, S p i * (q i - p i) ≤ G q` in `EReal` for every probability
distribution `q`. -/
theorem isProper_iff_convexOn_expectedScore_subgradient (X : Type*) [Fintype X]
    (S : ERealScoringRule X) (hS : IsRegular X S) :
    IsProper X S ↔
      ∃ G : (X → ℝ) → ℝ, (∀ p, IsSimplex p → expectedScore X S p p = G p) ∧
        ConvexOn ℝ {p | IsSimplex p} G ∧
        ∀ p q, IsSimplex p → IsSimplex q →
          (G p : EReal) + ∑ i, S p i * ((q i - p i : ℝ) : EReal) ≤ (G q : EReal) := by
  constructor
  · intro hP
    exact ⟨erealDiagReal X S hS,
      erealDiagReal_spec X S hS,
      ereal_convexOn_diagReal_of_isProper X S hS hP,
      ereal_diagReal_subgradient_of_isProper X S hS hP⟩
  · rintro ⟨G, hdiag, -, hsub⟩
    have hrep : ∀ p, IsSimplex p → ∀ i,
        S p i = (G p : EReal) - ∑ j, S p j * (p j : EReal) + S p i := by
      intro p hp i
      have hT : ∑ j, S p j * (p j : EReal) = (G p : EReal) := by
        rw [← hdiag p hp]
        unfold expectedScore
        apply Finset.sum_congr rfl
        intro j _
        exact EReal.mul_comm _ _
      rw [hT, ← EReal.coe_sub, sub_self, EReal.coe_zero, zero_add]
    exact ereal_isProper_of_hasRepresentation X S hS hrep hsub

/-- X6: a regular scoring rule `S` with scores in `EReal` on a finite outcome type is strictly
proper if and only if it is proper and its self-expected score is a real function `G` on the
probability simplex that is strictly convex there. -/
theorem isStrictlyProper_iff_isProper_and_strictConvexOn (X : Type*) [Fintype X]
    (S : ERealScoringRule X) (hS : IsRegular X S) :
    IsStrictlyProper X S ↔
      IsProper X S ∧ ∃ G : (X → ℝ) → ℝ, (∀ p, IsSimplex p → expectedScore X S p p = G p) ∧
        StrictConvexOn ℝ {p | IsSimplex p} G := by
  constructor
  · intro hSP
    have hP : IsProper X S := hSP.1
    exact ⟨hP, erealDiagReal X S hS, erealDiagReal_spec X S hS,
      ereal_strictConvexOn_diagReal_of_isStrictlyProper X S hS hSP⟩
  · rintro ⟨hP, G, hdiag, hconv⟩
    have hEqOn : Set.EqOn G (erealDiagReal X S hS) {p | IsSimplex p} := by
      intro r hr
      have hrS : IsSimplex r := hr
      have hspec := erealDiagReal_spec X S hS r hrS
      rw [hdiag r hrS] at hspec
      exact EReal.coe_eq_coe_iff.mp hspec
    have hconvD : StrictConvexOn ℝ {p | IsSimplex p} (erealDiagReal X S hS) :=
      hconv.congr hEqOn
    refine ⟨hP, ?_⟩
    intro p q hp hq heq
    exact ereal_eq_of_expectedScore_eq_of_isProper_of_strictConvexOn X S hS hP hconvD p q hp hq heq

/-! ### Private logarithmic-rule toolkit -/

/-- Per-outcome Gibbs bound for the logarithmic rule. -/
private theorem ereal_log_gibbs_term_le (X : Type*)
    (p q : X → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i)
    (hsupp : ∀ i, 0 < p i → q i ≠ 0) (i : X) :
    p i * Real.log (q i) ≤ p i * Real.log (p i) + (q i - p i) := by
  classical
  by_cases hpi : p i = 0
  · rw [hpi, zero_mul, zero_mul, zero_add, sub_zero]
    exact hq0 i
  · have hpos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpi)
    have hqi : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm (hsupp i hpos))
    have hpi0 : p i ≠ 0 := hpi
    have hlog : Real.log (q i / p i) ≤ q i / p i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hqi hpos)
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
    have hcancel : p i * (q i / p i) = q i := by
      rw [div_eq_mul_inv, mul_comm (p i) (q i * (p i)⁻¹), mul_assoc,
        inv_mul_cancel₀ hpi0, mul_one]
    have hfield : p i * (q i / p i - 1) = q i - p i := by
      rw [mul_sub, hcancel, mul_one]
    rw [Real.log_div (ne_of_gt hqi) (ne_of_gt hpos), mul_sub, hfield] at hmul
    linarith [hmul]

/-- Gibbs' inequality for the logarithmic rule on the simplex, when `q` is nonzero wherever
`p` is positive. -/
private theorem ereal_log_gibbs_le (X : Type*) [Fintype X]
    (p q : X → ℝ) (hp : IsSimplex p) (hq : IsSimplex q)
    (hsupp : ∀ i, 0 < p i → q i ≠ 0) :
    ∑ i, p i * Real.log (q i) ≤ ∑ i, p i * Real.log (p i) := by
  classical
  have hp0 : ∀ i, 0 ≤ p i := ((isSimplex_iff p).mp hp).1
  have hq0 : ∀ i, 0 ≤ q i := ((isSimplex_iff q).mp hq).1
  have hp1 : ∑ i, p i = 1 := ((isSimplex_iff p).mp hp).2
  have hq1 : ∑ i, q i = 1 := ((isSimplex_iff q).mp hq).2
  have hsum : ∑ i, p i * Real.log (q i)
      ≤ ∑ i, (p i * Real.log (p i) + (q i - p i)) :=
    Finset.sum_le_sum (fun i _ => ereal_log_gibbs_term_le X p q hp0 hq0 hsupp i)
  rw [Finset.sum_add_distrib] at hsum
  have hqp : ∑ i, (q i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, hq1, hp1, sub_self]
  rw [hqp, add_zero] at hsum
  exact hsum

/-- Equality in Gibbs' inequality forces the reports to agree, when `q` is nonzero wherever
`p` is positive. -/
private theorem ereal_log_eq_of_gibbs_eq (X : Type*) [Fintype X]
    (p q : X → ℝ) (hp : IsSimplex p) (hq : IsSimplex q)
    (hsupp : ∀ i, 0 < p i → q i ≠ 0)
    (hEq : ∑ i, p i * Real.log (q i) = ∑ i, p i * Real.log (p i)) :
    q = p := by
  classical
  have hp0 : ∀ i, 0 ≤ p i := ((isSimplex_iff p).mp hp).1
  have hq0 : ∀ i, 0 ≤ q i := ((isSimplex_iff q).mp hq).1
  have hp1 : ∑ i, p i = 1 := ((isSimplex_iff p).mp hp).2
  have hq1 : ∑ i, q i = 1 := ((isSimplex_iff q).mp hq).2
  have hterm : ∀ i, p i * Real.log (q i)
      ≤ p i * Real.log (p i) + (q i - p i) :=
    fun i => ereal_log_gibbs_term_le X p q hp0 hq0 hsupp i
  have hqp : ∑ i, (q i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, hq1, hp1, sub_self]
  have hsumEq : ∑ i, p i * Real.log (q i)
      = ∑ i, (p i * Real.log (p i) + (q i - p i)) := by
    rw [Finset.sum_add_distrib, hqp, add_zero]
    exact hEq
  have heq_terms : ∀ i ∈ Finset.univ, p i * Real.log (q i)
      = p i * Real.log (p i) + (q i - p i) :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hterm i)).mp hsumEq
  have hagree : ∀ i, 0 < p i → q i = p i := by
    intro i hpos
    have hqi : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm (hsupp i hpos))
    have hpi0 : p i ≠ 0 := ne_of_gt hpos
    have hterm_i := heq_terms i (Finset.mem_univ i)
    by_contra hne
    have hdiv_ne : q i / p i ≠ 1 :=
      fun hcon => hne ((div_eq_one_iff_eq hpi0).mp hcon)
    have hstrict : Real.log (q i / p i) < q i / p i - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hqi hpos) hdiv_ne
    have hmul := mul_lt_mul_of_pos_left hstrict hpos
    have hcancel : p i * (q i / p i) = q i := by
      rw [div_eq_mul_inv, mul_comm (p i) (q i * (p i)⁻¹), mul_assoc,
        inv_mul_cancel₀ hpi0, mul_one]
    have hfield : p i * (q i / p i - 1) = q i - p i := by
      rw [mul_sub, hcancel, mul_one]
    rw [hfield] at hmul
    have hcon : p i * Real.log (q i / p i) = q i - p i := by
      rw [Real.log_div (ne_of_gt hqi) (ne_of_gt hpos), mul_sub]
      linarith [hterm_i]
    rw [hcon] at hmul
    exact lt_irrefl _ hmul
  have hdiff : ∀ i ∈ Finset.univ, 0 ≤ q i - p i := by
    intro i _
    by_cases hpos : 0 < p i
    · have h0 : q i - p i = 0 := by rw [hagree i hpos, sub_self]
      linarith [h0]
    · have hpi0 : p i = 0 := le_antisymm (le_of_not_gt hpos) (hp0 i)
      rw [hpi0, sub_zero]
      exact hq0 i
  have hall0 : ∀ i ∈ Finset.univ, q i - p i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hdiff).mp hqp
  funext i
  by_cases hpos : 0 < p i
  · exact hagree i hpos
  · have hpi0 : p i = 0 := le_antisymm (le_of_not_gt hpos) (hp0 i)
    have h0 := hall0 i (Finset.mem_univ i)
    rw [hpi0, sub_zero] at h0
    rw [h0, hpi0]

/-! ### The logarithmic rule (X7) -/

/-- X7: the logarithmic rule with scores in `EReal`,
`logRule X q i = ENNReal.log (ENNReal.ofReal (q i))`: it is `Real.log (q i)` when `0 < q i` and
`⊥` when `q i ≤ 0`, in particular `⊥` at probability zero. -/
noncomputable def logRule (X : Type*) : ERealScoringRule X :=
  fun q i => ENNReal.log (ENNReal.ofReal (q i))

/-- X7: the logarithmic rule scores `⊥` at an outcome of probability zero. -/
theorem logRule_of_eq_zero (X : Type*) (q : X → ℝ) (i : X) (h : q i = 0) :
    logRule X q i = ⊥ := by
  change ENNReal.log (ENNReal.ofReal (q i)) = ⊥
  rw [h, ENNReal.ofReal_zero, ENNReal.log_zero]

/-- X7: the logarithmic rule scores `Real.log (q i)` at an outcome of positive probability. -/
theorem logRule_of_pos (X : Type*) (q : X → ℝ) (i : X) (h : 0 < q i) :
    logRule X q i = (Real.log (q i) : EReal) := by
  change ENNReal.log (ENNReal.ofReal (q i)) = (Real.log (q i) : EReal)
  exact ENNReal.log_ofReal_of_pos h

/-- Each expected-log-score term is finite away from support violations. -/
private theorem ereal_logRule_term_eq_coe (X : Type*)
    (p q : X → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i)
    (hsupp : ∀ i, 0 < p i → q i ≠ 0) (i : X) :
    (p i : EReal) * logRule X q i = ((p i * Real.log (q i) : ℝ) : EReal) := by
  classical
  by_cases hpi : p i = 0
  · rw [hpi, EReal.coe_zero, zero_mul, zero_mul, EReal.coe_zero]
  · have hpos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpi)
    have hqi : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm (hsupp i hpos))
    rw [logRule_of_pos X q i hqi, ← EReal.coe_mul]

/-- The expected log score is finite away from support violations. -/
private theorem ereal_logRule_expectedScore_eq_coe (X : Type*) [Fintype X]
    (p q : X → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i)
    (hsupp : ∀ i, 0 < p i → q i ≠ 0) :
    expectedScore X (logRule X) p q = ((∑ i, p i * Real.log (q i) : ℝ) : EReal) := by
  classical
  have hexp : expectedScore X (logRule X) p q
      = ∑ i, (p i : EReal) * logRule X q i := rfl
  rw [hexp, EReal.coe_finsetSum]
  exact Finset.sum_congr rfl (fun i _ => ereal_logRule_term_eq_coe X p q hp0 hq0 hsupp i)

/-- X7: the logarithmic rule is regular. -/
theorem isRegular_logRule (X : Type*) [Fintype X] : IsRegular X (logRule X) := by
  intro q hq i
  have hq0 : ∀ i, 0 ≤ q i := ((isSimplex_iff q).mp hq).1
  refine ⟨?_, ?_⟩
  · change ENNReal.log (ENNReal.ofReal (q i)) ≠ ⊤
    intro hcon
    rw [ENNReal.log_eq_top_iff] at hcon
    exact ENNReal.ofReal_ne_top hcon
  · intro hbot
    have hbot' : ENNReal.log (ENNReal.ofReal (q i)) = ⊥ := hbot
    rw [ENNReal.log_eq_bot_iff, ENNReal.ofReal_eq_zero] at hbot'
    exact le_antisymm hbot' (hq0 i)

/-- X7: on a finite outcome type, for probability distributions `p` (the belief) and `q` (the
report), the expected logarithmic score is `⊥` if and only if `0 < p i` and `q i = 0` for some
outcome `i`. -/
theorem expectedScore_logRule_eq_bot_iff (X : Type*) [Fintype X] (p q : X → ℝ)
    (hp : IsSimplex p) (hq : IsSimplex q) :
    expectedScore X (logRule X) p q = ⊥ ↔ ∃ i, 0 < p i ∧ q i = 0 := by
  rw [expectedScore_eq_bot_iff X (logRule X) p q hp]
  constructor
  · rintro ⟨i, hpos, hbot⟩
    exact ⟨i, hpos, (isRegular_logRule X q hq i).2 hbot⟩
  · rintro ⟨i, hpos, hzero⟩
    exact ⟨i, hpos, logRule_of_eq_zero X q i hzero⟩

/-- X7: on a finite outcome type, the logarithmic rule with scores in `EReal` is strictly
proper on the whole probability simplex. -/
theorem isStrictlyProper_logRule (X : Type*) [Fintype X] :
    IsStrictlyProper X (logRule X) := by
  classical
  have hS : IsRegular X (logRule X) := isRegular_logRule X
  refine ⟨?_, ?_⟩
  · intro p q hp hq
    by_cases hsupp : ∃ i, 0 < p i ∧ q i = 0
    · rw [(expectedScore_logRule_eq_bot_iff X p q hp hq).mpr hsupp]
      exact bot_le
    · have hsupp' : ∀ i, 0 < p i → q i ≠ 0 :=
        fun i hpos hzero => hsupp ⟨i, hpos, hzero⟩
      have hp0 : ∀ i, 0 ≤ p i := ((isSimplex_iff p).mp hp).1
      have hq0 : ∀ i, 0 ≤ q i := ((isSimplex_iff q).mp hq).1
      have hEq1 := ereal_logRule_expectedScore_eq_coe X p q hp0 hq0 hsupp'
      have hEq2 := ereal_logRule_expectedScore_eq_coe X p p hp0 hp0
        (fun i hpos => ne_of_gt hpos)
      rw [hEq1, hEq2, EReal.coe_le_coe_iff]
      exact ereal_log_gibbs_le X p q hp hq hsupp'
  · intro p q hp hq heq
    by_cases hsupp : ∃ i, 0 < p i ∧ q i = 0
    · exfalso
      rw [(expectedScore_logRule_eq_bot_iff X p q hp hq).mpr hsupp] at heq
      obtain ⟨r, hr⟩ := exists_expectedScore_self_eq_coe X (logRule X) hS p hp
      rw [hr] at heq
      exact EReal.coe_ne_bot r heq.symm
    · have hsupp' : ∀ i, 0 < p i → q i ≠ 0 :=
        fun i hpos hzero => hsupp ⟨i, hpos, hzero⟩
      have hp0 : ∀ i, 0 ≤ p i := ((isSimplex_iff p).mp hp).1
      have hq0 : ∀ i, 0 ≤ q i := ((isSimplex_iff q).mp hq).1
      have hEq1 := ereal_logRule_expectedScore_eq_coe X p q hp0 hq0 hsupp'
      have hEq2 := ereal_logRule_expectedScore_eq_coe X p p hp0 hp0
        (fun i hpos => ne_of_gt hpos)
      rw [hEq1, hEq2, EReal.coe_eq_coe_iff] at heq
      exact ereal_log_eq_of_gibbs_eq X p q hp hq hsupp' heq

end ERealScoringRule

end MathlibExt.GameTheory.ProperScoring
