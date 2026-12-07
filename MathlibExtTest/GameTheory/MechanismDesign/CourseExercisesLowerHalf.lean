/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesExact
meta import MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesExact
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Incentives, signed charges and exact arithmetic in finite mechanisms

The examples use the tables, deviations and constraints from weeks 2, 4, 5, 6 and 7:

* Week 2 independent problem: on the canonical three-type table of `CourseExercisesCompiler`
  (one agent, types with values `1, 2, 3`, outcomes `0` keep and `1` sell), the four cross
  inequalities that are not ties are strict.
* Exercise 4.1: a nonnegative split `(a, b)` of a charge is canonical exactly when `a b = 0`.
  The other nonnegative splits of the charge `2` are exactly `(2 + s, s)` with `s > 0`.
* Exercise 4.2: re-encoding keeps the outcome coordinates and canonicalizes each charge pair.
  Over a linearly ordered field, it fixes a nonnegative vector if and only if at least one part
  of each charge pair is zero.
* Week 4 independent problem: if the vector is nonnegative and its negative charge parts
  vanish, then its decoded charges are nonnegative.
* Exercise 5.4: every row of the two-buyer program with a zero coefficient vector has right-hand
  side `0`, and the `24` active rows are `4 + 4` normalization, `8` dominant-strategy deviation
  and `8` ex-post participation rows.
* Exercise 6.3, on the lesson instance (types `L = 1`, `H = 3`, `M = 2`, `π(M) = 0`, Bayesian
  and interim rows): with an empty row at `M` every row of the program holds except the lower
  normalization row at `M`; with `M ↦ δ_sell` at charge `0` the Bayesian row `H → M` has value
  `3/2`.
* Exercise 6.4, as a rule of the compiler's semantics over `ℝ` (outcome weights and signed
  charges): the rule that keeps at `L` and sells with probability `√2/4` at charge `3√2/4` at
  `H` (irrational entries) is a feasible dominant-strategy incentive compatible, ex-post
  individually rational rule with the high type's participation tight. Rounding every entry to
  the nearest hundredth gives the outcome weights `(0.65, 0.35)` (still a lottery) and the charge
  `1.06`; the high type's utility becomes `−1/100`, so ex-post participation fails, and the high
  type now gains by reporting `L`.
* Exercise 7.4, over the reals: every real lottery rule of the week-7 instance (any charges, with
  or without DSIC or IR) scores at most `1`, and the real rule `L ↦ B`, `H ↦ A` with charges `0`
  and `1` is feasible, scores `1` and is optimal among all real feasible rules (exact certificate).
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesLowerHalf

open Matrix MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
open MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesSemantics
open MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesExact
open MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesCompiler (auction dsicReq R2 C2)

/-! ### Week 2 independent problem: the strict inequalities -/

section WeekTwo

open MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesCompiler
  (ThreeTypes threeBuyer threeUtility)

/-- `threeUtility s j` is the canonical deviation utility of the compiler's `IsDSIC`: the agent
holds its true type `s` and the reported profile is the unilateral update of the true constant
profile to `j`. -/
theorem threeUtility_eq_deviation (s j : Fin 3) :
    threeUtility s j =
      utility threeBuyer CourseExercisesCompiler.threeQ CourseExercisesCompiler.threeT 0
        ((fun _ => s : Profile ThreeTypes) 0) (Function.update (fun _ => s) 0 j) := by
  rw [Function.update_eq_const_of_subsingleton]
  rfl

/-- **Week 2 independent problem.** Besides the ties `1 → 2` and `2 → 3`, the four other cross
inequalities of the three-type table (rows `(0, 0, −1/2)`, `(0, 1/2, 1/2)`, `(0, 1, 3/2)`) hold
strictly: `−1/2 < 0`, `0 < 1/2`, `0 < 3/2` and `1 < 3/2`. -/
theorem three_type_table_strict :
    threeUtility 0 2 < threeUtility 0 0 ∧ threeUtility 1 0 < threeUtility 1 1 ∧
      threeUtility 2 0 < threeUtility 2 2 ∧ threeUtility 2 1 < threeUtility 2 2 := by
  decide +kernel

/-- The values of the four strict comparisons. -/
theorem three_type_table_strict_values :
    threeUtility 0 2 = -1 / 2 ∧ threeUtility 0 0 = 0 ∧ threeUtility 1 0 = 0 ∧
      threeUtility 1 1 = 1 / 2 ∧ threeUtility 2 0 = 0 ∧ threeUtility 2 1 = 1 ∧
      threeUtility 2 2 = 3 / 2 := by
  decide +kernel

/-- Control: the two remaining cross inequalities are ties, so they are not strict. -/
theorem three_type_table_ties_not_strict :
    threeUtility 0 1 = threeUtility 0 0 ∧ threeUtility 1 2 = threeUtility 1 1 ∧
      ¬ threeUtility 0 1 < threeUtility 0 0 ∧ ¬ threeUtility 1 2 < threeUtility 1 1 := by
  decide +kernel

end WeekTwo

/-! ### Exercises 4.1 and 4.2: transfer splits -/

/-- **Exercise 4.1 (canonical split).** A nonnegative split `(a, b)` of a charge `t` has
`a * b = 0` exactly when it is the canonical split `(max t 0, max (-t) 0)`. -/
theorem split_mul_eq_zero_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b t : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a - b = t) :
    a * b = 0 ↔ a = max t 0 ∧ b = max (-t) 0 := by
  subst hab
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · subst h
      constructor
      · rw [max_eq_right (by linarith)]
      · rw [max_eq_left (by linarith)]; ring
    · subst h
      constructor
      · rw [max_eq_left (by linarith)]; ring
      · rw [max_eq_right (by linarith)]
  · rintro ⟨h1, h2⟩
    rcases le_total 0 (a - b) with h | h
    · rw [max_eq_right (by linarith : -(a - b) ≤ 0)] at h2
      rw [h2, mul_zero]
    · rw [max_eq_right h] at h1
      rw [h1, zero_mul]

/-- **Exercise 4.1 (noncanonical splits of `2`).** The nonnegative splits of the charge `2`
with both parts positive are exactly `(2 + s, s)` with `s > 0`. -/
theorem split_two_noncanonical {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a - b = 2) :
    a * b ≠ 0 ↔ ∃ s, 0 < s ∧ a = 2 + s ∧ b = s := by
  constructor
  · intro h
    refine ⟨b, lt_of_le_of_ne hb fun h0 => h (by rw [← h0, mul_zero]), by linarith, rfl⟩
  · rintro ⟨s, hs, rfl, rfl⟩
    exact mul_ne_zero (by linarith) hs.ne'

/-- **Exercise 4.2 (re-encoding).** For every vector, over any linearly ordered ring of
coordinates (for example `ℚ` or `ℝ`), re-encoding its decoded rule keeps every outcome
coordinate and replaces each charge pair by the canonical split of its difference. -/
theorem encode_decode_apply {ι : Type} {Θ : ι → Type} {O : Type} {K : Type*} [Ring K]
    [LinearOrder K] (x : Col Θ O → K) :
    (∀ p, encode (decodeQ x) (decodeT x) (.inl p) = x (.inl p)) ∧
      (∀ p, encode (decodeQ x) (decodeT x) (.inr (.inl p)) =
        max (x (.inr (.inl p)) - x (.inr (.inr p))) 0) ∧
      (∀ p, encode (decodeQ x) (decodeT x) (.inr (.inr p)) =
        max (-(x (.inr (.inl p)) - x (.inr (.inr p)))) 0) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **Exercise 4.2 (fixed points).** Over any linearly ordered field of coordinates (for example
`ℚ` or `ℝ`), a vector with nonnegative coordinates is the encoding of its decoded rule exactly
when every charge pair has a zero part. -/
theorem encode_decode_eq_iff {ι : Type} {Θ : ι → Type} {O : Type} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (x : Col Θ O → K) (hx : ∀ c, 0 ≤ x c) :
    encode (decodeQ x) (decodeT x) = x ↔ ∀ p, x (.inr (.inl p)) * x (.inr (.inr p)) = 0 := by
  constructor
  · intro h p
    have h1 := congrFun h (.inr (.inl p))
    have h2 := congrFun h (.inr (.inr p))
    exact (split_mul_eq_zero_iff (hx _) (hx _) rfl).mpr ⟨h1.symm, h2.symm⟩
  · intro h
    funext c
    rcases c with p | p | p
    · rfl
    · exact ((split_mul_eq_zero_iff (hx _) (hx _) rfl).mp (h p)).1.symm
    · exact ((split_mul_eq_zero_iff (hx _) (hx _) rfl).mp (h p)).2.symm

/-- **Week 4 independent problem (program side).** Over any ordered ring of coordinates (for
example `ℚ` or `ℝ`), if a vector with nonnegative coordinates has `t⁻ = 0` at `(r, i)`, its
decoded charge there is `t⁺ ≥ 0`. -/
theorem decodeT_nonneg_of_neg_part_eq_zero {ι : Type} {Θ : ι → Type} {O : Type} {K : Type*}
    [Ring K] [PartialOrder K] (x : Col Θ O → K) (hx : ∀ c, 0 ≤ x c) (r : Profile Θ) (i : ι)
    (h : x (.inr (.inr (r, i))) = 0) : 0 ≤ decodeT x r i := by
  simp only [decodeT, h, sub_zero]
  exact hx _

/-! ### Exercise 5.4: zero rows and the family count -/

/-- The family of a row of the compiled program: `0` upper normalization, `1` lower
normalization, `2` forbidden outcome, `3` dominant-strategy deviation, `4` ex-post
participation, `5` Bayesian deviation, `6` interim participation. -/
def family : R2 → Fin 7
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr (.inl _)))) => 4
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 5
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => 6

/-- **Exercise 5.4 (zero rows).** In the two-buyer program for DSIC and ex-post IR, every row
whose coefficient vector is zero has right-hand side `0`, so it constrains nothing. -/
theorem ex5_4_zero_rows :
    ∀ j : R2, (∀ c : C2, rowCoeff dsicReq auction j c = 0) → rhs dsicReq auction j = 0 := by
  decide +kernel

/-- **Exercise 5.4 (family count).** The active rows are `4` upper and `4` lower normalization
rows, `8` dominant-strategy deviation rows and `8` ex-post participation rows; no forbidden,
Bayesian or interim row is active. -/
theorem ex5_4_family_counts :
    (fun k : Fin 7 => (Finset.univ.filter fun j : R2 =>
      family j = k ∧ ∃ c : C2, rowCoeff dsicReq auction j c ≠ 0).card) =
      ![4, 4, 0, 8, 8, 0, 0] := by
  funext k
  revert k
  decide +kernel

/-! ### Exercise 6.3: the lesson instance with a null type -/

/-- The Bayesian program: Bayesian deviation and interim participation rows. -/
def bayesInterim : Requirements := ⟨false, false, true, true⟩

/-- The report profiles `L`, `H` and `M` of the three-type buyer (`M` has prior `0`). -/
def pL : Profile T3 := fun _ => 0
def pH : Profile T3 := fun _ => 1
def pM : Profile T3 := fun _ => 2

/-- The rows of Exercise 3.5 at `L` (`δ_keep`, charge `0`) and `H` (`δ_sell`, charge `3`), with
the row at `M` empty: both outcome weights and both charge parts are `0`. -/
def emptyM : Col T3 (Fin 2) → ℚ
  | .inl (r, o) => if r 0 = 2 then 0 else threeQ r o
  | .inr (.inl (r, _)) => if r 0 = 1 then 3 else 0
  | .inr (.inr _) => 0

/-- The rows of Exercise 3.5, with `M ↦ δ_sell` at charge `0`. -/
def sellM : Col T3 (Fin 2) → ℚ := encode threeQ threeT

/-- The lower normalization row at `M`. -/
def lowerAtM : Row T3 (Fin 2) := .inr (.inl pM)

/-- Whether a row is the lower normalization row at `M`. -/
def isLowerAtM : Row T3 (Fin 2) → Bool
  | .inr (.inl r) => decide (r 0 = 2)
  | _ => false

theorem isLowerAtM_iff (j : Row T3 (Fin 2)) : isLowerAtM j = true ↔ j = lowerAtM := by
  rcases j with r | r | j
  · simp [isLowerAtM, lowerAtM]
  · constructor
    · intro h
      have h2 : r 0 = 2 := by simpa [isLowerAtM] using h
      simp only [lowerAtM, Sum.inr.injEq, Sum.inl.injEq]
      funext i
      rw [Fin.fin_one_eq_zero i, h2]; rfl
    · intro h
      simp only [lowerAtM, Sum.inr.injEq, Sum.inl.injEq] at h
      subst h; rfl
  · simp [isLowerAtM, lowerAtM]

/-- **Exercise 6.3 (dropping normalization at `M`).** In the Bayesian program for the lesson
instance, the vector with an empty row at `M` is nonnegative and satisfies every row except the
lower normalization row at `M`, which it violates; its decoded row at `M` has mass `0`, so it is
not a lottery. Dropping the normalization rows at `M` would therefore accept it. -/
theorem ex6_3_empty_row :
    threeI.prior pM = 0 ∧ (∀ c, 0 ≤ emptyM c) ∧
      (∀ j, j ≠ lowerAtM → (matrix bayesInterim threeI *ᵥ emptyM) j ≤ rhs bayesInterim threeI j) ∧
      ¬ (matrix bayesInterim threeI *ᵥ emptyM) lowerAtM ≤ rhs bayesInterim threeI lowerAtM ∧
      ∑ o, decodeQ emptyM pM o = 0 ∧ ¬ IsLPFeasible bayesInterim threeI emptyM := by
  have hrows : ∀ j, isLowerAtM j = false →
      (matrix bayesInterim threeI *ᵥ emptyM) j ≤ rhs bayesInterim threeI j := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, fun j hj => hrows j ?_, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  cases h : isLowerAtM j
  · rfl
  · exact absurd ((isLowerAtM_iff j).mp h) hj

/-- The Bayesian deviation row `H → M`. -/
def rowHtoM : Row T3 (Fin 2) := .inr (.inr (.inr (.inr (.inr (.inl ⟨0, 1, 2⟩)))))

/-- **Exercise 6.3 (restored rows).** With normalization restored and `M ↦ δ_sell` at charge
`0`, every normalization row holds, the Bayesian row `H → M` has value `3/2 > 0`, and the vector
is rejected. -/
theorem ex6_3_sell_row :
    (∀ r, (matrix bayesInterim threeI *ᵥ sellM) (.inl r) ≤ rhs bayesInterim threeI (.inl r) ∧
      (matrix bayesInterim threeI *ᵥ sellM) (.inr (.inl r)) ≤
        rhs bayesInterim threeI (.inr (.inl r))) ∧
      (matrix bayesInterim threeI *ᵥ sellM) rowHtoM = 3 / 2 ∧
      rhs bayesInterim threeI rowHtoM = 0 ∧ ¬ IsLPFeasible bayesInterim threeI sellM := by
  decide +kernel

/-! ### Exercise 6.4: rounding an irrational mechanism -/

section Rounding

/-- The one-buyer instance with values `1` (type `0`) and `3` (type `1`) over `ℝ`. -/
noncomputable abbrev buyerR : Instance (Fin 1) T1 (Fin 2) ℝ := revenueI.map (Rat.castHom ℝ)

/-- Keep at `L`; at `H` sell with probability `√2/4 ≈ 0.35355` and keep otherwise. -/
noncomputable def irrationalQ (r : Profile T1) (o : Fin 2) : ℝ :=
  if r 0 = 0 then (if o = 0 then 1 else 0) else (if o = 1 then √2 / 4 else 1 - √2 / 4)

/-- Charge `0` at `L` and `3√2/4 ≈ 1.06066` at `H`. -/
noncomputable def irrationalT (r : Profile T1) (_ : Fin 1) : ℝ :=
  if r 0 = 0 then 0 else 3 * √2 / 4

/-- Ordinary rounding to the nearest hundredth (halves rounded up): `⌊100 y + 1/2⌋ / 100`. -/
noncomputable def roundCent (y : ℝ) : ℝ := (⌊100 * y + 1 / 2⌋ : ℝ) / 100

/-- Every outcome weight rounded to the nearest hundredth. -/
noncomputable def roundedQ (r : Profile T1) (o : Fin 2) : ℝ := roundCent (irrationalQ r o)

/-- Every charge rounded to the nearest hundredth. -/
noncomputable def roundedT (r : Profile T1) (i : Fin 1) : ℝ := roundCent (irrationalT r i)

theorem profile_T1_eq (r : Profile T1) : r = fun _ => r 0 := by
  funext i
  rw [Fin.fin_one_eq_zero i]

theorem update_T1 (r : Profile T1) (i : Fin 1) (θ : Fin 2) :
    Function.update r i θ = fun _ => θ :=
  Function.update_eq_const_of_subsingleton i θ r

/-- The buyer's utility is value of a sale times the sale weight, minus the charge. -/
theorem utility_buyerR (Q : Profile T1 → Fin 2 → ℝ) (t : Profile T1 → Fin 1 → ℝ) (θ : Fin 2)
    (r : Profile T1) :
    utility buyerR Q t 0 θ r = (if θ = 0 then 1 else 3) * Q r 1 - t r 0 := by
  simp [utility, Fin.sum_univ_two, revenueI, buyer, saleValue]
  split_ifs <;> norm_num

theorem sqrt_two_bounds : (141421 / 100000 : ℝ) < √2 ∧ √2 < 141422 / 100000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem roundCent_zero : roundCent 0 = 0 := by
  simp [roundCent, Int.floor_eq_iff]; norm_num

theorem roundCent_one : roundCent 1 = 1 := by
  have : ⌊(100 : ℝ) * 1 + 1 / 2⌋ = 100 := by rw [Int.floor_eq_iff]; norm_num
  rw [roundCent, this]; norm_num

/-- `100 · √2/4 ∈ (35.355, 35.356)`, so `⌊100 · √2/4 + 1/2⌋ = 35`. -/
theorem roundCent_alloc :
    (35355 / 1000 : ℝ) < 100 * (√2 / 4) ∧ 100 * (√2 / 4) < 35356 / 1000 ∧
      ⌊100 * (√2 / 4) + 1 / 2⌋ = 35 ∧ roundCent (√2 / 4) = 35 / 100 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  have h1 : (35355 / 1000 : ℝ) < 100 * (√2 / 4) := by linarith
  have h2 : 100 * (√2 / 4) < (35356 / 1000 : ℝ) := by linarith
  have hf : ⌊100 * (√2 / 4) + 1 / 2⌋ = 35 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  exact ⟨h1, h2, hf, by rw [roundCent, hf]; norm_num⟩

/-- `100 · (1 − √2/4) ∈ (64.644, 64.645)`, so `⌊100 · (1 − √2/4) + 1/2⌋ = 65`. -/
theorem roundCent_keep : roundCent (1 - √2 / 4) = 65 / 100 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  have hf : ⌊100 * (1 - √2 / 4) + 1 / 2⌋ = 65 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [roundCent, hf]; norm_num

/-- `100 · 3√2/4 ∈ (106.065, 106.067)`, so `⌊100 · 3√2/4 + 1/2⌋ = 106`. -/
theorem roundCent_charge :
    (106065 / 1000 : ℝ) < 100 * (3 * √2 / 4) ∧ 100 * (3 * √2 / 4) < 106067 / 1000 ∧
      ⌊100 * (3 * √2 / 4) + 1 / 2⌋ = 106 ∧ roundCent (3 * √2 / 4) = 106 / 100 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  have h1 : (106065 / 1000 : ℝ) < 100 * (3 * √2 / 4) := by linarith
  have h2 : 100 * (3 * √2 / 4) < (106067 / 1000 : ℝ) := by linarith
  have hf : ⌊100 * (3 * √2 / 4) + 1 / 2⌋ = 106 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  exact ⟨h1, h2, hf, by rw [roundCent, hf]; norm_num⟩

/-- The rounded rule: keep at `L`; outcome weights `(0.65, 0.35)` at `H`; charges `0` and
`1.06`. -/
theorem rounded_eq :
    roundedQ = (fun r o => if r 0 = 0 then (if o = 0 then 1 else 0)
      else (if o = 1 then 35 / 100 else 65 / 100)) ∧
    roundedT = fun r _ => if r 0 = 0 then 0 else 106 / 100 := by
  constructor
  · funext r o
    unfold roundedQ irrationalQ
    split_ifs <;>
      simp [roundCent_zero, roundCent_one, roundCent_alloc.2.2.2, roundCent_keep]
  · funext r i
    unfold roundedT irrationalT
    split_ifs <;> simp [roundCent_zero, roundCent_charge.2.2.2]

/-- **Exercise 6.4.** Before rounding, the rule `irrationalQ`, `irrationalT` has irrational
entries `√2/4` and `3√2/4`, outcome weights in `[0, 1]`, and is a feasible rule of the compiler's
semantics with dominant-strategy incentive compatibility and ex-post individual rationality; the
high type's participation is tight (`3 · √2/4 − 3√2/4 = 0`). After ordinary rounding of every
entry to the nearest hundredth, the outcome weights `(0.65, 0.35)` still lie in `[0, 1]` and sum
to one, the charge is `1.06`, and the high type's truthful utility is `3 · 0.35 − 1.06 = −1/100`:
the rounded rule violates ex-post individual rationality, and the high type also gains by
reporting `L` (utility `0`), so it is not dominant-strategy incentive compatible either. A
completeness proof that first rounds a real rule can therefore leave the feasible set. -/
theorem ex6_4 :
    Irrational (√2 / 4) ∧ Irrational (3 * √2 / 4) ∧
      (∀ r o, 0 ≤ irrationalQ r o ∧ irrationalQ r o ≤ 1) ∧
      IsFeasibleRule dsicIR buyerR irrationalQ irrationalT ∧
      utility buyerR irrationalQ irrationalT 0 1 rH = 0 ∧
      (∀ r o, 0 ≤ roundedQ r o ∧ roundedQ r o ≤ 1) ∧ (∀ r, ∑ o, roundedQ r o = 1) ∧
      roundedQ rH 1 = 35 / 100 ∧ roundedT rH 0 = 106 / 100 ∧
      utility buyerR roundedQ roundedT 0 1 rH = -1 / 100 ∧
      utility buyerR roundedQ roundedT 0 1 (Function.update rH 0 0) = 0 ∧
      ¬ IsExPostIR buyerR roundedQ roundedT ∧ ¬ IsDSIC buyerR roundedQ roundedT ∧
      ¬ IsFeasibleRule dsicIR buyerR roundedQ roundedT := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_bounds
  obtain ⟨hQ, hT⟩ := rounded_eq
  have i1 : Irrational (√2 / 4) := by
    have : √2 / 4 = ((1 / 4 : ℚ) : ℝ) * √2 := by push_cast; ring
    rw [this]; exact irrational_sqrt_two.ratCast_mul (by norm_num)
  have i3 : Irrational (3 * √2 / 4) := by
    have : 3 * √2 / 4 = ((3 / 4 : ℚ) : ℝ) * √2 := by push_cast; ring
    rw [this]; exact irrational_sqrt_two.ratCast_mul (by norm_num)
  have hmass : ∀ r o, 0 ≤ irrationalQ r o ∧ irrationalQ r o ≤ 1 := by
    intro r o
    unfold irrationalQ
    split_ifs <;> constructor <;> linarith
  have htight : utility buyerR irrationalQ irrationalT 0 1 rH = 0 := by
    simp [utility_buyerR, irrationalQ, irrationalT, rH]; ring
  have hround : utility buyerR roundedQ roundedT 0 1 rH = -1 / 100 := by
    rw [utility_buyerR, hQ, hT]; simp [rH]; norm_num
  have hdev : utility buyerR roundedQ roundedT 0 1 (Function.update rH 0 0) = 0 := by
    rw [utility_buyerR, hQ, hT, update_T1]; simp
  have hnotIR : ¬ IsExPostIR buyerR roundedQ roundedT := fun h => by
    have := h 0 rH
    simp only [show rH 0 = 1 from rfl] at this
    rw [hround] at this
    simp [revenueI, buyer] at this
    norm_num at this
  have hnotDSIC : ¬ IsDSIC buyerR roundedQ roundedT := fun h => by
    have := h 0 rH 0
    simp only [show rH 0 = 1 from rfl] at this
    rw [hround, hdev] at this
    norm_num at this
  refine ⟨i1, i3, hmass, ⟨fun r o => (hmass r o).1, fun r => ?_, fun r o h => ?_, fun _ => ?_,
    fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, htight,
    fun r o => ?_, fun r => ?_, by rw [hQ]; simp [rH], by rw [hT]; simp [rH], hround, hdev,
    hnotIR, hnotDSIC, fun h => hnotIR (h.exPostIR rfl)⟩
  · simp only [Fin.sum_univ_two, irrationalQ]
    split_ifs <;> simp_all
  · simp [revenueI, buyer] at h
  · intro i r θ'
    rw [Fin.fin_one_eq_zero i, update_T1, profile_T1_eq r]
    generalize r 0 = a
    fin_cases a <;> fin_cases θ' <;>
      simp [utility_buyerR, irrationalQ, irrationalT] <;> linarith
  · intro i r
    rw [Fin.fin_one_eq_zero i, profile_T1_eq r]
    generalize r 0 = a
    fin_cases a <;> simp [utility_buyerR, irrationalQ, irrationalT, revenueI, buyer]
    linarith
  · rw [hQ]
    dsimp only
    split_ifs <;> norm_num
  · rw [hQ]
    simp only [Fin.sum_univ_two]
    split_ifs <;> simp_all
    norm_num

end Rounding

/-! ### Exercise 7.4: the week-7 optimum with charges, over the reals -/

theorem univ_profile_T1 : (Finset.univ : Finset (Profile T1)) = {rL, rH} := by decide

/-- The week-7 instance over a linearly ordered field (for example `ℝ`). -/
abbrev gapK (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Instance (Fin 1) T1 (Fin 3) K :=
  gapI.map (Rat.castHom K)

/-- **Exercise 7.4 (upper bound).** Over any linearly ordered field, in particular over `ℝ`,
every rule of the week-7 instance with nonnegative outcome weights summing to one at each
report, with arbitrary charges and with no incentive or participation requirement, has score
at most `1`. -/
theorem ex7_4_score_le_one {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Q : Profile T1 → Fin 3 → K) (t : Profile T1 → Fin 1 → K)
    (hQ : ∀ r o, 0 ≤ Q r o) (hs : ∀ r, ∑ o, Q r o = 1) : objective (gapK K) Q t ≤ 1 := by
  have hLH : rL ≠ rH := by decide
  have h1 := hs rL
  have h2 := hs rH
  simp only [Fin.sum_univ_three] at h1 h2
  have := hQ rL 0; have := hQ rL 2; have := hQ rH 1; have := hQ rH 2
  simp only [objective, univ_profile_T1, Finset.sum_pair hLH, Fin.sum_univ_three,
    Finset.univ_unique, Finset.sum_singleton, Instance.map_outcomeWeight,
    Instance.map_chargeWeight, gapI]
  simp [rL, rH]
  norm_num
  linarith

/-! The attainer, certified among all real feasible rules by the general compiler and checker. -/

def eRgap : Row T1 (Fin 3) ≃ Fin (FinEnum.card (Row T1 (Fin 3))) := FinEnum.equiv
def eCgap : Col T1 (Fin 3) ≃ Fin (FinEnum.card (Col T1 (Fin 3))) := FinEnum.equiv

/-- The deterministic rule `L ↦ B`, `H ↦ A` with charges `t_L = 0`, `t_H = 1`, as a checker
vector. -/
def xGap : Fin (FinEnum.card (Col T1 (Fin 3))) → ℚ := encode detQ (chargeT 0 1) ∘ eCgap.symm

/-- Dual certificate: weight `1/2` on the upper normalization row of each report. -/
def yGapRow : Row T1 (Fin 3) → ℚ
  | .inl _ => 1 / 2
  | _ => 0

def yGap : Fin (FinEnum.card (Row T1 (Fin 3))) → ℚ := yGapRow ∘ eRgap.symm

/-- The certificate is accepted at gap `0` for dominant-strategy incentive compatibility and
ex-post participation. -/
theorem gap_certificate_accepted :
    MathlibExt.Analysis.Convex.RationalLPCertificate.checksLPGap _ _
      (finMatrix dsicIR gapI eRgap eCgap) (finRhs dsicIR gapI eRgap) (finObjective gapI eCgap)
      xGap yGap 0 = true := by
  decide +kernel

theorem realPoint_gap_Q : decodeQ (realPoint eCgap xGap) = fun r o => (detQ r o : ℝ) := by
  funext r o
  simp [decodeQ, realPoint, xGap, encode]

theorem realPoint_gap_T : decodeT (realPoint eCgap xGap) = fun r i => (chargeT 0 1 r i : ℝ) := by
  funext r i
  simp only [decodeT, realPoint, xGap, Function.comp_apply, Equiv.symm_apply_apply, encode]
  push_cast
  exact max_zero_sub_max_neg_zero_eq_self _

/-- **Exercise 7.4 (attainer, over the reals).** The real rule `L ↦ B`, `H ↦ A` with charges
`t_L = 0`, `t_H = 1` is feasible (a lottery at every report, dominant-strategy incentive
compatible and ex-post individually rational), has score `1`, and maximizes the score among all
real feasible rules (real lotteries and signed real charges). With `ex7_4_score_le_one`, `1` is
also the largest score of any real lottery rule with arbitrary charges, whether or not it
satisfies DSIC or IR. That bound needs lottery rows: `objective` also accepts raw outcome weights,
and doubling `detQ` gives score `2`. -/
theorem ex7_4_real_attainer :
    IsOptimalRule dsicIR (gapK ℝ) (fun r o => (detQ r o : ℝ)) (fun r i => (chargeT 0 1 r i : ℝ)) ∧
      objective (gapK ℝ) (fun r o => (detQ r o : ℝ)) (fun r i => (chargeT 0 1 r i : ℝ)) = 1 := by
  obtain ⟨hopt, -⟩ := optimalRule_of_checks_zero _ _ _ _ _ _ gap_certificate_accepted
  obtain ⟨-, hobj⟩ := primal_of_checks _ _ _ _ _ _ 0 gap_certificate_accepted
  rw [realPoint_gap_Q, realPoint_gap_T] at hopt hobj
  refine ⟨hopt, ?_⟩
  rw [hobj]
  have : finObjective gapI eCgap ⬝ᵥ xGap = 1 := by decide +kernel
  rw [this]
  norm_num

/-! ### Exercises 4.3 and 7.4: every charge pair that makes the gap rule truthful -/

/-- Charges `t_L` at the low report and `t_H` at the high report, over a field `K`. -/
def chargeK {K : Type} (tL tH : K) (r : Profile T1) (_ : Fin 1) : K := if r 0 = 0 then tL else tH

/-- **Exercises 4.3 and 7.4 (all charges).** Over any linearly ordered field, in particular over
`ℝ`, the deterministic rule `L ↦ B`, `H ↦ A` of the week-7 instance with charges `t_L`, `t_H` is
dominant-strategy incentive compatible if and only if `1 ≤ t_H - t_L ≤ 2`: the low type's row
`2 - t_L ≥ 3 - t_H` is the lower bound and the high type's row `3 - t_H ≥ 1 - t_L` is the upper
bound. Its score is `1` whatever the charges. -/
theorem ex4_3_dsic_iff {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (tL tH : K) :
    (IsDSIC (gapK K) (fun r o => (detQ r o : K)) (chargeK tL tH) ↔
        1 ≤ tH - tL ∧ tH - tL ≤ 2) ∧
      (utility (gapK K) (fun r o => (detQ r o : K)) (chargeK tL tH) 0 0 rH ≤
          utility (gapK K) (fun r o => (detQ r o : K)) (chargeK tL tH) 0 0 rL ↔
        1 ≤ tH - tL) ∧
      (utility (gapK K) (fun r o => (detQ r o : K)) (chargeK tL tH) 0 1 rL ≤
          utility (gapK K) (fun r o => (detQ r o : K)) (chargeK tL tH) 0 1 rH ↔
        tH - tL ≤ 2) ∧
      objective (gapK K) (fun r o => (detQ r o : K)) (chargeK tL tH) = 1 := by
  have hL : utility (gapK K) (fun r o => (detQ r o : K)) (chargeK tL tH) 0 0 rL = 2 - tL := by
    simp [utility, Fin.sum_univ_three, gapI, gapValue, detQ, chargeK, rL]
  have hLH : utility (gapK K) (fun r o => (detQ r o : K)) (chargeK tL tH) 0 0 rH = 3 - tH := by
    simp [utility, Fin.sum_univ_three, gapI, gapValue, detQ, chargeK, rH]
  have hH : utility (gapK K) (fun r o => (detQ r o : K)) (chargeK tL tH) 0 1 rH = 3 - tH := by
    simp [utility, Fin.sum_univ_three, gapI, gapValue, detQ, chargeK, rH]
  have hHL : utility (gapK K) (fun r o => (detQ r o : K)) (chargeK tL tH) 0 1 rL = 1 - tL := by
    simp [utility, Fin.sum_univ_three, gapI, gapValue, detQ, chargeK, rL]
  have hrowL : (3 - tH ≤ 2 - tL ↔ 1 ≤ tH - tL) := by constructor <;> intro h <;> linarith
  have hrowH : (1 - tL ≤ 3 - tH ↔ tH - tL ≤ 2) := by constructor <;> intro h <;> linarith
  have hprof (r : Profile T1) : r = rL ∨ r = rH := by
    have h : r = fun _ => r 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rcases Fin.exists_fin_two.mp ⟨r 0, rfl⟩ with h0 | h0 <;>
      [left; right] <;> rw [h, h0] <;> rfl
  have hupd (r : Profile T1) (θ : Fin 2) : Function.update r 0 θ = fun _ => θ :=
    Function.update_eq_const_of_subsingleton 0 θ r
  refine ⟨⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩, by rw [hLH, hL, hrowL], by rw [hHL, hH, hrowH], ?_⟩
  · have a := h 0 rL 1
    have b := h 0 rH 0
    rw [hupd] at a b
    change utility _ _ _ 0 0 rH ≤ utility _ _ _ 0 0 rL at a
    change utility _ _ _ 0 1 rL ≤ utility _ _ _ 0 1 rH at b
    rw [hLH, hL] at a
    rw [hHL, hH] at b
    exact ⟨hrowL.1 a, hrowH.1 b⟩
  · intro i r θ
    rw [Subsingleton.elim i 0, hupd]
    rcases hprof r with rfl | rfl <;> fin_cases θ
    · exact le_refl _
    · change utility _ _ _ 0 0 rH ≤ utility _ _ _ 0 0 rL
      rw [hLH, hL]; linarith
    · change utility _ _ _ 0 1 rL ≤ utility _ _ _ 0 1 rH
      rw [hHL, hH]; linarith
    · exact le_refl _
  · simp only [objective, univ_profile_T1, Finset.sum_pair (show rL ≠ rH by decide),
      Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton, Instance.map_outcomeWeight,
      Instance.map_chargeWeight, gapI]
    simp [rL, rH, detQ]
    norm_num

/-! ### Exercise 7.4: raw weights are not lotteries -/

/-- **Exercise 7.4 (raw weights).** Over any linearly ordered field, giving the two rewarded
entries raw weight `2` (twice the gap rule `L ↦ B`, `H ↦ A`, any charges) gives score `2`. Those
weights are nonnegative but each report's weights sum to `2`, so the rows are not lotteries and
the bound `ex7_4_score_le_one` does not apply; the compiled program also rejects the doubled table
with charges `0` and `1` at its normalization rows. -/
theorem ex7_4_raw_weights {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t : Profile T1 → Fin 1 → K) :
    objective (gapK K) (fun r o => 2 * (detQ r o : K)) t = 2 ∧
      (∀ r o, (0 : K) ≤ 2 * (detQ r o : K)) ∧ (∀ r, ∑ o, 2 * (detQ r o : K) = 2) ∧
      ¬ (∀ r, ∑ o, 2 * (detQ r o : K) = 1) ∧
      ¬ IsLPFeasible noReq gapI (encode (fun r o => 2 * detQ r o) (chargeT 0 1)) ∧
      (matrix noReq gapI *ᵥ encode (fun r o => 2 * detQ r o) (chargeT 0 1)) (.inl rL) = 2 := by
  have hsum (r : Profile T1) : ∑ o, 2 * (detQ r o : K) = 2 := by
    rcases Fin.exists_fin_two.mp ⟨r 0, rfl⟩ with h0 | h0 <;>
      simp [Fin.sum_univ_three, detQ, h0]
  refine ⟨?_, fun r o => ?_, hsum, fun h => ?_, by decide +kernel, by decide +kernel⟩
  · simp only [objective, univ_profile_T1, Finset.sum_pair (show rL ≠ rH by decide),
      Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton, Instance.map_outcomeWeight,
      Instance.map_chargeWeight, gapI]
    simp [rL, rH, detQ]
    norm_num
  · unfold detQ
    split_ifs <;> norm_num
  · have := (hsum rL).symm.trans (h rL)
    norm_num at this

end MathlibExtTest.GameTheory.MechanismDesign.CourseExercisesLowerHalf
