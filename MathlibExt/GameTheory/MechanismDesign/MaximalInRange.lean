/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AffineMaximizer
public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Maximal-in-range mechanisms

A *maximal-in-range* (MIR) allocation rule fixes, before any report is read, a set `R` of
alternatives (its *range*) and, for every report profile, chooses an alternative of `R` that
maximizes the reported welfare among the alternatives of `R`. The range is a fixed `Set A`
and the rule takes values in the subtype `R`, so neither the range nor membership in it can
depend on any report.

Charging Groves payments with pivot terms that do not depend on an agent's own report makes
an MIR rule dominant-strategy incentive compatible. This is the affine-maximizer theorem
(Nisan 2007, §9.5.3, Definition 9.30 and Proposition 9.31) at unit weights and zero offsets;
the VCG theorem (Nisan 2007, Theorem 9.17) is the case where the range is every alternative.
The proof uses only that the alternative chosen after a deviation is in the same range `R`,
so the truthful choice has at least its welfare under the true valuations. It does not need
the deviation outcome to maximize anything under the true valuations.

The fixed range cannot be dropped. `IsMaximalInMenu` lets the set of alternatives (the
*menu*) depend on the reports. With a single agent and a menu that is a singleton chosen from
the agent's own report, the truthful report gets an outcome the agent values at `0`, while a
false report gets an outcome it values at `1`, both at Groves price `0`.

## Main results

* `IsMaximalInRange.welfare_le`: the outcome chosen at any other report profile has at most
  the true welfare of the truthful outcome.
* `IsMaximalInRange.grovesPayment_truthful`, `IsMaximalInRange.isIncentiveCompatible`:
  MIR with Groves payments is incentive compatible (`VCG.IsIncentiveCompatible`).
* `IsMaximalInRange.isDominantStrategyIncentiveCompatible`: the same as a direct mechanism with
  outcomes `A × (ι → ℝ)` and quasilinear utilities (`IsDominantStrategyIncentiveCompatible`).
* `isMaximalInRange_iff_maximizesScore`, `IsMaximalInRange.isAffineMaximizer`: MIR is affine
  maximization at unit weights and zero offsets.
* `rangeClarkePivot`, `rangeClarkePayment_nonneg`,
  `IsMaximalInRange.rangeClarke_utility_nonneg`: the Clarke pivot term over a finite range is
  `VCG.clarkePivot` for the valuations restricted to the range, so `VCG.clarkePivot_independent`,
  `VCG.clarkePayment_nonneg` and `VCG.clarke_utility_nonneg` give own-report independence,
  nonnegative payments and, for nonnegative valuations, nonnegative truthful utilities.
* `singletonMenuRule_isMaximalInMenu`, `singletonMenuRule_not_isIncentiveCompatible`,
  `singletonMenuRule_not_isMaximalInRange`: with report-dependent singleton menus, a rule
  can maximize welfare in every menu and still allow a profitable lie at Groves price `0`;
  no fixed range makes it MIR.

## References

* N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, §9.3.3, Definition 9.16 and Theorem 9.17 (the full range),
  and §9.5.3, pp. 227–228, Definition 9.30 and Proposition 9.31 (affine maximizers over a
  subrange).
* R. Lavi, "Computationally efficient approximation mechanisms", Chapter 12 of
  *Algorithmic Game Theory*, 2007, §12.3.1 (maximal-in-range mechanisms).
* S. Dughmi, "A truthful randomized mechanism for combinatorial public projects via convex
  optimization", *Proc. ACM EC* 2011, extended version arXiv:1103.0041, §2.2.
-/

namespace MathlibExt.GameTheory.MechanismDesign.MaximalInRange

open Finset

variable {ι A : Type*} [Fintype ι]

/-- **Maximal in range.** The rule `f` takes values in the fixed range `R`, and at every
report profile `v` its choice has at least the reported welfare of every alternative of `R`
(Lavi 2007, §12.3.1). -/
def IsMaximalInRange (R : Set A) (f : (ι → A → ℝ) → R) : Prop :=
  ∀ (v : ι → A → ℝ) (a : R), VCG.welfare v (a : A) ≤ VCG.welfare v (f v : A)

omit [Fintype ι] in
/-- The range of a rule into a fixed range is nonempty. -/
theorem range_nonempty {R : Set A} (f : (ι → A → ℝ) → R) : R.Nonempty :=
  ⟨f (fun _ _ ↦ 0), (f fun _ _ ↦ 0).2⟩

omit [Fintype ι] in
/-- A rule into a range of feasible alternatives always chooses a feasible alternative. -/
theorem mem_of_subset {R F : Set A} (hR : R ⊆ F) (f : (ι → A → ℝ) → R) (v : ι → A → ℝ) :
    (f v : A) ∈ F :=
  hR (f v).2

/-- **The deviation step.** For an MIR rule, the outcome chosen at any report profile `v'`
lies in the fixed range, so its welfare under the true profile `v` is at most that of the
outcome chosen at `v`. Nothing is assumed about how `f v'` compares under the true
valuations with other alternatives. -/
theorem IsMaximalInRange.welfare_le {R : Set A} {f : (ι → A → ℝ) → R}
    (hf : IsMaximalInRange R f) (v v' : ι → A → ℝ) :
    VCG.welfare v (f v' : A) ≤ VCG.welfare v (f v : A) :=
  hf v (f v')

/-- **MIR is affine maximization with unit weights and zero offsets.** -/
theorem isMaximalInRange_iff_maximizesScore {R : Set A} (f : (ι → A → ℝ) → R) :
    IsMaximalInRange R f ↔ AffineMaximizer.MaximizesScore f (fun _ ↦ 1) (fun _ ↦ 0) := by
  have hs : ∀ (v : ι → A → ℝ) (a : R),
      AffineMaximizer.affineScore (fun _ ↦ 1) (fun _ ↦ 0) v a = VCG.welfare v (a : A) := by
    intro v a
    have hv : AffineMaximizer.weightedProfile (fun _ : ι ↦ (1 : ℝ)) v = v := by
      funext j b
      exact one_mul (v j b)
    simp [AffineMaximizer.affineScore, hv]
  simp only [IsMaximalInRange, AffineMaximizer.MaximizesScore, hs]

/-- **MIR rules are affine maximizers** when there is at least one agent. -/
theorem IsMaximalInRange.isAffineMaximizer [Nonempty ι] {R : Set A} {f : (ι → A → ℝ) → R}
    (hf : IsMaximalInRange R f) : AffineMaximizer.IsAffineMaximizer f :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ zero_le_one, ⟨Classical.arbitrary ι, one_pos⟩,
    (isMaximalInRange_iff_maximizesScore f).1 hf⟩

variable [DecidableEq ι]

/-- **MIR Groves truthfulness, pointwise.** With an MIR rule and pivot terms independent of
the own report, agent `i` with true valuation `v i` does not gain by reporting `w`. -/
theorem IsMaximalInRange.grovesPayment_truthful {R : Set A} {f : (ι → A → ℝ) → R}
    (hf : IsMaximalInRange R f) {h : ι → (ι → A → ℝ) → ℝ} (hh : VCG.IndependentOfOwn h)
    (i : ι) (v : ι → A → ℝ) (w : A → ℝ) :
    v i (f (Function.update v i w) : A) -
        VCG.grovesPayment (fun u ↦ (f u : A)) h (Function.update v i w) i ≤
      v i (f v : A) - VCG.grovesPayment (fun u ↦ (f u : A)) h v i :=
  VCG.grovesPayment_truthful (f := fun u ↦ (f u : A)) hh i v w
    (hf.welfare_le v (Function.update v i w))

/-- **MIR with Groves payments is incentive compatible** (Nisan 2007, §9.5.3, Proposition 9.31,
at unit weights and zero offsets; Lavi 2007, §12.3.1). -/
theorem IsMaximalInRange.isIncentiveCompatible {R : Set A} {f : (ι → A → ℝ) → R}
    (hf : IsMaximalInRange R f) {h : ι → (ι → A → ℝ) → ℝ} (hh : VCG.IndependentOfOwn h) :
    VCG.IsIncentiveCompatible (fun u ↦ (f u : A)) (VCG.grovesPayment (fun u ↦ (f u : A)) h) :=
  fun i v w ↦ hf.grovesPayment_truthful hh i v w

/-- **Quasilinear utility.** Agent `i` with valuation `θ` values the outcome `(a, p)` at
`θ a - p i`. -/
def utility (i : ι) (θ : A → ℝ) (o : A × (ι → ℝ)) : ℝ := θ o.1 - o.2 i

/-- **Direct mechanism with payments.** The direct mechanism reporting valuations, with
alternative `f v` and payment vector `p v`. -/
def withPayments (f : (ι → A → ℝ) → A) (p : (ι → A → ℝ) → ι → ℝ) :
    (ι → A → ℝ) → A × (ι → ℝ) :=
  fun v ↦ (f v, p v)

omit [Fintype ι] in
/-- **The two incentive-compatibility predicates agree.** `VCG.IsIncentiveCompatible` is
dominant-strategy incentive compatibility of the direct mechanism with payments under
quasilinear utilities. -/
theorem isDominantStrategyIncentiveCompatible_withPayments_iff (f : (ι → A → ℝ) → A)
    (p : (ι → A → ℝ) → ι → ℝ) :
    IsDominantStrategyIncentiveCompatible (Θ := fun _ : ι ↦ A → ℝ) utility
        (withPayments f p) ↔ VCG.IsIncentiveCompatible f p :=
  Iff.rfl

/-- **MIR Groves mechanisms are dominant-strategy incentive compatible.** -/
theorem IsMaximalInRange.isDominantStrategyIncentiveCompatible {R : Set A}
    {f : (ι → A → ℝ) → R} (hf : IsMaximalInRange R f) {h : ι → (ι → A → ℝ) → ℝ}
    (hh : VCG.IndependentOfOwn h) :
    IsDominantStrategyIncentiveCompatible (Θ := fun _ : ι ↦ A → ℝ) utility
      (withPayments (fun u ↦ (f u : A)) (VCG.grovesPayment (fun u ↦ (f u : A)) h)) :=
  hf.isIncentiveCompatible hh

section RangeClarke

variable (R : Set A) [Fintype R] [Nonempty R]

omit [Fintype ι] [DecidableEq ι] [Fintype R] [Nonempty R] in
/-- **Valuations restricted to the range.** Each agent's valuation, as a function on `R`. -/
def restrictProfile (v : ι → A → ℝ) : ι → R → ℝ := fun j b ↦ v j (b : A)

omit [Fintype ι] [Fintype R] [Nonempty R] in
theorem restrictProfile_update (v : ι → A → ℝ) (i : ι) (w : A → ℝ) :
    restrictProfile R (Function.update v i w) =
      Function.update (restrictProfile R v) i fun b ↦ w (b : A) := by
  funext j b
  by_cases hj : j = i
  · subst hj
    simp [restrictProfile]
  · simp [restrictProfile, Function.update_of_ne hj]

/-- **Clarke pivot over the range.** `max_{b ∈ R} ∑_{j ≠ i} v j b`, the best welfare the other
agents could get within the fixed range: `VCG.clarkePivot` on the alternatives `R`, for the
restricted valuations. -/
noncomputable def rangeClarkePivot (i : ι) (v : ι → A → ℝ) : ℝ :=
  VCG.clarkePivot i (restrictProfile R v)

/-- The range Clarke pivot ignores the own report (`VCG.clarkePivot_independent`). -/
theorem rangeClarkePivot_independent : VCG.IndependentOfOwn (rangeClarkePivot (ι := ι) R) := by
  intro i v w
  simp only [rangeClarkePivot, restrictProfile_update]
  exact VCG.clarkePivot_independent i (restrictProfile R v) _

variable {R}

/-- **No positive transfers.** With range Clarke payments every agent pays a nonnegative
amount: `VCG.clarkePayment_nonneg` for the rule constantly equal to `f v`, at the restricted
valuations. -/
theorem rangeClarkePayment_nonneg (f : (ι → A → ℝ) → R) (v : ι → A → ℝ) (i : ι) :
    0 ≤ VCG.grovesPayment (fun u ↦ (f u : A)) (rangeClarkePivot R) v i :=
  VCG.clarkePayment_nonneg (fun _ ↦ f v) (restrictProfile R v) i

/-- **Individual rationality.** For an MIR rule with range Clarke payments and nonnegative
valuations, every truthful agent gets a nonnegative utility: `VCG.clarke_utility_nonneg` for the
rule constantly equal to `f v`, at the restricted valuations. -/
theorem IsMaximalInRange.rangeClarke_utility_nonneg {f : (ι → A → ℝ) → R}
    (hf : IsMaximalInRange R f) {v : ι → A → ℝ} (hv : ∀ i a, 0 ≤ v i a) (i : ι) :
    0 ≤ v i (f v : A) - VCG.grovesPayment (fun u ↦ (f u : A)) (rangeClarkePivot R) v i :=
  VCG.clarke_utility_nonneg (f := fun _ ↦ f v) (v := restrictProfile R v) (hf v)
    (fun j b ↦ hv j b) i

end RangeClarke

/-! ### Report-dependent menus -/

/-- **Maximal in its menu.** At every report profile `v`, the rule chooses from the menu
`M v` an alternative with the largest reported welfare in that menu. The menu may depend on
every report. -/
def IsMaximalInMenu (M : (ι → A → ℝ) → Set A) (f : (ι → A → ℝ) → A) : Prop :=
  ∀ v, f v ∈ M v ∧ ∀ a ∈ M v, VCG.welfare v a ≤ VCG.welfare v (f v)

omit [DecidableEq ι] in
/-- **A constant menu is a fixed range.** -/
theorem IsMaximalInMenu.isMaximalInRange {R : Set A} {f : (ι → A → ℝ) → A}
    (hf : IsMaximalInMenu (fun _ ↦ R) f) :
    IsMaximalInRange R (fun v ↦ ⟨f v, (hf v).1⟩) :=
  fun v a ↦ (hf v).2 a a.2

/-- **Report-dependent singleton menu.** One agent and two alternatives: if its report values
`true` above `0`, the menu is `{false}`, otherwise it is `{true}`. -/
noncomputable def singletonMenuRule (v : Unit → Bool → ℝ) : Bool :=
  if v () true ≤ 0 then true else false

/-- The singleton menu offered at report profile `v`. -/
noncomputable def singletonMenu (v : Unit → Bool → ℝ) : Set Bool := {singletonMenuRule v}

/-- The singleton-menu rule maximizes the reported welfare in every menu. -/
theorem singletonMenuRule_isMaximalInMenu : IsMaximalInMenu singletonMenu singletonMenuRule :=
  fun v ↦ ⟨rfl, fun a ha ↦ by rw [ha]⟩

/-- A true valuation with value `1` for `true` and `0` for `false`. -/
def highTrue (_ : Unit) (a : Bool) : ℝ := if a then 1 else 0

/-- With one agent the Groves payment with zero pivot terms is `0`. -/
theorem grovesPayment_unit_zero (f : (Unit → Bool → ℝ) → Bool) (v : Unit → Bool → ℝ) :
    VCG.grovesPayment f (fun _ _ ↦ 0) v () = 0 := by
  simp [VCG.grovesPayment, VCG.othersWelfare]

/-- Truthful reporting selects `false`, valued `0` by the agent. -/
theorem singletonMenuRule_truth : singletonMenuRule highTrue = false := by
  norm_num [singletonMenuRule, highTrue]

/-- Reporting the zero valuation selects `true`, valued `1` by the agent. -/
theorem singletonMenuRule_lie :
    singletonMenuRule (Function.update highTrue () fun _ ↦ 0) = true := by
  simp [singletonMenuRule]

/-- **A profitable lie at Groves price `0`.** In the singleton-menu rule with Groves payments
and zero pivot terms, the agent with true valuation `highTrue` gets utility `0` from the truth
and `1` from reporting the zero valuation. -/
theorem singletonMenuRule_profitable_lie :
    highTrue () (singletonMenuRule highTrue) -
        VCG.grovesPayment singletonMenuRule (fun _ _ ↦ 0) highTrue () = 0 ∧
      highTrue () (singletonMenuRule (Function.update highTrue () fun _ ↦ 0)) -
        VCG.grovesPayment singletonMenuRule (fun _ _ ↦ 0)
          (Function.update highTrue () fun _ ↦ 0) () = 1 := by
  rw [grovesPayment_unit_zero, grovesPayment_unit_zero, singletonMenuRule_truth,
    singletonMenuRule_lie]
  norm_num [highTrue]

/-- **Menu maximization does not give incentive compatibility.** The singleton-menu rule
maximizes welfare in every menu and its zero pivot terms ignore the own report, yet its
Groves mechanism is not incentive compatible. -/
theorem singletonMenuRule_not_isIncentiveCompatible :
    ¬ VCG.IsIncentiveCompatible singletonMenuRule
      (VCG.grovesPayment singletonMenuRule (fun _ _ ↦ 0)) := by
  intro hic
  have h := hic () highTrue fun _ ↦ 0
  have h2 := singletonMenuRule_profitable_lie
  linarith [h2.1, h2.2]

/-- **No fixed range makes the singleton-menu rule MIR.** -/
theorem singletonMenuRule_not_isMaximalInRange {R : Set Bool}
    (f : (Unit → Bool → ℝ) → R) (hfR : ∀ v, (f v : Bool) = singletonMenuRule v) :
    ¬ IsMaximalInRange R f := by
  intro hf
  have hic := hf.isIncentiveCompatible (h := fun _ _ ↦ 0) (fun _ _ _ ↦ rfl)
  have he : (fun u ↦ (f u : Bool)) = singletonMenuRule := funext hfR
  rw [he] at hic
  exact singletonMenuRule_not_isIncentiveCompatible hic

end MathlibExt.GameTheory.MechanismDesign.MaximalInRange
