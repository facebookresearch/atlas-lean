/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
public import MathlibExt.GameTheory.MechanismDesign.VCG

@[expose] public section

/-! # The taxation principle

A direct quasilinear mechanism is truthful exactly when every agent, with the other reports
fixed, faces prices depending only on the outcome and obtains an outcome maximizing their
value minus its price among the outcomes that they can obtain. Prices outside this range are
irrelevant. The report types may differ by agent; valuation domains are obtained by taking
`V i` to be a subtype of `A → ℝ` and `value i` to be its coercion.

N. Nisan, “Introduction to mechanism design (for computer scientists)”, *Algorithmic Game
Theory*, Cambridge University Press, 2007, Definition 9.15 (p. 218) gives the dominant-strategy
condition, and §9.5.1, Proposition 9.27 (p. 226) gives the characterization and its proof.
For the outcome-price direction specialized to combinatorial auctions and its menu reading,
see also S. Dobzinski, “Computational Efficiency Requires Simple Taxation”,
arXiv:1604.01971v1, Appendix A.3, Proposition A.3 and the discussion that follows (p. 15).
The proof here makes no finiteness or nonemptiness assumption on report types or outcomes.
-/

namespace MathlibExt.GameTheory.MechanismDesign.Taxation

variable {ι A : Type*} {V : ι → Type*}

/-- The reports of the agents other than `i`. -/
abbrev OtherReports (V : ι → Type*) (i : ι) := (j : ι) → j ≠ i → V j

/-- Private values minus the agent's payment, where outcomes include the payment vector. -/
def quasilinearUtility (value : ∀ i, V i → A → ℝ) (i : ι) (v : V i)
    (outcome : A × (ι → ℝ)) : ℝ :=
  value i v outcome.1 - outcome.2 i

variable [DecidableEq ι]

/-- Restore agent `i`'s report to a profile of the other reports. -/
def reportProfile {i : ι} (others : OtherReports V i) (v : V i) : ∀ j, V j :=
  fun j ↦ if h : j = i then h.symm ▸ v else others j h

@[simp] theorem reportProfile_self {i : ι} (others : OtherReports V i) (v : V i) :
    reportProfile others v i = v := by
  simp [reportProfile]

@[simp] theorem update_reportProfile {i : ι} (others : OtherReports V i) (v w : V i) :
    Function.update (reportProfile others v) i w = reportProfile others w := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [reportProfile, h]

/-- Restoring a report after projecting off that agent's coordinate is a unilateral update. -/
theorem reportProfile_eq_update (b : ∀ j, V j) (i : ι) (w : V i) :
    reportProfile (fun j _ ↦ b j : OtherReports V i) w = Function.update b i w := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [reportProfile, h]

/-- The taxation condition: fixing the other reports, each realized payment is the price of
its outcome, and the chosen outcome is a utility maximizer among attainable outcomes. -/
def HasTaxationMenus (value : ∀ i, V i → A → ℝ) (f : (∀ j, V j) → A)
    (p : (∀ j, V j) → ι → ℝ) : Prop :=
  ∀ (i : ι) (others : OtherReports V i), ∃ price : A → ℝ, ∀ v : V i,
    p (reportProfile others v) i = price (f (reportProfile others v)) ∧
      ∀ a ∈ Set.range (fun w : V i ↦ f (reportProfile others w)),
        value i v a - price a ≤
          value i v (f (reportProfile others v)) - price (f (reportProfile others v))

variable {value : ∀ i, V i → A → ℝ} {f : (∀ j, V j) → A} {p : (∀ j, V j) → ι → ℝ}

/-- In a dominant-strategy incentive compatible quasilinear mechanism, two reports by
agent `i` that yield the same outcome incur the same payment from `i`, with all other
reports held fixed. This is the necessity of condition (i) in Nisan (2007), Proposition 9.27. -/
theorem payment_eq_of_outcome_eq
    (hs : IsDominantStrategyIncentiveCompatible (quasilinearUtility value)
      (fun b ↦ (f b, p b))) (i : ι) (others : OtherReports V i) (v w : V i)
    (heq : f (reportProfile others v) = f (reportProfile others w)) :
    p (reportProfile others v) i = p (reportProfile others w) i := by
  have hv := hs i (reportProfile others v) w
  have hw := hs i (reportProfile others w) v
  simp only [quasilinearUtility, update_reportProfile, reportProfile_self, ← heq] at hv hw
  exact le_antisymm ((sub_le_sub_iff_left _).1 hv) ((sub_le_sub_iff_left _).1 hw)

/-- **Taxation principle** (Nisan, 2007, §9.5.1, Proposition 9.27, p. 226).
A direct quasilinear mechanism is dominant-strategy incentive compatible if and only if it
has a taxation menu for each agent and profile of other reports. -/
theorem taxationPrinciple_iff :
    IsDominantStrategyIncentiveCompatible (quasilinearUtility value) (fun b ↦ (f b, p b)) ↔
      HasTaxationMenus value f p := by
  constructor
  · intro hs i others
    classical
    let price (a : A) : ℝ :=
      if h : ∃ w : V i, f (reportProfile others w) = a then
        p (reportProfile others (Classical.choose h)) i
      else 0
    have hprice (v : V i) : p (reportProfile others v) i = price (f (reportProfile others v)) := by
      have hv : ∃ w : V i, f (reportProfile others w) = f (reportProfile others v) := ⟨v, rfl⟩
      unfold price
      rw [dite_eq_left hv]
      exact payment_eq_of_outcome_eq hs i others v _ (Classical.choose_spec hv).symm
    refine ⟨price, fun v ↦ ⟨hprice v, ?_⟩⟩
    rintro _ ⟨w, rfl⟩
    have hv := hs i (reportProfile others v) w
    simpa only [quasilinearUtility, update_reportProfile, reportProfile_self, hprice] using hv
  · intro hm i b w
    obtain ⟨price, hprice⟩ := hm i (fun j _ ↦ b j)
    have hv := (hprice (b i)).2 _ ⟨w, rfl⟩
    rw [← (hprice w).1, ← (hprice (b i)).1, reportProfile_eq_update,
      reportProfile_eq_update, Function.update_eq_self] at hv
    exact hv

/-- For unrestricted valuations the same menu condition characterizes the quasilinear
incentive-compatibility predicate from the VCG development. -/
theorem isIncentiveCompatible_iff_hasTaxationMenus {f : (ι → A → ℝ) → A}
    {p : (ι → A → ℝ) → ι → ℝ} :
    VCG.IsIncentiveCompatible f p ↔ HasTaxationMenus (fun _ v ↦ v) f p := by
  simpa only [VCG.IsIncentiveCompatible, IsDominantStrategyIncentiveCompatible,
    quasilinearUtility] using
    (taxationPrinciple_iff (value := fun (_ : ι) (v : A → ℝ) ↦ v) (f := f) (p := p))

end MathlibExt.GameTheory.MechanismDesign.Taxation
