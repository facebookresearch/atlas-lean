/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Order

/-!
# Deterministic finite synthesis: binary rules and exact payment-free search

This module works with the direct rules of `FiniteSynthesis`: a `Rule` offers a `Contract`
(a lottery in `StdSimplex ℝ O` and signed expected charges) at each report profile, agents
evaluate contracts by `payoff` before the lottery is drawn, `Respects` restricts outcomes,
`diracRule` embeds deterministic outcome and charge maps, and `objective` is the designer's
expected value under a normalized prior.

Conitzer and Sandholm (Definitions 1–5) do not impose individual rationality. Here a
participation constraint is an additional assumption, passed as an optional outside option:
`ParticipatesAt v none f` imposes nothing, and `ParticipatesAt v (some out) f` asks every agent to
weakly prefer its contract at every type profile, before the draw, to the outside option `out`
(`participatesAt_some_zero_iff` recovers `Participates` for the zero outside option).

## Main results

* `binary_iff_eq_single`, `isBinary_iff`: a lottery with probabilities in `{0, 1}` is a point
  mass, so a binary rule is `diracRule` of an outcome map with its own real charges.
* `feasible_diracRule_zero_iff`, `objective_diracRule_zero`: the payment-free Dirac embedding
  of an outcome map preserves allowed outcomes, incentive compatibility, participation and the
  designer's value.
* `RationalTable.searchPaymentFree_eq_true_iff`: the exact rational search over the finitely many
  payment-free outcome maps returns `true` iff some feasible payment-free Dirac rule meets the
  threshold under the normalized real prior with the same weights; equivalently
  (`searchPaymentFree_eq_true_iff_binary`) a feasible binary payment-free rule does.
  `RationalTable.optPaymentFree_eq_coe_iff` characterizes the computed optimum.
* `exists_binary_feasible_iff`: with charges, outcome maps still range over a finite type but the
  real charges are a continuum and are not enumerated.

## References

* V. Conitzer and T. Sandholm, *Automated mechanism design: complexity results stemming from the
  single-agent setting*, ICEC 2003, §§2–3, Definitions 1–5 (deterministic and randomized
  mechanisms; individual rationality is not part of these definitions).
* N. Nisan, *Introduction to mechanism design (for computer scientists)*, in *Algorithmic Game
  Theory*, Cambridge University Press, 2007, Definition 9.15 and §9.5.6, Definition 9.38.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis

open Convexity Finset

variable {I O : Type*} {T : I → Type*}

/-! ### Participation against an optional outside option -/

/-- Optional participation: `none` imposes no constraint (as in Conitzer and Sandholm,
Definitions 1–5); `some out` asks every agent at every type profile, before the lottery is drawn,
to get at least its outside-option utility `out i θᵢ`. -/
def ParticipatesAt [Fintype O] (v : ∀ i, T i → O → ℝ) :
    Option (∀ i, T i → ℝ) → Rule T O → Prop
  | none, _ => True
  | some out, f => ∀ i r, out i (r i) ≤ payoff v i (r i) (f r)

@[simp] theorem participatesAt_none [Fintype O] (v : ∀ i, T i → O → ℝ) (f : Rule T O) :
    ParticipatesAt v none f :=
  trivial

theorem participatesAt_some_iff [Fintype O] (v : ∀ i, T i → O → ℝ) (out : ∀ i, T i → ℝ)
    (f : Rule T O) :
    ParticipatesAt v (some out) f ↔ ∀ i r, out i (r i) ≤ payoff v i (r i) (f r) :=
  Iff.rfl

/-- The zero outside option is the foundation's `Participates`. -/
theorem participatesAt_some_zero_iff [Fintype O] (v : ∀ i, T i → O → ℝ) (f : Rule T O) :
    ParticipatesAt v (some 0) f ↔ Participates v f :=
  Iff.rfl

/-- Feasibility of a rule: outcomes respect `allow`, the rule is dominant-strategy incentive
compatible for `payoff v`, and the optional participation constraint holds. -/
def Feasible [Fintype O] [DecidableEq I] (allow : Reports T → O → Prop) (v : ∀ i, T i → O → ℝ)
    (out : Option (∀ i, T i → ℝ)) (f : Rule T O) : Prop :=
  Respects allow f ∧ IsDominantStrategyIncentiveCompatible (payoff v) f ∧ ParticipatesAt v out f

/-! ### Binary rules are Dirac rules -/

/-- **Binary/Dirac characterization.** A finite lottery all of whose probabilities are `0` or `1`
is a point mass, and conversely. -/
theorem binary_iff_eq_single [Finite O] (q : StdSimplex ℝ O) :
    (∀ o, q.weights o = 0 ∨ q.weights o = 1) ↔ ∃ x, q = StdSimplex.single x := by
  classical
  cases nonempty_fintype O
  constructor
  · intro h
    obtain ⟨x, hx⟩ : ∃ x, q.weights x = 1 := by
      by_contra hne
      simp only [not_exists] at hne
      have h0 : ∑ o, q.weights o = 0 :=
        Finset.sum_eq_zero fun o _ ↦ (h o).resolve_right (hne o)
      rw [q.total_of_fintype] at h0
      exact one_ne_zero h0
    refine ⟨x, StdSimplex.ext (Finsupp.ext fun o ↦ ?_)⟩
    rw [StdSimplex.weights_single, Finsupp.single_apply]
    split_ifs with hxo
    · rw [← hxo, hx]
    · have hsum := q.total_of_fintype
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hx, add_eq_left] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun o _ ↦ q.weights_nonneg o)).1 hsum o
        (Finset.mem_erase.2 ⟨Ne.symm hxo, Finset.mem_univ _⟩)
  · rintro ⟨x, rfl⟩ o
    rw [StdSimplex.weights_single, Finsupp.single_apply]
    split_ifs <;> simp

/-- Every lottery of the rule takes only the probabilities `0` and `1`. -/
def IsBinary (f : Rule T O) : Prop :=
  ∀ r o, (f r).1.weights o = 0 ∨ (f r).1.weights o = 1

/-- Every charge is zero: payment-free means `t = 0`, not charges ignored by the objective. -/
def IsPaymentFree (f : Rule T O) : Prop :=
  ∀ r i, (f r).2 i = 0

/-- A rule is binary exactly when it is the Dirac rule of an outcome map, with its own real
charges. -/
theorem isBinary_iff [Finite O] (f : Rule T O) :
    IsBinary f ↔ ∃ a, f = diracRule a fun r ↦ (f r).2 := by
  constructor
  · intro h
    choose a ha using fun r ↦ (binary_iff_eq_single (f r).1).1 (h r)
    exact ⟨a, funext fun r ↦ Prod.ext (ha r) rfl⟩
  · rintro ⟨a, ha⟩ r
    rw [ha]
    exact (binary_iff_eq_single _).2 ⟨a r, rfl⟩

theorem isBinary_diracRule [Finite O] (a : Reports T → O) (t : Reports T → I → ℝ) :
    IsBinary (diracRule a t) :=
  (isBinary_iff _).2 ⟨a, rfl⟩

theorem respects_diracRule_iff (allow : Reports T → O → Prop) (a : Reports T → O)
    (t : Reports T → I → ℝ) : Respects allow (diracRule a t) ↔ ∀ r, allow r (a r) := by
  classical
  constructor
  · intro h r
    by_contra hr
    have := h r (a r) hr
    simp [diracRule] at this
  · intro h r o ho
    have hne : a r ≠ o := by
      rintro rfl
      exact ho (h r)
    simp [diracRule, hne]

/-- With charges, the Dirac rule is incentive compatible exactly when the deterministic
quasilinear mechanism (outcome, charge vector) is. -/
theorem dsic_diracRule_iff [DecidableEq I] [Fintype O] (v : ∀ i, T i → O → ℝ)
    (a : Reports T → O) (t : Reports T → I → ℝ) :
    IsDominantStrategyIncentiveCompatible (payoff v) (diracRule a t) ↔
      IsDominantStrategyIncentiveCompatible
        (fun i s (x : O × (I → ℝ)) ↦ v i s x.1 - x.2 i) (fun r ↦ (a r, t r)) := by
  simp [IsDominantStrategyIncentiveCompatible]

theorem dsic_diracRule_zero_iff [DecidableEq I] [Fintype O] (v : ∀ i, T i → O → ℝ)
    (a : Reports T → O) :
    IsDominantStrategyIncentiveCompatible (payoff v) (diracRule a 0) ↔
      IsDominantStrategyIncentiveCompatible v a := by
  simp [IsDominantStrategyIncentiveCompatible]

theorem participatesAt_diracRule_iff [Fintype O] (v : ∀ i, T i → O → ℝ)
    (out : Option (∀ i, T i → ℝ)) (a : Reports T → O) (t : Reports T → I → ℝ) :
    ParticipatesAt v out (diracRule a t) ↔
      ∀ o ∈ out, ∀ i (r : Reports T), o i (r i) ≤ v i (r i) (a r) - t r i := by
  cases out <;> simp [ParticipatesAt]

/-- **Dirac embedding.** A payment-free outcome map gives a feasible rule exactly when it
chooses allowed outcomes, is dominant-strategy incentive compatible for `v`, and meets the
optional participation constraint. -/
theorem feasible_diracRule_zero_iff [DecidableEq I] [Fintype O] (allow : Reports T → O → Prop)
    (v : ∀ i, T i → O → ℝ) (out : Option (∀ i, T i → ℝ)) (a : Reports T → O) :
    Feasible allow v out (diracRule a 0) ↔
      (∀ r, allow r (a r)) ∧ IsDominantStrategyIncentiveCompatible v a ∧
        ∀ o ∈ out, ∀ i (r : Reports T), o i (r i) ≤ v i (r i) (a r) := by
  rw [Feasible, respects_diracRule_iff, dsic_diracRule_zero_iff, participatesAt_diracRule_iff]
  simp

theorem objective_diracRule [Fintype (Reports T)] [Fintype I] [Fintype O]
    (p : StdSimplex ℝ (Reports T)) (g : Reports T → O → ℝ) (w : Reports T → I → ℝ)
    (a : Reports T → O) (t : Reports T → I → ℝ) :
    objective p g w (diracRule a t) =
      ∑ r, p.weights r * (g r (a r) + ∑ i, w r i * t r i) := by
  classical
  simp [objective, diracRule, Finsupp.single_apply, ite_mul]

/-- The payment-free Dirac rule has the deterministic designer value, whatever the charge
weights. -/
theorem objective_diracRule_zero [Fintype (Reports T)] [Fintype I] [Fintype O]
    (p : StdSimplex ℝ (Reports T)) (g : Reports T → O → ℝ) (w : Reports T → I → ℝ)
    (a : Reports T → O) :
    objective p g w (diracRule a 0) = ∑ r, p.weights r * g r (a r) := by
  simp [objective_diracRule]

/-- A payment-free rule whose outcome score is bounded by `c` has objective at most `c`. -/
theorem objective_le_of_score_le [Fintype (Reports T)] [Fintype I] [Fintype O]
    (p : StdSimplex ℝ (Reports T)) {g : Reports T → O → ℝ} (w : Reports T → I → ℝ) {c : ℝ}
    (hc : ∀ r o, g r o ≤ c) {f : Rule T O} (hf : IsPaymentFree f) : objective p g w f ≤ c := by
  have hrow (r : Reports T) : ∑ o, (f r).1.weights o * g r o ≤ c :=
    calc ∑ o, (f r).1.weights o * g r o ≤ ∑ o, (f r).1.weights o * c :=
          Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (hc r o) ((f r).1.weights_nonneg o)
      _ = c := by rw [← Finset.sum_mul, (f r).1.total_of_fintype, one_mul]
  calc objective p g w f ≤ ∑ r, p.weights r * c := Finset.sum_le_sum fun r _ ↦ by
          simpa [hf r] using mul_le_mul_of_nonneg_left (hrow r) (p.weights_nonneg r)
    _ = c := by rw [← Finset.sum_mul, p.total_of_fintype, one_mul]

section Exists

variable [Fintype (Reports T)] [Fintype I] [DecidableEq I] [Fintype O]

/-- A feasible binary payment-free rule with real objective at least `k` exists iff some outcome
map's zero-charge Dirac rule is feasible and has real objective at least the same `k`, under the
same normalized prior `p`, score `g`, and arbitrary charge weights `w`. This is equivalence of
existence statements, not a classification or equality statement about a specified witness. -/
theorem exists_binary_paymentFree_iff (allow : Reports T → O → Prop) (v : ∀ i, T i → O → ℝ)
    (out : Option (∀ i, T i → ℝ)) (p : StdSimplex ℝ (Reports T)) (g : Reports T → O → ℝ)
    (w : Reports T → I → ℝ) (k : ℝ) :
    (∃ f, IsBinary f ∧ IsPaymentFree f ∧ Feasible allow v out f ∧ k ≤ objective p g w f) ↔
      ∃ a, Feasible allow v out (diracRule a 0) ∧ k ≤ objective p g w (diracRule a 0) := by
  constructor
  · rintro ⟨f, hb, hpf, hfeas, hk⟩
    obtain ⟨a, ha⟩ := (isBinary_iff f).1 hb
    have hc : (fun r ↦ (f r).2) = (0 : Reports T → I → ℝ) :=
      funext fun r ↦ funext fun i ↦ hpf r i
    rw [hc] at ha
    exact ⟨a, ha ▸ hfeas, ha ▸ hk⟩
  · rintro ⟨a, hfeas, hk⟩
    exact ⟨diracRule a 0, isBinary_diracRule a 0, fun _ _ ↦ rfl, hfeas, hk⟩

/-- **Mixed deterministic design.** A feasible binary rule with real charges meeting a threshold
exists iff some outcome map (ranging over the finite type `Reports T → O`) admits real charges
making its Dirac rule feasible and meeting the threshold. The charges are not enumerated. -/
theorem exists_binary_feasible_iff (allow : Reports T → O → Prop) (v : ∀ i, T i → O → ℝ)
    (out : Option (∀ i, T i → ℝ)) (p : StdSimplex ℝ (Reports T)) (g : Reports T → O → ℝ)
    (w : Reports T → I → ℝ) (k : ℝ) :
    (∃ f, IsBinary f ∧ Feasible allow v out f ∧ k ≤ objective p g w f) ↔
      ∃ (a : Reports T → O) (t : Reports T → I → ℝ),
        Feasible allow v out (diracRule a t) ∧ k ≤ objective p g w (diracRule a t) := by
  constructor
  · rintro ⟨f, hb, hfeas, hk⟩
    obtain ⟨a, ha⟩ := (isBinary_iff f).1 hb
    exact ⟨a, _, ha ▸ hfeas, ha ▸ hk⟩
  · rintro ⟨a, t, hfeas, hk⟩
    exact ⟨diracRule a t, isBinary_diracRule a t, hfeas, hk⟩

end Exists

/-! ### The exact rational search -/

/-- Rational input data: unrestricted profile weights, allowed outcomes, private values, an
optional outside option and the outcome score. A probability interpretation requires
nonnegative weights summing to one. The real correctness results require a normalized real
prior matching every table weight; `priorR` embeds weights given proofs of those premises. -/
structure RationalTable (T : I → Type*) (O : Type*) where
  /-- Prior weight of each type profile. -/
  prior : Reports T → ℚ
  /-- Whether an outcome may be chosen at a report profile. -/
  allow : Reports T → O → Bool
  /-- Private value of agent `i` with type `θᵢ` for an outcome. -/
  value : ∀ i, T i → O → ℚ
  /-- Outside-option utility, when participation is required. -/
  outside : Option (∀ i, T i → ℚ)
  /-- Designer's outcome score at a type profile. -/
  score : Reports T → O → ℚ

namespace RationalTable

variable (D : RationalTable T O)

/-- Outcome `o` is allowed at report `r` exactly when the Boolean entry `D.allow r o` is `true`:
`allowR r o` is the proposition `D.allow r o = true`. -/
def allowR : Reports T → O → Prop := fun r o ↦ D.allow r o = true

/-- Entrywise rational-to-real valuation cast: `valueR i s o = (D.value i s o : ℝ)`, keeping the
agent, true type and outcome indices unchanged. -/
def valueR : ∀ i, T i → O → ℝ := fun i s o ↦ D.value i s o

/-- Preserve the absence of participation: `none` stays `none`. A supplied `some out` becomes
`some (fun i s => (out i s : ℝ))`, casting each outside utility without changing its indices. -/
def outsideR : Option (∀ i, T i → ℝ) := D.outside.map fun out i s ↦ (out i s : ℝ)

/-- Entrywise rational-to-real designer-score cast: `scoreR r o = (D.score r o : ℝ)`. No prior
weighting or normalization is performed by this cast. -/
def scoreR : Reports T → O → ℝ := fun r o ↦ D.score r o

/-- Given proofs `h0 : ∀ r, 0 ≤ D.prior r` and `h1 : ∑ r, D.prior r = 1`, embed those rational
weights unchanged into the real simplex: every coordinate is `(D.prior r : ℝ)`. This does not
normalize arbitrary weights or divide by their total; nonnegativity and sum one are premises. -/
def priorR [Fintype (Reports T)] (h0 : ∀ r, 0 ≤ D.prior r) (h1 : ∑ r, D.prior r = 1) :
    StdSimplex ℝ (Reports T) :=
  StdSimplex.ofWeights (fun r ↦ (D.prior r : ℝ)) (fun r ↦ by exact_mod_cast h0 r)
    (by exact_mod_cast h1)

@[simp] theorem priorR_weights [Fintype (Reports T)] (h0 h1) (r : Reports T) :
    (D.priorR h0 h1).weights r = D.prior r :=
  StdSimplex.ofWeights_weights _ _ _ r

variable [DecidableEq I]

/-- The three rational checks for a zero-charge outcome map `a`:
1. At every report `r`, the selected outcome is allowed: `D.allow r (a r) = true`.
2. For every agent `i`, true profile `r` and unilateral false report `s`, its true-type value
   after misreporting is at most its truthful value:
   `D.value i (r i) (a (Function.update r i s)) ≤ D.value i (r i) (a r)`.
3. If `D.outside = some out`, then at every true profile and agent,
   `out i (r i) ≤ D.value i (r i) (a r)`; with `none` this clause is vacuous.
No prior weight is used in these checks, including at reports of weight zero. -/
def IsFeasibleMap (a : Reports T → O) : Prop :=
  (∀ r, D.allow r (a r) = true) ∧
    (∀ i (r : Reports T) (s : T i),
      D.value i (r i) (a (Function.update r i s)) ≤ D.value i (r i) (a r)) ∧
      ∀ out ∈ D.outside, ∀ i (r : Reports T), out i (r i) ≤ D.value i (r i) (a r)

/-- The exact rational allowed-outcome, true-type incentive and optional participation checks
for `a` hold iff its zero-charge Dirac rule is feasible after the table's entrywise real casts.
No normalization or nonnegativity hypothesis on the table weights is needed for feasibility. -/
theorem isFeasibleMap_iff [Fintype O] (a : Reports T → O) :
    D.IsFeasibleMap a ↔ Feasible D.allowR D.valueR D.outsideR (diracRule a 0) := by
  rw [feasible_diracRule_zero_iff]
  rcases hD : D.outside with _ | out <;>
    simp [IsFeasibleMap, allowR, valueR, outsideR, hD, IsDominantStrategyIncentiveCompatible]

variable [Fintype I] [∀ i, Fintype (T i)]

instance : DecidablePred D.IsFeasibleMap := fun a ↦ by
  unfold IsFeasibleMap
  infer_instance

/-- Raw rational weighted sum over all reports: `∑ r, D.prior r * D.score r (a r)`.
It is computed even for signed or unnormalized table weights, and is an expected designer score
only when those weights are nonnegative and sum to one. The map has zero charges. -/
def mapValue (a : Reports T → O) : ℚ :=
  ∑ r, D.prior r * D.score r (a r)

/-- Under a normalized real prior `p` matching `D.prior` at every report, the real cast of the
raw `mapValue a` equals `objective p D.scoreR w (diracRule a 0)` for any charge weights `w`. -/
theorem mapValue_cast [Fintype O] (p : StdSimplex ℝ (Reports T))
    (hp : ∀ r, p.weights r = D.prior r) (w : Reports T → I → ℝ) (a : Reports T → O) :
    (D.mapValue a : ℝ) = objective p D.scoreR w (diracRule a 0) := by
  simp [mapValue, objective_diracRule_zero, hp, scoreR]

variable [∀ i, DecidableEq (T i)] [Fintype O]

/-- Exhaustive exact search over the finitely many payment-free outcome maps: is there a feasible
one whose value is at least `k`? -/
def searchPaymentFree (k : ℚ) : Bool :=
  decide (∃ a, D.IsFeasibleMap a ∧ k ≤ D.mapValue a)

/-- The exact optimal value over feasible payment-free outcome maps (`⊥` if none is feasible). -/
def optPaymentFree : WithBot ℚ :=
  ((univ.filter D.IsFeasibleMap).image D.mapValue).max

/-- **Exact Dirac-witness correctness.** For a normalized real prior `p` whose weights agree
pointwise with the table (`∀ r, p.weights r = (D.prior r : ℝ)`) and any charge weights `w`,
`D.searchPaymentFree k = true` iff there exists an outcome map `a` such that its zero-charge
Dirac rule is feasible for `D.allowR`, `D.valueR` and `D.outsideR`, and its real objective is at
least the threshold: `(k : ℝ) ≤ objective p D.scoreR w (diracRule a 0)`. Normalization of `p`
alone does not replace the pointwise matching hypothesis. -/
theorem searchPaymentFree_eq_true_iff (k : ℚ) (p : StdSimplex ℝ (Reports T))
    (hp : ∀ r, p.weights r = D.prior r) (w : Reports T → I → ℝ) :
    D.searchPaymentFree k = true ↔
      ∃ a, Feasible D.allowR D.valueR D.outsideR (diracRule a 0) ∧
        (k : ℝ) ≤ objective p D.scoreR w (diracRule a 0) := by
  simp only [searchPaymentFree, decide_eq_true_eq, isFeasibleMap_iff, ← D.mapValue_cast p hp w,
    Rat.cast_le]

/-- **Exact binary-witness correctness.** For a normalized real prior `p` with
`∀ r, p.weights r = (D.prior r : ℝ)` at every report, and any charge weights `w`,
`D.searchPaymentFree k = true` iff there exists a rule `f` that is binary, payment-free and
feasible for `D.allowR`, `D.valueR` and `D.outsideR`, with real objective at least the threshold:
`(k : ℝ) ≤ objective p D.scoreR w f`. Both zero charges and pointwise prior agreement are part
of this equivalence; normalization alone is not enough. -/
theorem searchPaymentFree_eq_true_iff_binary (k : ℚ) (p : StdSimplex ℝ (Reports T))
    (hp : ∀ r, p.weights r = D.prior r) (w : Reports T → I → ℝ) :
    D.searchPaymentFree k = true ↔
      ∃ f, IsBinary f ∧ IsPaymentFree f ∧ Feasible D.allowR D.valueR D.outsideR f ∧
        (k : ℝ) ≤ objective p D.scoreR w f := by
  rw [D.searchPaymentFree_eq_true_iff k p hp w, exists_binary_paymentFree_iff]

theorem le_optPaymentFree {a : Reports T → O}
    (ha : Feasible D.allowR D.valueR D.outsideR (diracRule a 0)) :
    (D.mapValue a : WithBot ℚ) ≤ D.optPaymentFree :=
  Finset.le_max (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, (D.isFeasibleMap_iff a).2 ha⟩))

/-- **Computed optimum under a matching prior.** For any normalized real prior `p` with
`∀ r, p.weights r = (D.prior r : ℝ)` and any charge weights `w`, the computed rational optimum
is `(v : WithBot ℚ)` iff some feasible zero-charge Dirac rule has real objective `(v : ℝ)` and
every feasible zero-charge Dirac rule has real objective at most `(v : ℝ)`. Both existence of
an attainer and the universal upper bound use this same pointwise matching prior. -/
theorem optPaymentFree_eq_coe_iff (v : ℚ) (p : StdSimplex ℝ (Reports T))
    (hp : ∀ r, p.weights r = D.prior r) (w : Reports T → I → ℝ) :
    D.optPaymentFree = v ↔
      (∃ a, Feasible D.allowR D.valueR D.outsideR (diracRule a 0) ∧
          objective p D.scoreR w (diracRule a 0) = v) ∧
        ∀ a, Feasible D.allowR D.valueR D.outsideR (diracRule a 0) →
          objective p D.scoreR w (diracRule a 0) ≤ v := by
  constructor
  · intro h
    obtain ⟨a, ha, hav⟩ := mem_image.1 (Finset.mem_of_max h)
    refine ⟨⟨a, (D.isFeasibleMap_iff a).1 (mem_filter.1 ha).2,
      by rw [← D.mapValue_cast p hp w, hav]⟩, fun b hb ↦ ?_⟩
    have := D.le_optPaymentFree hb
    rw [h, WithBot.coe_le_coe] at this
    rw [← D.mapValue_cast p hp w]
    exact_mod_cast this
  · rintro ⟨⟨a, ha, hav⟩, hmax⟩
    refine le_antisymm (Finset.max_le fun x hx ↦ ?_) ?_
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
      have := hmax b ((D.isFeasibleMap_iff b).1 (mem_filter.1 hb).2)
      rw [← D.mapValue_cast p hp w] at this
      exact WithBot.coe_le_coe.2 (by exact_mod_cast this)
    · have := D.le_optPaymentFree ha
      rwa [show D.mapValue a = v from by exact_mod_cast (D.mapValue_cast p hp w a).trans hav]
        at this

end RationalTable

end MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
