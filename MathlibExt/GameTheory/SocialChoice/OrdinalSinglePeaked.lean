/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Set.Basic
public import MathlibExt.GameTheory.SocialChoice.MedianVoter

/-!
# Ordinal single-peaked preferences on an interval

A weak order on a closed real interval is single-peaked when moving towards its peak on either
side strictly improves the alternative. Comparisons across the peak need not be strict. A rule
for a finite electorate chooses an alternative from a profile of these orders. We define
strategy-proofness against unilateral reports within the domain, common-peak unanimity, and
Pareto optimality.

## References

* James Schummer and Rakesh V. Vohra, "Mechanism Design without Money", in *Algorithmic Game
  Theory*, Cambridge University Press, 2007, Chapter 10, §10.2, p. 245 and footnote 4. We use an
  arbitrary closed real interval rather than the unit interval and take Pareto improvement to
  require a weak improvement for everyone and a strict improvement for at least one voter.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice

/-- **Ordinal single-peaked preferences on an interval.** A preference on the closed real
interval `[a, b]` is a total preorder with a peak `p` in the interval. In the preference preorder,
`x ≤ y` means that `y` is weakly preferred to `x`, and `x < y` means this holds but `x` is not
weakly preferred to `y`. In the usual order on the interval, if `x < y ≤ p` then `y`
is strictly preferred to `x`, and if `p ≤ x < y` then `x` is strictly preferred to `y`. In
particular, `p` is strictly preferred to every other point, so it is the unique most-preferred
point. There is no extra comparison requirement for points on opposite sides: either may be
preferred or the two may tie. A singleton interval is allowed; an empty interval admits no peak.

See Schummer and Vohra, *Mechanism Design without Money*, §10.2, p. 245 and footnote 4 (stated
there on `[0, 1]`). -/
structure OrdinalSinglePeaked (a b : ℝ) where
  /-- The preference preorder, oriented so `order.le x y` means `y` is at least as good as `x`. -/
  order : Preorder (Set.Icc a b)
  /-- Any two alternatives are comparable in the preference preorder. -/
  total : Std.Total order.le
  /-- The point at which the preference peaks. -/
  peak : Set.Icc a b
  /-- On the left of the peak (including the peak itself), moving right strictly improves. -/
  lt_of_lt_of_le_peak : ∀ ⦃x y⦄, x < y → y ≤ peak → order.lt x y
  /-- On the right of the peak (including the peak itself), moving left strictly improves. -/
  lt_of_peak_le_of_lt : ∀ ⦃x y⦄, peak ≤ x → x < y → order.lt y x

namespace OrdinalSinglePeaked

variable {a b : ℝ}

/-- **Strict preference for the peak.** Under an ordinal single-peaked preference on `[a, b]`,
the peak is strictly preferred to every distinct alternative. -/
theorem lt_peak (P : OrdinalSinglePeaked a b) {x : Set.Icc a b} (hx : x ≠ P.peak) :
    P.order.lt x P.peak := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact P.lt_of_lt_of_le_peak h le_rfl
  · exact P.lt_of_peak_le_of_lt le_rfl h

/-- **Rule on ordinal single-peaked preferences.** For a finite voter type `V`, a rule sends
an assignment of one ordinal single-peaked preference on `[a, b]` to each voter to a single
point of `[a, b]` (Schummer and Vohra, §10.2, p. 245). -/
abbrev Rule (V : Type*) [Finite V] (a b : ℝ) := (V → OrdinalSinglePeaked a b) → Set.Icc a b

namespace Rule

variable {V : Type*}

/-- **Strategy-proofness on the single-peaked domain.** For a finite electorate `V`, at any true
profile `P`, no voter `i` strictly prefers the result of a profile `Q` that agrees with `P` off `i`,
according to `P i`. Both profiles are on the ordinal single-peaked domain on `[a, b]`; tied
outcomes are not a profitable deviation. With no voters the condition is vacuous. See Schummer
and Vohra, §10.2, p. 245. -/
def IsStrategyProof [Finite V] (f : (V → OrdinalSinglePeaked a b) → Set.Icc a b) : Prop :=
  ∀ (P : V → OrdinalSinglePeaked a b) (i : V) (Q : V → OrdinalSinglePeaked a b),
    Set.EqOn P Q {i}ᶜ → ¬ (P i).order.lt (f P) (f Q)

/-- **Common-peak unanimity.** For a finite electorate `V`, at every profile on `[a, b]` and
for every point `p` of the interval, if each voter has peak `p`, the rule chooses `p`. With no
voters the premise holds for every `p` (Schummer and Vohra, §10.2, p. 245). -/
def IsUnanimous [Finite V] (f : (V → OrdinalSinglePeaked a b) → Set.Icc a b) : Prop :=
  ∀ P p, (∀ i, (P i).peak = p) → f P = p

/-- **Pareto optimality on the single-peaked domain.** For a finite electorate `V`, at every
profile on `[a, b]` there is no alternative in the interval that all voters weakly prefer to the
chosen point and that at least one voter strictly prefers. With no voters there is no strict
improver. This is the weak-for-all, strict-for-some improvement convention for the rule property
discussed by Schummer and Vohra, §10.2, p. 245. -/
def IsParetoOptimal [Finite V] (f : (V → OrdinalSinglePeaked a b) → Set.Icc a b) : Prop :=
  ∀ (P : V → OrdinalSinglePeaked a b),
    ¬ ∃ y, (∀ i, (P i).order.le (f P) y) ∧ (∃ i, (P i).order.lt (f P) y)

/-- **Strategy-proofness as weak dominance.** For a finite electorate on `[a, b]`, a rule
is strategy-proof exactly when each voter weakly prefers the truthful outcome to every outcome
obtainable by changing only that voter's report, under that voter's true preference. -/
theorem isStrategyProof_iff_weakly_prefers_truth [Finite V]
    (f : (V → OrdinalSinglePeaked a b) → Set.Icc a b) :
    IsStrategyProof f ↔ ∀ (P : V → OrdinalSinglePeaked a b) (i : V) Q,
      (∀ j, j ≠ i → P j = Q j) → (P i).order.le (f Q) (f P) := by
  constructor
  · intro hf P i Q hEq
    rcases (P i).total.total (f Q) (f P) with hle | hle
    · exact hle
    · by_contra hnle
      exact hf P i Q (fun _ hj => hEq _ (Set.mem_compl_singleton_iff.mp hj))
        (((P i).order.lt_iff_le_not_ge _ _).mpr ⟨hle, hnle⟩)
  · intro hf P i Q hEq hlt
    exact (((P i).order.lt_iff_le_not_ge _ _).mp hlt).2
      (hf P i Q (fun _ hj => hEq (Set.mem_compl_singleton_iff.mpr hj)))

/-- **Unanimity via the set of reported peaks.** For a finite electorate on `[a, b]`, a rule
is unanimous exactly when it chooses `p` whenever the set of reported peaks is contained in
`{p}`. This includes an empty set of reported peaks. -/
theorem isUnanimous_iff_range_peak_subset [Finite V]
    (f : (V → OrdinalSinglePeaked a b) → Set.Icc a b) :
    IsUnanimous f ↔ ∀ (P : V → OrdinalSinglePeaked a b) p,
      Set.range (fun i => (P i).peak) ⊆ {p} → f P = p := by
  simp only [IsUnanimous, Set.range_subset_iff, Set.mem_singleton_iff]

/-- **Pareto optimality via indifference.** For a finite electorate on `[a, b]`, a rule is
Pareto optimal exactly when any alternative that everyone weakly prefers to the outcome is
also weakly dispreferred to it by everyone, so everyone is indifferent. -/
theorem isParetoOptimal_iff_indifferent [Finite V]
    (f : (V → OrdinalSinglePeaked a b) → Set.Icc a b) :
    IsParetoOptimal f ↔ ∀ (P : V → OrdinalSinglePeaked a b) y,
      (∀ i, (P i).order.le (f P) y) → ∀ i, (P i).order.le y (f P) := by
  constructor
  · intro hf P y hweak i
    by_contra hnle
    exact hf P ⟨y, hweak, i, ((P i).order.lt_iff_le_not_ge _ _).mpr ⟨hweak i, hnle⟩⟩
  · intro hf P
    rintro ⟨y, hweak, i, hlt⟩
    exact (((P i).order.lt_iff_le_not_ge _ _).mp hlt).2 (hf P y hweak i)

end Rule

end OrdinalSinglePeaked

/-- **Ordinal preference induced by a single-peaked utility.** A voter in a single-peaked utility
profile over `[a, b]` weakly prefers `y` to `x` exactly when their utility at `x` is at most their
utility at `y`. The ordinal preference has that voter's peak, and utility ties remain ties. -/
def SinglePeakedProfile.toOrdinalSinglePeaked {V : Type*} {a b : ℝ}
    (P : SinglePeakedProfile V (Set.Icc a b)) (i : V) : OrdinalSinglePeaked a b where
  order := Preorder.lift (P.utility i)
  total := ⟨fun _ _ => le_total _ _⟩
  peak := P.peak i
  lt_of_lt_of_le_peak := by
    intro x y h hp
    exact P.lt_of_lt_of_le_peak i x y h hp
  lt_of_peak_le_of_lt := by
    intro x y hp h
    exact P.lt_of_peak_le_of_lt i x y hp h

/- The utility-to-ordinal conversion preserves the reported peak. -/
theorem SinglePeakedProfile.toOrdinalSinglePeaked_peak {V : Type*} {a b : ℝ}
    (P : SinglePeakedProfile V (Set.Icc a b)) (i : V) :
    (P.toOrdinalSinglePeaked i).peak = P.peak i :=
  rfl

/-- **Weak preference and utility gains.** In voter `i`'s ordinal preference induced by a
single-peaked utility profile `P` on `[a, b]`, moving from `x` to `y` is a weak improvement
exactly when the utility gain is nonnegative. -/
theorem SinglePeakedProfile.toOrdinalSinglePeaked_le_iff_sub_nonneg {V : Type*} {a b : ℝ}
    (P : SinglePeakedProfile V (Set.Icc a b)) (i : V) (x y : Set.Icc a b) :
    (P.toOrdinalSinglePeaked i).order.le x y ↔ 0 ≤ P.utility i y - P.utility i x := by
  change P.utility i x ≤ P.utility i y ↔ 0 ≤ P.utility i y - P.utility i x
  exact sub_nonneg.symm

/-- **Strict preference and utility gains.** In voter `i`'s ordinal preference induced by a
single-peaked utility profile `P` on `[a, b]`, moving from `x` to `y` is a strict improvement
exactly when the utility gain is positive. -/
theorem SinglePeakedProfile.toOrdinalSinglePeaked_lt_iff_sub_pos {V : Type*} {a b : ℝ}
    (P : SinglePeakedProfile V (Set.Icc a b)) (i : V) (x y : Set.Icc a b) :
    (P.toOrdinalSinglePeaked i).order.lt x y ↔ 0 < P.utility i y - P.utility i x := by
  change P.utility i x < P.utility i y ↔ 0 < P.utility i y - P.utility i x
  exact sub_pos.symm

end MathlibExt.GameTheory.SocialChoice
