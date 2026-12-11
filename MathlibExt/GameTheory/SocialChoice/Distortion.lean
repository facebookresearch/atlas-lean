/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.VotingRules
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Set.Finite.Basic
import MathlibExt.Combinatorics.Enumerative.RankDistances
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distortion of a voting rule

Voters hold nonnegative integer utilities for the candidates but report only rankings. The
distortion of a voting rule measures, in the worst case over utility profiles in which every
voter's utilities have the same positive sum and over rankings consistent with them, the ratio
between the largest total utility of a candidate and the total utility of the elected candidate,
with ties in the election broken toward a candidate of least total utility. A rule has unbounded
distortion when, for some number of candidates, this ratio exceeds every bound for infinitely
many numbers of voters.

## Main definitions

* `CardinalProfile C N`: the utilities `u i j ∈ ℕ` of voters `i : N` for candidates `j : C`.
* `totalUtility u j`: the total utility `∑ᵢ u i j` of the candidate `j`.
* `IsDerived u P`: the ranking profile `P` ranks `j₁` above `j₂` for voter `i` whenever
  `u i j₂ < u i j₁`.
* `distortion F`: the distortion of a voting rule `F`, given by its winner sets, in `ℝ≥0∞`.
* `scoringRule α`, `bordaRule`, `vetoRule`: positional scoring rules with integer scores, built
  from `scoringScore` and `winners`.
* `HasUnboundedDistortion F`: unbounded distortion of a family of voting rules indexed by the
  numbers of candidates and voters.

## Main results

* `one_lt_distortion_two_candidates_three_voters`: every voting rule for three voters and two
  candidates has distortion greater than `1` (Proposition 1).
* `hasUnboundedDistortion_scoringRule`: a positional scoring rule whose second-place score is at
  least the average of the other scores elects a candidate of total utility `0` at suitable
  profiles, and has unbounded distortion (Proposition 2).
* `hasUnboundedDistortion_bordaRule_vetoRule`: the Borda and veto rules have unbounded distortion
  (Corollary 1).

## Implementation notes

A voting rule is given by its winner sets, `Profile C N → Finset C`; a rule that elects a single
candidate `F(≻)` is the rule with winner sets `{F(≻)}`. The distortion takes the least total
utility over the winner set, which is the source's convention of breaking ties toward a candidate
of least total utility, and divides in `ℝ≥0∞`, where `a / 0 = ∞` for `a > 0`, as in the source.

## References

* A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in Voting", in
  *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial Intelligence 4149,
  Springer, 2006, 317–331 (the version read: the published version, on A. D. Procaccia's page),
  Sections 2 and 3 (Propositions 1 and 2, Corollary 1).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.Distortion

open MathlibExt.GameTheory.SocialChoice MathlibExt.GameTheory.SocialChoice.ArrowWanted
open scoped ENNReal

variable {C N : Type*}

/-- **Cardinal profile.** A cardinal profile for candidates `C` and voters `N` assigns to each
voter `i` and candidate `j` a utility `u i j ∈ {0, 1, 2, …}`.

Source: A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in
Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial
Intelligence 4149, Springer, 2006, 317–331 (the version read: the published version, on
A. D. Procaccia's page), Section 3, the set `U` of cardinal preferences and the profiles
`u ∈ U^N`. -/
abbrev CardinalProfile (C N : Type*) := N → C → ℕ

/-- **Total utility of a candidate.** For a cardinal profile `u` with finitely many voters, the
total utility of the candidate `j` is `u_j = ∑ᵢ u i j`, the sum over all voters.

Source: A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in
Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial
Intelligence 4149, Springer, 2006, 317–331 (the version read: the published version, on
A. D. Procaccia's page), Section 3, the totals `u_j`. -/
def totalUtility [Fintype N] (u : CardinalProfile C N) (j : C) : ℕ :=
  ∑ i, u i j

/-- **Ranking profile derived from a cardinal profile.** A profile `P` of strict rankings of the
candidates is derived from the cardinal profile `u` when every voter `i` ranks `j₁` above `j₂`
whenever `u i j₁ > u i j₂`. Candidates of equal utility may be ranked either way.

Source: A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in
Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial
Intelligence 4149, Springer, 2006, 317–331 (the version read: the published version, on
A. D. Procaccia's page), Definition 1; its second condition, that candidates of equal utility are
ranked one way or the other but not both, holds for every profile of strict rankings. -/
def IsDerived (u : CardinalProfile C N) (P : Profile C N) : Prop :=
  ∀ i j₁ j₂, u i j₂ < u i j₁ → (P i).lt j₁ j₂

/-- **Distortion of a voting rule.** For finitely many candidates and voters, let `F` be a voting
rule given by its winner sets: `F P` is the set of candidates among which the rule elects at the
ranking profile `P`. The distortion of `F` is the supremum, in `[0, ∞]`, of
`(max_j u_j) / (min_{c ∈ F P} u_c)` over all cardinal profiles `u` in which every voter's
utilities have the same sum `K ≥ 1` and all ranking profiles `P` derived from `u`, where `u_j` is
the total utility of `j`. The minimum over the winner set breaks ties in the election toward a
candidate of least total utility; a rule that elects one candidate `F(P)` is the rule with winner
sets `{F(P)}`. Division is that of `[0, ∞]`: `a / 0 = ∞` for `a > 0` and `0 / 0 = 0`, and an empty
winner set, whose minimum is `∞`, gives the ratio `0`.

Source: introduced here, for the distortion `Δⁿₘ(F)` of A. D. Procaccia and J. S. Rosenschein,
"The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X*
(CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331 (the version
read: the published version, on A. D. Procaccia's page), Definition 2, which is stated there for
a social choice function, electing one candidate at each ranking profile, with ties in the
election broken in favour of a candidate of least total utility, and with `∞` for a zero
denominator and a positive numerator. -/
noncomputable def distortion [Fintype C] [Fintype N] (F : Profile C N → Finset C) : ℝ≥0∞ :=
  ⨆ (u : CardinalProfile C N) (K : ℕ) (_ : 1 ≤ K) (_ : ∀ i, ∑ j, u i j = K) (P : Profile C N)
    (_ : IsDerived u P),
    (⨆ j, (totalUtility u j : ℝ≥0∞)) / ⨅ c ∈ F P, (totalUtility u c : ℝ≥0∞)

/-- **Positional scoring rule.** Assume the candidate set and the electorate are finite. For integer
scores `α₁, α₂, …` (the score `α l` for position `l`, counted from `1`), the scoring rule gives a
candidate `α l` points from each voter who ranks it in position `l`, and its winner set at a ranking
profile is the set of candidates of maximal total score: the winner set (`winners`) of the scoring
score (`scoringScore`) with score vector `w k = α (k + 1)` for the `0`-based positions `k`.

Source: introduced here, for the scoring protocols of A. D. Procaccia and J. S. Rosenschein,
"The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X*
(CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331 (the version
read: the published version, on A. D. Procaccia's page), Section 2.1, which are stated there for
a score vector `α = ⟨α₁, …, αₘ⟩` with no number type fixed, electing a candidate of maximal
score. -/
noncomputable def scoringRule [Fintype C] [DecidableEq C] [Fintype N] (α : ℕ → ℤ)
    (P : Profile C N) : Finset C :=
  winners (scoringScore (fun k => α (k + 1)) P)

/-- **Borda rule.** With a finite electorate and $m$ candidates, the Borda rule is the positional
scoring rule with scores `α l = m - l` for the positions `l = 1, …, m`, that is, the scoring score
with the Borda vector `m - 1 - k` for the `0`-based positions `k`.

Source: A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in
Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial
Intelligence 4149, Springer, 2006, 317–331 (the version read: the published version, on
A. D. Procaccia's page), Section 2.1, Borda, `α = ⟨m − 1, m − 2, …, 0⟩`. -/
noncomputable def bordaRule [Fintype C] [DecidableEq C] [Fintype N] :
    Profile C N → Finset C :=
  scoringRule fun l => (Fintype.card C : ℤ) - l

/-- **Veto rule.** With a finite electorate and $m$ candidates, the veto rule is the positional
scoring rule with scores `α 1 = ⋯ = α (m - 1) = 1` and `α m = 0`: each voter gives one point to
every candidate except the one it ranks last.

Source: A. D. Procaccia and J. S. Rosenschein, "The Distortion of Cardinal Preferences in
Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture Notes in Artificial
Intelligence 4149, Springer, 2006, 317–331 (the version read: the published version, on
A. D. Procaccia's page), Section 2.1, Veto, `α = ⟨1, …, 1, 0⟩`. -/
noncomputable def vetoRule [Fintype C] [DecidableEq C] [Fintype N] :
    Profile C N → Finset C :=
  scoringRule fun l => if l < Fintype.card C then 1 else 0

/-- **Unbounded distortion.** Let `F` be a family of voting rules, given by their winner sets,
with `F m n` the rule for the candidates `Fin m` and the voters `Fin n`. The family has unbounded
distortion when there is a number of candidates `m` such that, for every natural number `k`, the
distortion of `F m n` exceeds `k` for infinitely many numbers of voters `n`.

Source: introduced here, for the unbounded distortion of A. D. Procaccia and J. S. Rosenschein,
"The Distortion of Cardinal Preferences in Voting", in *Cooperative Information Agents X*
(CIA 2006), Lecture Notes in Artificial Intelligence 4149, Springer, 2006, 317–331 (the version
read: the published version, on A. D. Procaccia's page), Definition 3, which is stated there for
a social choice function defined for every number of voters and of candidates (for scoring
protocols, with one score vector for each number of candidates, footnote 4 of Section 2.1). -/
def HasUnboundedDistortion (F : ∀ m n : ℕ, Profile (Fin m) (Fin n) → Finset (Fin m)) : Prop :=
  ∃ m, ∀ k : ℕ, {n : ℕ | (k : ℝ≥0∞) < distortion (F m n)}.Infinite

/-! ### Lower bounds on the distortion -/

section LowerBounds

/-- The strict order on `Fin k` that ranks `a` above `b` when `σ a < σ b`: the ballot that puts
each candidate `a` in the `0`-based position `σ a`. -/
private def orderOfPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : StrictTotalOrder (Fin k) where
  lt a b := σ a < σ b
  irrefl _ := lt_irrefl _
  trans h₁ h₂ := lt_trans h₁ h₂
  total h := lt_or_gt_of_ne (σ.injective.ne h)

private lemma rankAbove_orderOfPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) (a : Fin k) :
    rankAbove (orderOfPerm σ) a = σ a := by
  rw [MetaMathlibExt.val_eq_card_filter_lt σ a]
  unfold rankAbove
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

private lemma eq_or_eq_of_ne_fin_two : ∀ {a b x : Fin 2}, a ≠ b → x = a ∨ x = b := by
  decide

/-- Two strict total orders on `Fin 2` that rank `a` above `b` are equal. -/
private lemma eq_of_lt_fin_two {r r' : StrictTotalOrder (Fin 2)} {a b : Fin 2} (h : r.lt a b)
    (h' : r'.lt a b) : r = r' := by
  have hab : a ≠ b := by
    rintro rfl
    exact r.irrefl a h
  have hba : ¬ r.lt b a := fun hb => r.irrefl a (r.trans h hb)
  have hba' : ¬ r'.lt b a := fun hb => r'.irrefl a (r'.trans h' hb)
  refine MathlibExt.Order.StrictTotalOrder.ext (funext fun x => funext fun y => propext ?_)
  rcases eq_or_eq_of_ne_fin_two (x := x) hab with rfl | rfl <;>
    rcases eq_or_eq_of_ne_fin_two (x := y) hab with rfl | rfl
  · exact iff_of_false (r.irrefl _) (r'.irrefl _)
  · exact iff_of_true h h'
  · exact iff_of_false hba hba'
  · exact iff_of_false (r.irrefl _) (r'.irrefl _)

/-- The ranking profile of three voters over two candidates in which voters `0` and `2` rank
candidate `0` above candidate `1` and voter `1` ranks candidate `1` above candidate `0`. -/
private def profileTwoThree : Profile (Fin 2) (Fin 3) :=
  ![orderOfPerm 1, orderOfPerm (Equiv.swap 0 1), orderOfPerm 1]

/-- **Distortion exceeds one with three voters and two candidates.** Let `F` be a voting rule for
two candidates and three voters that elects one candidate `F(P)` at each ranking profile `P`,
with winner sets `{F(P)}`. Then:

1. the distortion of `F` is greater than $1$;
2. for every ranking profile $P_0$ in which voters `0` and `2` rank candidate `0` above candidate
   `1` and voter `1` ranks candidate `1` above candidate `0`, there is a cardinal profile `u` in
   which every voter's utilities have the same sum $K \ge 1$, from which $P_0$ is the only
   derived ranking profile, and in which the total utility of $F(P_0)$ is strictly smaller than
   the total utility of every other candidate.

Source: derived here, for Proposition 1 of A. D. Procaccia and J. S. Rosenschein, "The Distortion
of Cardinal Preferences in Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture
Notes in Artificial Intelligence 4149, Springer, 2006, 317–331 (the version read: the published
version, on A. D. Procaccia's page), which is stated there as $\Delta^3_2(F) > 1$ for a social
choice function `F`, with voters and candidates numbered from `1`; part 2 is the construction of
its proof, with the utilities $(3, 2)$, $(0, 5)$, $(3, 2)$ of the three voters for the two
candidates when `F` elects candidate `0`, and $(5, 0)$, $(0, 5)$, $(5, 0)$ when it elects candidate
`1`. -/
theorem one_lt_distortion_two_candidates_three_voters (F : Profile (Fin 2) (Fin 3) → Fin 2) :
    1 < distortion (fun P => {F P}) ∧
      ∀ P₀ : Profile (Fin 2) (Fin 3), (P₀ 0).lt 0 1 → (P₀ 1).lt 1 0 → (P₀ 2).lt 0 1 →
        ∃ u : CardinalProfile (Fin 2) (Fin 3), (∃ K, 1 ≤ K ∧ ∀ i, ∑ j, u i j = K) ∧
          (∀ P, IsDerived u P ↔ P = P₀) ∧
            ∀ j, j ≠ F P₀ → totalUtility u (F P₀) < totalUtility u j := by
  have key : ∀ P₀ : Profile (Fin 2) (Fin 3), (P₀ 0).lt 0 1 → (P₀ 1).lt 1 0 → (P₀ 2).lt 0 1 →
      ∃ u : CardinalProfile (Fin 2) (Fin 3), (∃ K, 1 ≤ K ∧ ∀ i, ∑ j, u i j = K) ∧
        (∀ P, IsDerived u P ↔ P = P₀) ∧
          ∀ j, j ≠ F P₀ → totalUtility u (F P₀) < totalUtility u j := by
    intro P₀ h₀ h₁ h₂
    -- from both cardinal profiles of the proof, `P₀` is the only derived ranking profile
    have derived (u : CardinalProfile (Fin 2) (Fin 3)) (hu₀ : u 0 1 < u 0 0)
        (hu₁ : u 1 0 < u 1 1) (hu₂ : u 2 1 < u 2 0) (P : Profile (Fin 2) (Fin 3)) :
        IsDerived u P ↔ P = P₀ := by
      constructor
      · intro hP
        funext i
        fin_cases i
        · exact eq_of_lt_fin_two (hP 0 0 1 hu₀) h₀
        · exact eq_of_lt_fin_two (hP 1 1 0 hu₁) h₁
        · exact eq_of_lt_fin_two (hP 2 0 1 hu₂) h₂
      · rintro rfl i j₁ j₂ h
        fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
          first
            | exact absurd h (lt_irrefl _)
            | exact h₀
            | exact h₁
            | exact h₂
            | exact absurd h (lt_asymm hu₀)
            | exact absurd h (lt_asymm hu₁)
            | exact absurd h (lt_asymm hu₂)
    generalize F P₀ = c
    fin_cases c
    · -- `F` elects candidate `0`: the utilities `(3, 2)`, `(0, 5)`, `(3, 2)`, of totals `6`, `9`
      let u : CardinalProfile (Fin 2) (Fin 3) := ![![3, 2], ![0, 5], ![3, 2]]
      refine ⟨u, ⟨5, by norm_num, fun i => ?_⟩, derived u (by decide) (by decide) (by decide),
        fun j hj => ?_⟩
      · fin_cases i <;> simp [u, Fin.sum_univ_two]
      · fin_cases j
        · exact absurd rfl hj
        · simp [u, totalUtility, Fin.sum_univ_three]
    · -- `F` elects candidate `1`: the utilities `(5, 0)`, `(0, 5)`, `(5, 0)`, of totals `10`, `5`
      let u : CardinalProfile (Fin 2) (Fin 3) := ![![5, 0], ![0, 5], ![5, 0]]
      refine ⟨u, ⟨5, by norm_num, fun i => ?_⟩, derived u (by decide) (by decide) (by decide),
        fun j hj => ?_⟩
      · fin_cases i <;> simp [u, Fin.sum_univ_two]
      · fin_cases j
        · simp [u, totalUtility, Fin.sum_univ_three]
        · exact absurd rfl hj
  refine ⟨?_, key⟩
  have hP₀ : (profileTwoThree 0).lt 0 1 ∧ (profileTwoThree 1).lt 1 0 ∧
      (profileTwoThree 2).lt 0 1 := by
    refine ⟨?_, ?_, ?_⟩
    · change (1 : Equiv.Perm (Fin 2)) 0 < (1 : Equiv.Perm (Fin 2)) 1
      decide
    · change Equiv.swap (0 : Fin 2) 1 1 < Equiv.swap (0 : Fin 2) 1 0
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      decide
    · change (1 : Equiv.Perm (Fin 2)) 0 < (1 : Equiv.Perm (Fin 2)) 1
      decide
  obtain ⟨u, ⟨K, hK, hsum⟩, hder, hlt⟩ := key profileTwoThree hP₀.1 hP₀.2.1 hP₀.2.2
  have hP : IsDerived u profileTwoThree := (hder _).2 rfl
  obtain ⟨j, hj⟩ := exists_ne (F profileTwoThree)
  have hratio : (1 : ℝ≥0∞) <
      (totalUtility u j : ℝ≥0∞) / (totalUtility u (F profileTwoThree) : ℝ≥0∞) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.one_ne_top) (Or.inr one_ne_zero), one_mul]
    exact_mod_cast hlt j hj
  refine lt_of_lt_of_le hratio (le_trans ?_ (le_iSup_of_le u (le_iSup_of_le K (le_iSup_of_le hK
    (le_iSup_of_le hsum (le_iSup_of_le profileTwoThree (le_iSup_of_le hP le_rfl)))))))
  rw [Finset.iInf_singleton]
  exact ENNReal.div_le_div_right (le_iSup (fun j => (totalUtility u j : ℝ≥0∞)) j) _

/-- The relabeling of `Fin (q + 2)` that fixes `0` and maps `succ t` to `succ (t - g)`. -/
private def shiftPerm {q : ℕ} (g : Fin (q + 1)) : Equiv.Perm (Fin (q + 2)) :=
  ((finSuccEquiv (q + 1)).trans (Equiv.subRight g).optionCongr).trans (finSuccEquiv (q + 1)).symm

/-- The `0`-based positions of the candidates on the ballots of the group `g`: candidate `succ g`
first, candidate `0` second, and every other candidate `succ t` in position `t - g + 1`. -/
private def groupPerm {q : ℕ} (g : Fin (q + 1)) : Equiv.Perm (Fin (q + 2)) :=
  (shiftPerm g).trans (Equiv.swap 0 1)

private lemma groupPerm_zero {q : ℕ} (g : Fin (q + 1)) : groupPerm g 0 = 1 := by
  simp [groupPerm, shiftPerm]

private lemma groupPerm_succ {q : ℕ} (g t : Fin (q + 1)) :
    groupPerm g t.succ = Equiv.swap 0 1 (t - g).succ := by
  simp [groupPerm, shiftPerm]

private lemma groupPerm_succ_self {q : ℕ} (g : Fin (q + 1)) : groupPerm g g.succ = 0 := by
  rw [groupPerm_succ, sub_self, Fin.succ_zero_eq_one', Equiv.swap_apply_right]

/-- The group of a voter of `Fin ((q + 1) * d)`, for `q + 1` groups of `d` voters. -/
private def voterGroup {q d : ℕ} (i : Fin ((q + 1) * d)) : Fin (q + 1) :=
  (finProdFinEquiv.symm i).1

private lemma sum_voterGroup {M : Type*} [AddCommMonoid M] {q d : ℕ} (f : Fin (q + 1) → M) :
    ∑ i : Fin ((q + 1) * d), f (voterGroup i) = d • ∑ g, f g := by
  rw [← finProdFinEquiv.sum_comp]
  simp [voterGroup, Fintype.sum_prod_type, Finset.smul_sum]

/-- The ranking profile of the proof of Proposition 2: every voter of the group `g` ranks
candidate `succ g` first and candidate `0` second. -/
private def secondPlaceProfile (q d : ℕ) : Profile (Fin (q + 2)) (Fin ((q + 1) * d)) :=
  fun i => orderOfPerm (groupPerm (voterGroup i))

/-- The cardinal profile of the proof of Proposition 2: every voter of the group `g` has utility
`1` for candidate `succ g` and `0` for the others. -/
private def secondPlaceUtility (q d : ℕ) : CardinalProfile (Fin (q + 2)) (Fin ((q + 1) * d)) :=
  fun i c => if c = (voterGroup i).succ then 1 else 0

private lemma isDerived_secondPlace (q d : ℕ) :
    IsDerived (secondPlaceUtility q d) (secondPlaceProfile q d) := by
  intro i j₁ j₂ h
  by_cases hj₁ : j₁ = (voterGroup i).succ
  · have hj₂ : j₂ ≠ (voterGroup i).succ := by
      rintro rfl
      simp [secondPlaceUtility, hj₁] at h
    change groupPerm (voterGroup i) j₁ < groupPerm (voterGroup i) j₂
    rw [hj₁, groupPerm_succ_self]
    exact Fin.pos_iff_ne_zero.2 fun h0 =>
      hj₂ ((groupPerm _).injective (h0.trans (groupPerm_succ_self _).symm))
  · simp [secondPlaceUtility, hj₁] at h

private lemma totalUtility_secondPlace_zero (q d : ℕ) :
    totalUtility (secondPlaceUtility q d) 0 = 0 := by
  simp only [totalUtility, secondPlaceUtility]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => absurd h.symm (Fin.succ_ne_zero _)

private lemma totalUtility_secondPlace_succ (q d : ℕ) (t : Fin (q + 1)) :
    totalUtility (secondPlaceUtility q d) t.succ = d := by
  simp only [totalUtility, secondPlaceUtility, Fin.succ_inj]
  rw [show (∑ i : Fin ((q + 1) * d), if t = voterGroup i then 1 else 0) =
      d • ∑ g, if t = g then 1 else 0 from sum_voterGroup fun g => if t = g then 1 else 0]
  simp

/-- Under the hypothesis of Proposition 2, candidate `0`, ranked second on every ballot, is in
the winner set of the scoring rule at the profile `secondPlaceProfile`. -/
private lemma mem_scoringRule_secondPlace {q d : ℕ} (α : ℕ → ℤ)
    (hα : ∑ y : Fin (q + 2), α (y + 1) - α 2 ≤ (q + 1) * α 2) :
    (0 : Fin (q + 2)) ∈ scoringRule α (secondPlaceProfile q d) := by
  have hscore (c : Fin (q + 2)) : scoringScore (fun k => α (k + 1)) (secondPlaceProfile q d) c =
      d • ∑ g, α ((groupPerm g c : ℕ) + 1) := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (sum_voterGroup fun g => α ((groupPerm g c : ℕ) + 1))
    change α (rankAbove (orderOfPerm (groupPerm (voterGroup i))) c + 1) = _
    rw [rankAbove_orderOfPerm]
  -- over the groups, candidate `succ t` takes every position except the second once
  have hcycle (t : Fin (q + 1)) : ∑ g, α ((groupPerm g t.succ : ℕ) + 1) =
      ∑ y : Fin (q + 2), α (y + 1) - α 2 := by
    have h1 := (Equiv.subLeft t).sum_comp
      (fun δ => α ((Equiv.swap (0 : Fin (q + 2)) 1 δ.succ : ℕ) + 1))
    have h3 := Equiv.sum_comp (Equiv.swap (0 : Fin (q + 2)) 1) (fun y => α ((y : ℕ) + 1))
    have hone : ((1 : Fin (q + 2)) : ℕ) = 1 := by
      rw [Fin.val_one', Nat.one_mod_eq_one.2 (by omega)]
    rw [Fin.sum_univ_succ, Equiv.swap_apply_left, hone, show (1 : ℕ) + 1 = 2 from rfl] at h3
    simp only [Equiv.subLeft_apply] at h1
    simp only [groupPerm_succ, h1]
    linarith
  simp only [scoringRule, winners, Finset.mem_filter, Finset.mem_univ, true_and]
  intro b
  rw [hscore, hscore]
  refine Fin.cases ?_ (fun t => ?_) b
  · exact le_rfl
  · rw [hcycle]
    simp only [groupPerm_zero, Fin.val_one', Nat.one_mod_eq_one.2 (by omega : q + 2 ≠ 1),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)

private lemma sum_Icc_one_eq_sum_fin {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ l ∈ Finset.Icc 1 k, f l = ∑ y : Fin k, f (y + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Fin.sum_univ_castSucc]
    simp

/-- A rule whose winner set at a derived ranking profile contains a candidate of total utility
`0`, while some candidate has positive total utility, has distortion `∞`. -/
private lemma distortion_eq_top_of_mem [Fintype C] [Fintype N] {F : Profile C N → Finset C}
    {u : CardinalProfile C N} {K : ℕ} (hK : 1 ≤ K) (hsum : ∀ i, ∑ j, u i j = K)
    {P : Profile C N} (hP : IsDerived u P) {c : C} (hc : c ∈ F P) (hc0 : totalUtility u c = 0)
    {j : C} (hj : 0 < totalUtility u j) : distortion F = ⊤ := by
  refine top_le_iff.1 (le_trans ?_ (le_iSup_of_le u (le_iSup_of_le K (le_iSup_of_le hK
    (le_iSup_of_le hsum (le_iSup_of_le P (le_iSup_of_le hP le_rfl)))))))
  have hden : ⨅ c' ∈ F P, (totalUtility u c' : ℝ≥0∞) = 0 :=
    le_antisymm ((iInf₂_le c hc).trans (by simp [hc0])) bot_le
  have hnum : (⨆ j, (totalUtility u j : ℝ≥0∞)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hj)
      (le_iSup (fun j => (totalUtility u j : ℝ≥0∞)) j))
  rw [hden, ENNReal.div_zero hnum]

/-- If `D n = ∞` for every positive multiple `n` of `p > 0`, then `D n` exceeds every `k` for
infinitely many `n`. -/
private lemma infinite_setOf_lt_of_eq_top {p : ℕ} (hp : 0 < p) {D : ℕ → ℝ≥0∞}
    (hD : ∀ n, 0 < n → p ∣ n → D n = ⊤) (k : ℕ) : {n | (k : ℝ≥0∞) < D n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun d => p * (d + 1)) (fun a b h => ?_)
    fun d => ?_
  · simpa using Nat.eq_of_mul_eq_mul_left hp h
  · change (k : ℝ≥0∞) < D (p * (d + 1))
    rw [hD _ (by positivity) (dvd_mul_right p _)]
    exact ENNReal.natCast_lt_top k

/-- **Scoring rules that reward second places elect a candidate of zero total utility.** Let `α`
be integer scores, `α l` for the position `l = 1, 2, …`, and `F = scoringRule α` the positional
scoring rule with these scores, for every number of candidates and of voters. Let $m \ge 3$ and
assume
$$\alpha_2 \ge \frac{1}{m - 1} \sum_{l \ne 2} \alpha_l,$$
the sum over the positions $l = 1, \dots, m$ other than $2$. Then:

1. for every number of voters $n$ that is a positive multiple of $m - 1$, there are a cardinal
   profile `u` for $m$ candidates and $n$ voters in which every voter's utilities have the same
   sum $K \ge 1$, a ranking profile `P` derived from `u`, and a candidate `c` in the winner set of
   `F` at `P`, such that `c` has total utility $0$, every other candidate has total utility
   $n / (m - 1)$, and $n / (m - 1) > 0$;
2. for every such $n$, the distortion of `F` with $m$ candidates and $n$ voters is $\infty$;
3. `F` has unbounded distortion.

Source: derived here, for Proposition 2 of A. D. Procaccia and J. S. Rosenschein, "The Distortion
of Cardinal Preferences in Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture
Notes in Artificial Intelligence 4149, Springer, 2006, 317–331 (the version read: the published
version, on A. D. Procaccia's page), which is stated there for a scoring protocol whose score
vector, with no number type fixed, satisfies the hypothesis for some $m$, under the paper's
standing assumption $m \ge 3$ (Section 2); parts 1 and 2 are the construction of its proof, in
which each candidate other than one gets a block of $n / (m - 1)$ voters with utility $1$ for it,
and that one candidate is ranked second on every ballot. -/
theorem hasUnboundedDistortion_scoringRule (α : ℕ → ℤ) {m : ℕ} (hm : 3 ≤ m)
    (hα : 1 / ((m : ℚ) - 1) * ∑ l ∈ (Finset.Icc 1 m).erase 2, (α l : ℚ) ≤ α 2) :
    (∀ n, 0 < n → m - 1 ∣ n →
      ∃ (u : CardinalProfile (Fin m) (Fin n)) (P : Profile (Fin m) (Fin n)) (c : Fin m),
        (∃ K, 1 ≤ K ∧ ∀ i, ∑ j, u i j = K) ∧ IsDerived u P ∧ c ∈ scoringRule α P ∧
          totalUtility u c = 0 ∧ (∀ j, j ≠ c → totalUtility u j = n / (m - 1)) ∧
            0 < n / (m - 1)) ∧
      (∀ n, 0 < n → m - 1 ∣ n →
        distortion (scoringRule α : Profile (Fin m) (Fin n) → Finset (Fin m)) = ⊤) ∧
        HasUnboundedDistortion fun _ _ => scoringRule α := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
  have hm1 : q + 2 - 1 = q + 1 := by omega
  -- the hypothesis on the scores, in integers over the `0`-based positions
  have hS : ∑ y : Fin (q + 2), α (y + 1) - α 2 ≤ (q + 1) * α 2 := by
    have h2 : 2 ∈ Finset.Icc 1 (q + 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [Finset.sum_erase_eq_sub h2, sum_Icc_one_eq_sum_fin] at hα
    have hpos : (0 : ℚ) < ((q + 2 : ℕ) : ℚ) - 1 := by push_cast; linarith
    rw [one_div, inv_mul_le_iff₀ hpos] at hα
    have : ((∑ y : Fin (q + 2), α (y + 1) - α 2 : ℤ) : ℚ) ≤ (((q + 1) * α 2 : ℤ) : ℚ) := by
      push_cast at hα ⊢
      linarith
    exact_mod_cast this
  have h1 : ∀ n, 0 < n → q + 2 - 1 ∣ n →
      ∃ (u : CardinalProfile (Fin (q + 2)) (Fin n)) (P : Profile (Fin (q + 2)) (Fin n))
        (c : Fin (q + 2)), (∃ K, 1 ≤ K ∧ ∀ i, ∑ j, u i j = K) ∧ IsDerived u P ∧
          c ∈ scoringRule α P ∧ totalUtility u c = 0 ∧
            (∀ j, j ≠ c → totalUtility u j = n / (q + 2 - 1)) ∧ 0 < n / (q + 2 - 1) := by
    intro n hn hdiv
    rw [hm1] at hdiv ⊢
    obtain ⟨d, rfl⟩ := hdiv
    have hd : 0 < d := Nat.pos_of_mul_pos_left hn
    have hnd : (q + 1) * d / (q + 1) = d := Nat.mul_div_cancel_left d (Nat.succ_pos q)
    refine ⟨secondPlaceUtility q d, secondPlaceProfile q d, 0, ⟨1, le_rfl, fun i => ?_⟩,
      isDerived_secondPlace q d, mem_scoringRule_secondPlace α hS,
      totalUtility_secondPlace_zero q d, fun j hj => ?_, by rw [hnd]; exact hd⟩
    · simp [secondPlaceUtility]
    · obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 hj
      rw [totalUtility_secondPlace_succ, hnd]
  have h2 : ∀ n, 0 < n → q + 2 - 1 ∣ n →
      distortion (scoringRule α : Profile (Fin (q + 2)) (Fin n) → Finset (Fin (q + 2))) = ⊤ := by
    intro n hn hdiv
    obtain ⟨u, P, c, ⟨K, hK, hsum⟩, hP, hc, hc0, hother, hpos⟩ := h1 n hn hdiv
    obtain ⟨j, hj⟩ := exists_ne c
    exact distortion_eq_top_of_mem hK hsum hP hc hc0 (j := j) (by rw [hother j hj]; exact hpos)
  exact ⟨h1, h2, ⟨q + 2, infinite_setOf_lt_of_eq_top (by omega) h2⟩⟩

private lemma sum_Icc_one_cast (m : ℕ) : ∑ l ∈ Finset.Icc 1 m, (l : ℚ) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- The Borda scores `m - l` satisfy the hypothesis of Proposition 2 for `m ≥ 3`. -/
private lemma borda_hypothesis {m : ℕ} (hm : 3 ≤ m) :
    1 / ((m : ℚ) - 1) * ∑ l ∈ (Finset.Icc 1 m).erase 2, (((m : ℤ) - l : ℤ) : ℚ) ≤
      (((m : ℤ) - 2 : ℤ) : ℚ) := by
  have h2 : 2 ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  rw [Finset.sum_erase_eq_sub h2]
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, sum_Icc_one_cast, nsmul_eq_mul,
    Nat.add_sub_cancel]
  have hx : (3 : ℚ) ≤ m := by exact_mod_cast hm
  rw [one_div, inv_mul_le_iff₀ (by linarith)]
  nlinarith

/-- The veto scores, `1` for the positions `l < m` and `0` for the last one, satisfy the
hypothesis of Proposition 2 for `m ≥ 3`. -/
private lemma veto_hypothesis {m : ℕ} (hm : 3 ≤ m) :
    1 / ((m : ℚ) - 1) * ∑ l ∈ (Finset.Icc 1 m).erase 2, ((if l < m then 1 else 0 : ℤ) : ℚ) ≤
      ((if 2 < m then 1 else 0 : ℤ) : ℚ) := by
  simp only [show 2 < m by omega, ↓reduceIte]
  have hcard : ((Finset.Icc 1 m).erase 2).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨by omega, by omega⟩), Nat.card_Icc]
    omega
  have hle : ∑ l ∈ (Finset.Icc 1 m).erase 2, ((if l < m then 1 else 0 : ℤ) : ℚ) ≤ (m : ℚ) - 1 := by
    calc ∑ l ∈ (Finset.Icc 1 m).erase 2, ((if l < m then 1 else 0 : ℤ) : ℚ)
        ≤ ∑ _l ∈ (Finset.Icc 1 m).erase 2, (1 : ℚ) :=
          Finset.sum_le_sum fun l _ => by split_ifs <;> norm_num
      _ = (m : ℚ) - 1 := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega),
            Nat.cast_one]
  have hx : (3 : ℚ) ≤ m := by exact_mod_cast hm
  rw [one_div, inv_mul_le_iff₀ (by linarith), Int.cast_one, mul_one]
  exact hle

private lemma bordaRule_fin (m n : ℕ) :
    (bordaRule : Profile (Fin m) (Fin n) → Finset (Fin m)) = scoringRule fun l => (m : ℤ) - l := by
  simp only [bordaRule, Fintype.card_fin]

private lemma vetoRule_fin (m n : ℕ) :
    (vetoRule : Profile (Fin m) (Fin n) → Finset (Fin m)) =
      scoringRule fun l => if l < m then 1 else 0 := by
  simp only [vetoRule, Fintype.card_fin]

/-- **Unbounded distortion of the Borda and veto rules.** Let `bordaRule` be the Borda rule, with
scores $\alpha_l = m - l$, and `vetoRule` the veto rule, with scores
$\alpha_1 = \dots = \alpha_{m-1} = 1$ and $\alpha_m = 0$, for every number $m$ of candidates and
every number of voters. Then:

1. for every $m \ge 3$ and every natural number $k$, the distortion of the Borda rule with $m$
   candidates and $n$ voters exceeds $k$ for infinitely many $n$, and the distortion of the veto
   rule with $m$ candidates and $n$ voters exceeds $k$ for infinitely many $n$;
2. the Borda rule has unbounded distortion;
3. the veto rule has unbounded distortion.

Source: derived here, for Corollary 1 of A. D. Procaccia and J. S. Rosenschein, "The Distortion
of Cardinal Preferences in Voting", in *Cooperative Information Agents X* (CIA 2006), Lecture
Notes in Artificial Intelligence 4149, Springer, 2006, 317–331 (the version read: the published
version, on A. D. Procaccia's page), which is stated there, without proof, as a consequence of
Proposition 2 under the paper's standing assumption $m \ge 3$ (Section 2); the check that both
score vectors satisfy the hypothesis of Proposition 2 for every $m \ge 3$ is derived here. -/
theorem hasUnboundedDistortion_bordaRule_vetoRule :
    (∀ m, 3 ≤ m → ∀ k : ℕ,
      {n | (k : ℝ≥0∞) <
          distortion (bordaRule : Profile (Fin m) (Fin n) → Finset (Fin m))}.Infinite ∧
        {n | (k : ℝ≥0∞) <
          distortion (vetoRule : Profile (Fin m) (Fin n) → Finset (Fin m))}.Infinite) ∧
      HasUnboundedDistortion (fun _ _ => bordaRule) ∧
        HasUnboundedDistortion (fun _ _ => vetoRule) := by
  have key : ∀ m, 3 ≤ m → ∀ k : ℕ,
      {n | (k : ℝ≥0∞) <
          distortion (bordaRule : Profile (Fin m) (Fin n) → Finset (Fin m))}.Infinite ∧
        {n | (k : ℝ≥0∞) <
          distortion (vetoRule : Profile (Fin m) (Fin n) → Finset (Fin m))}.Infinite := by
    intro m hm k
    have hB := (hasUnboundedDistortion_scoringRule (fun l => (m : ℤ) - l) hm
      (borda_hypothesis hm)).2.1
    have hV := (hasUnboundedDistortion_scoringRule (fun l => if l < m then 1 else 0) hm
      (veto_hypothesis hm)).2.1
    refine ⟨infinite_setOf_lt_of_eq_top (by omega : 0 < m - 1) (fun n hn hd => ?_) k,
      infinite_setOf_lt_of_eq_top (by omega : 0 < m - 1) (fun n hn hd => ?_) k⟩
    · rw [bordaRule_fin]
      exact hB n hn hd
    · rw [vetoRule_fin]
      exact hV n hn hd
  exact ⟨key, ⟨3, fun k => (key 3 le_rfl k).1⟩, ⟨3, fun k => (key 3 le_rfl k).2⟩⟩

end LowerBounds

end MathlibExt.GameTheory.SocialChoice.Distortion
