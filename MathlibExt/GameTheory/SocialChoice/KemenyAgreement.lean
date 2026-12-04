/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.CondorcetConsistency
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Nat.Choose.Basic

/-!
# Kemeny rankings: pairwise agreement and reinforcement

For strict rankings `r s` of a finite set of `m` alternatives, `pairAgreement r s` counts the
pairs of alternatives on which `r` and `s` agree. It is defined directly, as the ordered pairs
`(x, y)` with `x` above `y` in both rankings, so each agreeing unordered pair counts once. The
landed `kendallTau r s` counts the disagreeing pairs the same way, and the two counts are
complementary: `kendallTau r s + pairAgreement r s = m.choose 2`
(`kendallTau_add_pairAgreement`).

Summed over a profile of `n` ballots, the Kemeny agreement score `kemenyAgreement P r` and the
landed Kemeny score `kemenyScore P r` add up to `n * m.choose 2`
(`kemenyScore_add_kemenyAgreement`). Hence a ranking minimizes the Kemeny score exactly when it
maximizes the agreement score (`isKemenyRanking_iff_forall_kemenyAgreement_le`): Kemeny's rule
scores each ranking out of `n * m.choose 2`. The agreement score is the sum, over the pairs
`x` above `y` in `r`, of the number of voters who rank `x` above `y`
(`kemenyAgreement_eq_sum_card_supporters`).

The Kemeny score of a union of disjoint electorates is the sum of the two scores
(`kemenyScore_sumElim`, `kemenyScore_restrict_union`). Consequently, when the two profiles
have a common Kemeny ranking, the Kemeny rankings of the combined profile are exactly the
rankings that are Kemeny for both parts (`kemenyRankings_sumElim`,
`kemenyRankings_restrict_union`): Kemeny's rule satisfies reinforcement as a rule that outputs
rankings. Without a common optimum, only the inclusion of the intersection holds
(`kemenyRankings_inter_subset_sumElim`). The statements concern sets of optimal rankings, not
the winners obtained by projecting them to their top alternatives.

## Main definitions

* `pairAgreement r s`: the number of pairs of alternatives on which `r` and `s` agree.
* `kemenyAgreement P r`: the summed pair agreement of `r` with the ballots of `P`.
* `kemenyRankings P`: the set of Kemeny rankings of `P`.

## Main results

* `card_filter_lt_eq_choose_two`: a strict ranking of `m` alternatives has `m.choose 2`
  ordered pairs `x` above `y`.
* `kendallTau_add_pairAgreement`, `kemenyScore_add_kemenyAgreement`: the complements.
* `isKemenyRanking_iff_forall_kemenyAgreement_le`: minimizers of the Kemeny score are the
  maximizers of the agreement score.
* `kendallTau_eq_zero_iff`, `pairAgreement_eq_choose_two_iff`: distance zero, or full
  agreement, means equal rankings.
* `kendallTau_add_kendallTau_of_reverse`: a ranking and its reversal are at total distance
  `m.choose 2` from every ranking.
* `kemenyRankings_sumElim`, `kemenyRankings_restrict_union`: reinforcement.
* `lt_of_mem_kemenyRankings_inter_of_isCondorcetWinner`: a Condorcet winner of the combined
  profile is ranked first by every common Kemeny ranking.

## References

* W. S. Zwicker, *Introduction to the theory of voting*, chapter 2 of F. Brandt, V. Conitzer,
  U. Endriss, J. Lang and A. D. Procaccia (eds.), *Handbook of Computational Social Choice*,
  Cambridge University Press, 2016, §§2.6–2.7.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice

open MathlibExt.Order
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open scoped BigOperators

variable {Alt : Type*} [Fintype Alt]

open Classical in
/-- Pairwise agreement of two strict rankings: the number of ordered pairs `(x, y)` with `x`
ranked above `y` in both. Each agreeing unordered pair `{x, y}` counts once, through the
orientation the two rankings share. -/
noncomputable def pairAgreement (r s : StrictTotalOrder Alt) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Alt × Alt => r.lt p.1 p.2 ∧ s.lt p.1 p.2).card

open Classical in
/-- A strict ranking of `m` alternatives ranks `x` above `y` for exactly `m.choose 2` ordered
pairs `(x, y)`: one orientation of each unordered pair of distinct alternatives. -/
theorem card_filter_lt_eq_choose_two (r : StrictTotalOrder Alt) :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Alt × Alt => r.lt p.1 p.2).card =
      (Fintype.card Alt).choose 2 := by
  set A := (Finset.univ ×ˢ Finset.univ).filter fun p : Alt × Alt => r.lt p.1 p.2 with hA
  set B := (Finset.univ ×ˢ Finset.univ).filter fun p : Alt × Alt => r.lt p.2 p.1 with hB
  have hswap : B.card = A.card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp
      simp only [hA, hB, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp ⊢
      exact hp
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro q hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [hA, hB, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hq ⊢
      exact hq
  have hunion : (Finset.univ : Finset Alt).offDiag = A ∪ B := by
    ext ⟨x, y⟩
    simp only [hA, hB, Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · exact r.total
    · rintro (h | h) rfl <;> exact r.irrefl _ h
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [hA, hB, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hpA hpB
    exact r.irrefl _ (r.trans hpA hpB)
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [← hunion, Finset.offDiag_card, Finset.card_univ, hswap] at hcard
  rw [Nat.choose_two_right, Nat.mul_sub_one]
  omega

/-- **Complement of the Kendall tau distance.** Two strict rankings of `m` alternatives agree on
`m.choose 2 - kendallTau r s` pairs: every unordered pair of distinct alternatives is either a
disagreement or an agreement, and is counted once. -/
theorem kendallTau_add_pairAgreement [DecidableEq Alt] (r s : StrictTotalOrder Alt) :
    kendallTau r s + pairAgreement r s = (Fintype.card Alt).choose 2 := by
  classical
  set A := (Finset.univ ×ˢ Finset.univ).filter fun p : Alt × Alt => r.lt p.1 p.2 with hA
  have hdis : kendallTau r s = (A.filter fun p => ¬ s.lt p.1 p.2).card := by
    unfold kendallTau
    congr 1
    ext ⟨x, y⟩
    simp only [hA, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, hs⟩
      exact ⟨hr, fun h => s.irrefl x (s.trans h hs)⟩
    · rintro ⟨hr, hs⟩
      have hxy : x ≠ y := by
        rintro rfl
        exact r.irrefl x hr
      exact ⟨hr, (s.total hxy).resolve_left hs⟩
  have hagr : pairAgreement r s = (A.filter fun p => s.lt p.1 p.2).card := by
    unfold pairAgreement
    congr 1
    ext p
    simp only [hA, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  rw [hdis, hagr, add_comm, Finset.card_filter_add_card_filter_not, hA,
    card_filter_lt_eq_choose_two]

/-- Pairwise agreement is symmetric. -/
theorem pairAgreement_comm (r s : StrictTotalOrder Alt) :
    pairAgreement r s = pairAgreement s r := by
  classical
  have h₁ := kendallTau_add_pairAgreement r s
  have h₂ := kendallTau_add_pairAgreement s r
  rw [kendallTau_comm] at h₁
  omega

/-- A ranking agrees with itself on all `m.choose 2` pairs. -/
theorem pairAgreement_self (r : StrictTotalOrder Alt) :
    pairAgreement r r = (Fintype.card Alt).choose 2 := by
  classical
  have h := kendallTau_add_pairAgreement r r
  rw [kendallTau_self, zero_add] at h
  exact h

/-- Pairwise agreement is at most `m.choose 2`. -/
theorem pairAgreement_le (r s : StrictTotalOrder Alt) :
    pairAgreement r s ≤ (Fintype.card Alt).choose 2 := by
  classical
  have h := kendallTau_add_pairAgreement r s
  omega

/-- Kendall tau distance zero means equal rankings. -/
theorem kendallTau_eq_zero_iff [DecidableEq Alt] {r s : StrictTotalOrder Alt} :
    kendallTau r s = 0 ↔ r = s := by
  constructor
  · intro h
    have hnot : ∀ x y, r.lt x y → s.lt y x → False := by
      intro x y hr hs
      classical
      have hmem : (x, y) ∈ (Finset.univ ×ˢ Finset.univ).filter
          fun p : Alt × Alt => r.lt p.1 p.2 ∧ s.lt p.2 p.1 := by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hr, hs⟩
      have hpos : 0 < kendallTau r s := by
        unfold kendallTau
        convert Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    ext x y
    constructor
    · intro hr
      have hxy : x ≠ y := by
        rintro rfl
        exact r.irrefl x hr
      exact (s.total hxy).resolve_right (hnot x y hr)
    · intro hs
      have hxy : x ≠ y := by
        rintro rfl
        exact s.irrefl x hs
      exact (r.total hxy).resolve_right fun hr => hnot y x hr hs
  · rintro rfl
    exact kendallTau_self r

/-- Full agreement, on all `m.choose 2` pairs, means equal rankings. -/
theorem pairAgreement_eq_choose_two_iff {r s : StrictTotalOrder Alt} :
    pairAgreement r s = (Fintype.card Alt).choose 2 ↔ r = s := by
  classical
  rw [← kendallTau_eq_zero_iff]
  have h := kendallTau_add_pairAgreement r s
  omega

/-- The distance from the reversal `r'` of `r` is the agreement with `r`. -/
theorem kendallTau_eq_pairAgreement_of_reverse [DecidableEq Alt] {r r' : StrictTotalOrder Alt}
    (hrev : ∀ x y, r'.lt x y ↔ r.lt y x) (s : StrictTotalOrder Alt) :
    kendallTau r' s = pairAgreement s r := by
  classical
  rw [kendallTau_comm]
  unfold kendallTau pairAgreement
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, hrev]

/-- **Opposite ballots.** A ranking `r` and its reversal `r'` are at total Kendall tau distance
`m.choose 2` from every ranking `s`, so in the profile of the two ballots every ranking has the
same Kemeny score. -/
theorem kendallTau_add_kendallTau_of_reverse [DecidableEq Alt] {r r' : StrictTotalOrder Alt}
    (hrev : ∀ x y, r'.lt x y ↔ r.lt y x) (s : StrictTotalOrder Alt) :
    kendallTau r s + kendallTau r' s = (Fintype.card Alt).choose 2 := by
  rw [kendallTau_eq_pairAgreement_of_reverse hrev, pairAgreement_comm]
  exact kendallTau_add_pairAgreement r s

variable {Voter : Type*}

/-- Kemeny agreement score of a ranking `r`: the summed pairwise agreement of `r` with the
ballots. -/
noncomputable def kemenyAgreement [Fintype Voter] (P : Profile Alt Voter)
    (r : StrictTotalOrder Alt) : ℕ :=
  ∑ i, pairAgreement (P i) r

/-- **Pairwise scoring.** The Kemeny agreement score of `r` sums, over the ordered pairs `x`
above `y` in `r`, the number of voters who rank `x` above `y`. -/
theorem kemenyAgreement_eq_sum_card_supporters [Fintype Voter] (P : Profile Alt Voter)
    (r : StrictTotalOrder Alt) :
    open Classical in
    kemenyAgreement P r =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Alt × Alt => r.lt p.1 p.2),
        (CondorcetCycle.supporters P p.1 p.2).card := by
  classical
  set A := (Finset.univ ×ˢ Finset.univ).filter fun p : Alt × Alt => r.lt p.1 p.2 with hA
  have hvoter : ∀ i, pairAgreement (P i) r = ∑ p ∈ A, if (P i).lt p.1 p.2 then 1 else 0 := by
    intro i
    rw [Finset.sum_boole, Nat.cast_id]
    unfold pairAgreement
    congr 1
    ext p
    simp only [hA, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact and_comm
  unfold kemenyAgreement
  simp only [hvoter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_boole, Nat.cast_id]
  unfold CondorcetCycle.supporters
  congr 1

variable [DecidableEq Alt]

/-- **Kemeny score out of `n * m.choose 2`.** With `n` voters and `m` alternatives, the Kemeny
score and the Kemeny agreement score of a ranking add up to `n * m.choose 2`. -/
theorem kemenyScore_add_kemenyAgreement [Fintype Voter] (P : Profile Alt Voter)
    (r : StrictTotalOrder Alt) :
    kemenyScore P r + kemenyAgreement P r =
      Fintype.card Voter * (Fintype.card Alt).choose 2 := by
  unfold kemenyScore kemenyAgreement
  rw [← Finset.sum_add_distrib]
  simp only [kendallTau_add_pairAgreement, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Kemeny rankings maximize agreement.** A ranking minimizes the Kemeny score exactly when it
maximizes the Kemeny agreement score. -/
theorem isKemenyRanking_iff_forall_kemenyAgreement_le [Fintype Voter] (P : Profile Alt Voter)
    (r : StrictTotalOrder Alt) :
    IsKemenyRanking P r ↔ ∀ s, kemenyAgreement P s ≤ kemenyAgreement P r := by
  have hr := kemenyScore_add_kemenyAgreement P r
  constructor
  · intro h s
    have hs := kemenyScore_add_kemenyAgreement P s
    have := h s
    omega
  · intro h s
    have hs := kemenyScore_add_kemenyAgreement P s
    have := h s
    omega

/-- The set of Kemeny rankings of a profile. -/
def kemenyRankings [Fintype Voter] (P : Profile Alt Voter) : Set (StrictTotalOrder Alt) :=
  {r | IsKemenyRanking P r}

/-- Every finite profile has a Kemeny ranking. -/
theorem kemenyRankings_nonempty [Fintype Voter] (P : Profile Alt Voter) :
    (kemenyRankings P).Nonempty :=
  exists_isKemenyRanking P

/-- Rankings optimal for both terms of a sum are exactly the optimal rankings of the sum, when
some ranking is optimal for both. -/
private theorem setOf_forall_add_le {X : Type*} {f g : X → ℕ}
    (hcommon : ∃ x₀, (∀ y, f x₀ ≤ f y) ∧ ∀ y, g x₀ ≤ g y) :
    {x | ∀ y, f x + g x ≤ f y + g y} = {x | ∀ y, f x ≤ f y} ∩ {x | ∀ y, g x ≤ g y} := by
  obtain ⟨x₀, hf₀, hg₀⟩ := hcommon
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h
    have h₀ := h x₀
    have hfx := hf₀ x
    have hgx := hg₀ x
    refine ⟨fun y => ?_, fun y => ?_⟩
    · have := hf₀ y
      omega
    · have := hg₀ y
      omega
  · rintro ⟨hf, hg⟩ y
    exact Nat.add_le_add (hf y) (hg y)

section SumElectorate

variable {Voter' : Type*} [Fintype Voter] [Fintype Voter']

/-- **Score additivity.** The Kemeny score for the union of two disjoint electorates, the voters
of `P` and the voters of `Q`, is the sum of the two Kemeny scores. -/
theorem kemenyScore_sumElim (P : Profile Alt Voter) (Q : Profile Alt Voter')
    (r : StrictTotalOrder Alt) :
    kemenyScore (Sum.elim P Q) r = kemenyScore P r + kemenyScore Q r := by
  unfold kemenyScore
  rw [Fintype.sum_sum_type]
  rfl

/-- A ranking that is Kemeny for both electorates is Kemeny for their union. -/
theorem kemenyRankings_inter_subset_sumElim (P : Profile Alt Voter) (Q : Profile Alt Voter') :
    kemenyRankings P ∩ kemenyRankings Q ⊆ kemenyRankings (Sum.elim P Q) := by
  rintro r ⟨hP, hQ⟩ s
  rw [kemenyScore_sumElim, kemenyScore_sumElim]
  exact Nat.add_le_add (hP s) (hQ s)

/-- **Kemeny reinforcement.** If two profiles on disjoint electorates have a common Kemeny
ranking, then the Kemeny rankings of the combined profile are exactly the rankings that are
Kemeny for both profiles. -/
theorem kemenyRankings_sumElim (P : Profile Alt Voter) (Q : Profile Alt Voter')
    (hcommon : (kemenyRankings P ∩ kemenyRankings Q).Nonempty) :
    kemenyRankings (Sum.elim P Q) = kemenyRankings P ∩ kemenyRankings Q := by
  obtain ⟨r₀, hP, hQ⟩ := hcommon
  have h := setOf_forall_add_le (f := kemenyScore P) (g := kemenyScore Q) ⟨r₀, hP, hQ⟩
  unfold kemenyRankings IsKemenyRanking
  simp only [kemenyScore_sumElim]
  exact h

/-- A Condorcet winner of the combined profile is ranked above every other alternative by every
common Kemeny ranking of the two parts. -/
theorem lt_of_mem_kemenyRankings_inter_of_isCondorcetWinner (P : Profile Alt Voter)
    (Q : Profile Alt Voter') {a : Alt} (ha : IsCondorcetWinner (Sum.elim P Q) a)
    {r : StrictTotalOrder Alt} (hr : r ∈ kemenyRankings P ∩ kemenyRankings Q) (b : Alt)
    (hb : b ≠ a) : r.lt a b :=
  isKemenyRanking_top_of_isCondorcetWinner _ ha
    (kemenyRankings_inter_subset_sumElim P Q hr) b hb

end SumElectorate

section FinsetElectorate

variable [DecidableEq Voter]

/-- **Score additivity for voter sets.** For disjoint finite sets `S` and `T` of voters, the
Kemeny score of the voters in `S ∪ T` is the sum of the Kemeny scores of the voters in `S` and of
the voters in `T`. -/
theorem kemenyScore_restrict_union (P : Profile Alt Voter) {S T : Finset Voter}
    (hST : Disjoint S T) (r : StrictTotalOrder Alt) :
    kemenyScore (fun i : ↥(S ∪ T) => P i) r =
      kemenyScore (fun i : ↥S => P i) r + kemenyScore (fun i : ↥T => P i) r := by
  unfold kemenyScore
  rw [Finset.sum_coe_sort (S ∪ T) (fun i => kendallTau (P i) r),
    Finset.sum_coe_sort S (fun i => kendallTau (P i) r),
    Finset.sum_coe_sort T (fun i => kendallTau (P i) r), Finset.sum_union hST]

/-- **Kemeny reinforcement for voter sets.** For disjoint finite sets `S` and `T` of voters whose
restricted profiles have a common Kemeny ranking, the Kemeny rankings of the voters in `S ∪ T`
are exactly the rankings that are Kemeny for both `S` and `T`. -/
theorem kemenyRankings_restrict_union (P : Profile Alt Voter) {S T : Finset Voter}
    (hST : Disjoint S T)
    (hcommon : (kemenyRankings (fun i : ↥S => P i) ∩
      kemenyRankings (fun i : ↥T => P i)).Nonempty) :
    kemenyRankings (fun i : ↥(S ∪ T) => P i) =
      kemenyRankings (fun i : ↥S => P i) ∩ kemenyRankings (fun i : ↥T => P i) := by
  obtain ⟨r₀, hS, hT⟩ := hcommon
  have h := setOf_forall_add_le (f := kemenyScore fun i : ↥S => P i)
    (g := kemenyScore fun i : ↥T => P i) ⟨r₀, hS, hT⟩
  unfold kemenyRankings IsKemenyRanking
  simp only [kemenyScore_restrict_union P hST]
  exact h

end FinsetElectorate

end MathlibExt.GameTheory.SocialChoice
