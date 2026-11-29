/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.MayMajority
public import MathlibExt.GameTheory.SocialChoice.VotingRules
public import Mathlib.Algebra.Ring.Parity

/-!
# Independence of May's conditions, and May's theorem for strict profiles

`may_majority_iff` characterizes simple majority decision between two alternatives, for a
finite electorate, by anonymity, neutrality and positive responsiveness, with positive
responsiveness in a form that raises several votes at once. This file names the three
conditions, with positive responsiveness in May's single-voter form (Condition IV), proves
the two forms equivalent and
restates May's theorem with the named conditions (`eq_majority_iff`).

The conditions are independent when there are at least two voters. Following May, each of
three rules satisfies two of them and
violates the third: plural voting, which counts one voter twice, is not anonymous; the
two-thirds majority rule is not neutral; reversed majority is not positively responsive.

Finally, the votes are connected with the strict profiles `ArrowWanted.Profile`. On two
distinct alternatives `a` and `b`, a strict profile gives each voter the vote `1` (it prefers
`a` to `b`) or `-1` (it prefers `b` to `a`); indifference cannot occur. Simple majority on
these votes is the pairwise majority relation `CondorcetCycle.MajorityPrefers`, and the sum
of the votes is `netPreference`. When `a ≠ b` and `a`, `b` are the only alternatives, strict
profiles correspond exactly to the vote profiles without `0`.

## Main statements

* `isPositivelyResponsive_iff`: May's single-voter positive responsiveness is equivalent to the
  form used by `may_majority_iff`.
* `eq_majority_iff`: May's theorem with the named conditions.
* `not_isAnonymous_pluralVoting`, `not_isNeutral_twoThirds`,
  `not_isPositivelyResponsive_reversedMajority`, with the two conditions each rule satisfies:
  independence of the conditions.
* `majority_pairVotes_eq_one_iff`, `eq_one_iff_majorityPrefers`, `pairVotes_injective`,
  `exists_pairVotes_eq`: the strict-profile case.

## References

* Kenneth O. May, *A Set of Independent Necessary and Sufficient Conditions for Simple Majority
  Decision*, Econometrica **20**(4) (1952), 680–684. Conditions II–IV and the Theorem,
  pp. 681–682; the independence examples (II)–(IV), p. 683.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.May

open scoped BigOperators

local notation "Vote" => Set.Icc (-1 : ℤ) 1

variable {Voter : Type*}

/-- The decision `-1`, `0` or `1` according as the integer `x` is negative, zero or positive. -/
def signVote (x : ℤ) : Vote :=
  ⟨Int.sign x, by rcases Int.sign_trichotomy x with h | h | h <;> simp [h]⟩

/-- **Simple majority decision.** The decision is `-1`, `0` or `1` according as the sum of the
votes, `N(1) - N(-1)`, is negative, zero or positive. -/
def majority [Fintype Voter] (p : Voter → Vote) : Vote :=
  signVote (∑ i, (p i : ℤ))

/-- The profile with every vote reversed: `1` and `-1` are exchanged and `0` is kept. -/
def reverseVotes (p : Voter → Vote) : Voter → Vote :=
  fun i => ⟨-(p i : ℤ), Int.neg_le_neg (p i).2.2,
    by simpa only [Int.neg_neg] using Int.neg_le_neg (p i).2.1⟩

/-- **Anonymity** (May's Condition II). The decision is a symmetric function of the votes: no
permutation of the voters changes it. -/
def IsAnonymous (D : (Voter → Vote) → Vote) : Prop :=
  ∀ (p : Voter → Vote) (σ : Equiv.Perm Voter), D (p ∘ σ) = D p

/-- **Neutrality** (May's Condition III). Reversing every vote reverses the decision. -/
def IsNeutral (D : (Voter → Vote) → Vote) : Prop :=
  ∀ p : Voter → Vote, (D (reverseVotes p) : ℤ) = -(D p : ℤ)

/-- **Positive responsiveness** (May's Condition IV). If the decision at `p` is `0` or `1`, and
`q` differs from `p` only in that the vote of a single voter `i₀` is higher, then the decision
at `q` is `1`. -/
def IsPositivelyResponsive (D : (Voter → Vote) → Vote) : Prop :=
  ∀ (p q : Voter → Vote) (i₀ : Voter), 0 ≤ (D p : ℤ) → (∀ i, i ≠ i₀ → q i = p i) →
    (p i₀ : ℤ) < (q i₀ : ℤ) → (D q : ℤ) = 1

private theorem coe_majority {Voter : Type*} [Fintype Voter] (r : Voter → Vote) :
    (majority r : ℤ) = Int.sign (∑ i, (r i : ℤ)) := rfl

private theorem coe_reverseVotes {Voter : Type*} (r : Voter → Vote) (i : Voter) :
    (reverseVotes r i : ℤ) = -(r i : ℤ) := rfl

private theorem card_filter_comp_perm {Voter : Type*} [Fintype Voter] (f : Voter → ℤ)
    (σ : Equiv.Perm Voter) (v : ℤ) :
    (Finset.univ.filter fun i => f (σ i) = v).card =
      (Finset.univ.filter fun i => f i = v).card := by
  apply Finset.card_bij (fun a _ => σ a)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ h
    exact σ.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show f (σ (σ.symm b)) = v
    rw [σ.apply_symm_apply]
    exact hb

private theorem pr_key {Voter : Type*} [Fintype Voter] (D : (Voter → Vote) → Vote)
    (q : Voter → Vote) (hSingle : IsPositivelyResponsive D) (n : ℕ) :
    ∀ (p' : Voter → Vote), 0 ≤ (D p' : ℤ) → (∀ i, (p' i : ℤ) ≤ (q i : ℤ)) →
      (Finset.univ.filter fun i => (p' i : ℤ) < (q i : ℤ)).card ≤ n →
      (∃ i, (p' i : ℤ) < (q i : ℤ)) → (D q : ℤ) = 1 := by
  classical
  induction n with
  | zero =>
    intro p' hp' hle' hcard hex'
    exfalso
    have h0 : (Finset.univ.filter fun i => (p' i : ℤ) < (q i : ℤ)) = ∅ := by
      rw [← Finset.card_eq_zero]
      omega
    obtain ⟨i, hi⟩ := hex'
    have hmem : i ∈ Finset.univ.filter (fun i => (p' i : ℤ) < (q i : ℤ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [h0] at hmem
    exact Finset.notMem_empty i hmem
  | succ n ih =>
    intro p' hp' hle' hcard hex'
    obtain ⟨i₀, hi₀⟩ := hex'
    set r : Voter → Vote := Function.update p' i₀ (q i₀) with hr
    have hr0 : r i₀ = q i₀ := by
      rw [hr]
      exact Function.update_self _ _ _
    have hreq : ∀ i, i ≠ i₀ → r i = p' i := by
      intro i hi
      rw [hr]
      exact Function.update_of_ne hi _ _
    have hstep : (p' i₀ : ℤ) < (r i₀ : ℤ) := by
      rw [hr0]
      exact hi₀
    have hDr : (D r : ℤ) = 1 := hSingle p' r i₀ hp' hreq hstep
    by_cases heq : r = q
    · rw [heq] at hDr
      exact hDr
    · have hne : ∃ i, r i ≠ q i := Function.ne_iff.mp heq
      have hle'' : ∀ i, (r i : ℤ) ≤ (q i : ℤ) := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          rw [hr0]
        · rw [hreq i hi]
          exact hle' i
      have hex'' : ∃ i, (r i : ℤ) < (q i : ℤ) := by
        obtain ⟨i, hi⟩ := hne
        refine ⟨i, ?_⟩
        have hle_i := hle'' i
        have hne' : (r i : ℤ) ≠ (q i : ℤ) := fun h => hi (Subtype.ext h)
        omega
      have hmemB : i₀ ∈ Finset.univ.filter (fun i => (p' i : ℤ) < (q i : ℤ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
      have hmemA : i₀ ∉ Finset.univ.filter (fun i => (r i : ℤ) < (q i : ℤ)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hr0]
        exact lt_irrefl _
      have hsub : Finset.univ.filter (fun i => (r i : ℤ) < (q i : ℤ))
          ⊂ Finset.univ.filter (fun i => (p' i : ℤ) < (q i : ℤ)) := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases hii : i = i₀
          · subst hii
            rw [hr0] at hi
            exact absurd hi (lt_irrefl _)
          · rw [hreq i hii] at hi
            exact hi
        · intro hcon
          rw [hcon] at hmemA
          exact hmemA hmemB
      have hlt : (Finset.univ.filter fun i => (r i : ℤ) < (q i : ℤ)).card
          < (Finset.univ.filter fun i => (p' i : ℤ) < (q i : ℤ)).card :=
        Finset.card_lt_card hsub
      have hDr0 : 0 ≤ (D r : ℤ) := by omega
      exact ih r hDr0 hle'' (by omega) hex''

/-- May's single-voter positive responsiveness is equivalent, for finitely many voters, to
the form used by `may_majority_iff`: if the decision at `p` is `0` or `1`, and `q` raises at
least one vote of `p` and lowers none, then the decision at `q` is `1`. -/
theorem isPositivelyResponsive_iff [Finite Voter] (D : (Voter → Vote) → Vote) :
    IsPositivelyResponsive D ↔ ∀ p q : Voter → Vote, 0 ≤ (D p : ℤ) →
      (∀ i, (p i : ℤ) ≤ (q i : ℤ)) → (∃ i, (p i : ℤ) < (q i : ℤ)) → (D q : ℤ) = 1 := by
  constructor
  · intro hSingle p q hp hle hex
    have hFT : Fintype Voter := Fintype.ofFinite Voter
    exact @pr_key Voter hFT D q hSingle _ p hp hle le_rfl hex
  · intro hMulti p q i₀ hp heq hlt
    apply hMulti p q hp _ ⟨i₀, hlt⟩
    intro i
    by_cases hi : i = i₀
    · subst hi
      exact le_of_lt hlt
    · have h := congrArg Subtype.val (heq i hi)
      omega

/-- **May's theorem** (May 1952, Theorem). A group decision function on two alternatives,
with finitely many voters, is the method of simple majority decision if and only if it is
anonymous, neutral and positively responsive. May's Condition I, that the decision be defined
and unique for every profile, is the requirement that `D` be a function on all profiles. -/
theorem eq_majority_iff [Fintype Voter] (D : (Voter → Vote) → Vote) :
    D = majority ↔ IsAnonymous D ∧ IsNeutral D ∧ IsPositivelyResponsive D := by
  rw [isPositivelyResponsive_iff D]
  have hMaj : ∀ p : Voter → Vote, (majority p : ℤ) = Int.sign (∑ i, (p i : ℤ)) :=
    fun p => rfl
  constructor
  · intro h
    subst h
    exact (may_majority_iff majority).mpr hMaj
  · intro h
    have hsign := (may_majority_iff D).mp h
    funext p
    exact Subtype.ext ((hsign p).trans (hMaj p).symm)

/-- **Plural voting** (May's example (II)). Voter `i₀` is counted twice: the decision is `-1`,
`0` or `1` according as `D_{i₀} + N(1) - N(-1)` is negative, zero or positive. -/
def pluralVoting [Fintype Voter] (i₀ : Voter) (p : Voter → Vote) : Vote :=
  signVote ((p i₀ : ℤ) + ∑ i, (p i : ℤ))

private theorem coe_pluralVoting {Voter : Type*} [Fintype Voter] (i₀ : Voter)
    (r : Voter → Vote) :
    (pluralVoting i₀ r : ℤ) = Int.sign ((r i₀ : ℤ) + ∑ i, (r i : ℤ)) := rfl

/-- **The two-thirds majority rule** (May's example (III)). The decision is `-1`, `0` or `1`
according as `N(1) - 2 N(-1)` is negative, zero or positive, where `N(v)` is the number of
voters with vote `v`. -/
def twoThirds [Fintype Voter] (p : Voter → Vote) : Vote :=
  signVote (((Finset.univ.filter fun i => (p i : ℤ) = 1).card : ℤ) -
    2 * ((Finset.univ.filter fun i => (p i : ℤ) = -1).card : ℤ))

private theorem coe_twoThirds {Voter : Type*} [Fintype Voter] (r : Voter → Vote) :
    (twoThirds r : ℤ) = Int.sign
      (((Finset.univ.filter fun i => (r i : ℤ) = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun i => (r i : ℤ) = -1).card : ℤ)) := rfl

private theorem hterm_gen (x y : ℤ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hy1 : -1 ≤ y)
    (hy2 : y ≤ 1) (hlt : x < y) :
    0 < ((if y = 1 then (1 : ℤ) else 0) - 2 * (if y = -1 then 1 else 0))
      - ((if x = 1 then (1 : ℤ) else 0) - 2 * (if x = -1 then 1 else 0)) := by
  by_cases hy1' : y = 1 <;> by_cases hym1' : y = -1 <;>
    by_cases hx1' : x = 1 <;> by_cases hxm1' : x = -1 <;> simp_all <;> omega

/-- **Reversed majority** (May's example (IV)). The decision is `-1`, `0` or `1` according as
`N(1) - N(-1)` is positive, zero or negative. -/
def reversedMajority [Fintype Voter] (p : Voter → Vote) : Vote :=
  signVote (-∑ i, (p i : ℤ))

private theorem coe_reversedMajority {Voter : Type*} [Fintype Voter] (r : Voter → Vote) :
    (reversedMajority r : ℤ) = Int.sign (-∑ i, (r i : ℤ)) := rfl

/-- Plural voting is neutral. -/
theorem isNeutral_pluralVoting [Fintype Voter] (i₀ : Voter) : IsNeutral (pluralVoting i₀) := by
  classical
  intro p
  have hsum : ∑ i, (reverseVotes p i : ℤ) = -∑ i, (p i : ℤ) :=
    Finset.sum_neg_distrib (fun i => (p i : ℤ))
  simp only [coe_pluralVoting]
  rw [coe_reverseVotes, hsum, ← neg_add, Int.sign_neg]

/-- Plural voting is positively responsive. -/
theorem isPositivelyResponsive_pluralVoting [Fintype Voter] (i₀ : Voter) :
    IsPositivelyResponsive (pluralVoting i₀) := by
  classical
  intro p q j hp heq hlt
  have hle : ∀ i, (p i : ℤ) ≤ (q i : ℤ) := by
    intro i
    by_cases hi : i = j
    · subst hi
      exact le_of_lt hlt
    · have h := congrArg Subtype.val (heq i hi)
      omega
  have hsum : (∑ i, (q i : ℤ)) - (∑ i, (p i : ℤ)) = (q j : ℤ) - (p j : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single j
      (fun b _ hbj => by
        have hqb : (q b : ℤ) = (p b : ℤ) := congrArg Subtype.val (heq b hbj)
        rw [hqb]
        exact sub_self _)
      (fun h => absurd (Finset.mem_univ j) h)
  have hle0 := hle i₀
  rw [coe_pluralVoting] at hp ⊢
  have hexpr := Int.sign_nonneg_iff.mp hp
  apply Int.sign_eq_one_of_pos
  omega

/-- With a second voter, plural voting is not anonymous. -/
theorem not_isAnonymous_pluralVoting [Fintype Voter] {i₀ j : Voter} (hj : j ≠ i₀) :
    ¬ IsAnonymous (pluralVoting i₀) := by
  classical
  intro hAnon
  set p : Voter → Vote :=
    fun k => if k = i₀ then ⟨-1, by decide⟩ else if k = j then ⟨1, by decide⟩
      else ⟨0, by decide⟩ with hpdef
  have hp : ∀ k, (p k : ℤ) = (if k = i₀ then (-1 : ℤ) else if k = j then 1 else 0) := by
    intro k
    simp only [hpdef]
    by_cases hki : k = i₀ <;> by_cases hkj : k = j <;> simp [hki, hkj, hj]
  have hsum : ∑ k, (p k : ℤ) = 0 := by
    have hcongr : ∑ k, (p k : ℤ)
        = ∑ k, (if k = i₀ then (-1 : ℤ) else if k = j then 1 else 0) :=
      Finset.sum_congr rfl (fun k _ => hp k)
    rw [hcongr]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hfi0 : (if i₀ = i₀ then (-1 : ℤ) else if i₀ = j then 1 else 0) = -1 := by
      simp
    rw [hfi0]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
    have hfj : (if j = i₀ then (-1 : ℤ) else if j = j then (1 : ℤ) else 0) = 1 := by
      simp [hj]
    rw [hfj]
    have hrest : ∑ x ∈ (Finset.univ.erase i₀).erase j,
        (if x = i₀ then (-1 : ℤ) else if x = j then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_erase] at hx
      obtain ⟨hxj, hxi⟩ := hx
      rw [Finset.mem_erase] at hxi
      obtain ⟨hxi, -⟩ := hxi
      simp [hxi, hxj]
    rw [hrest]
    omega
  have hpi0 : (p i₀ : ℤ) = -1 := by simp [hp i₀]
  have hpj : (p j : ℤ) = 1 := by simp [hp j, hj]
  have hcomp : (((p ∘ Equiv.swap i₀ j) i₀ : Vote) : ℤ) = 1 := by
    rw [Function.comp_apply, Equiv.swap_apply_left]
    exact hpj
  have hsumcomp : ∑ k, ((((p ∘ Equiv.swap i₀ j) k : Vote)) : ℤ) = ∑ k, (p k : ℤ) :=
    Equiv.sum_comp (Equiv.swap i₀ j) (fun k => (p k : ℤ))
  have hcon := congrArg Subtype.val (hAnon p (Equiv.swap i₀ j))
  simp only [coe_pluralVoting] at hcon
  rw [hcomp, hsumcomp, hsum, hpi0] at hcon
  have e1 : Int.sign ((1 : ℤ) + 0) = 1 := Int.sign_eq_one_of_pos (by omega)
  have e2 : Int.sign ((-1 : ℤ) + 0) = -1 := Int.sign_eq_neg_one_of_neg (by omega)
  rw [e1, e2] at hcon
  omega

/-- The two-thirds majority rule is anonymous. -/
theorem isAnonymous_twoThirds [Fintype Voter] : IsAnonymous (twoThirds (Voter := Voter)) := by
  classical
  intro p σ
  have e1 : (Finset.univ.filter fun i => (((p ∘ σ) i : Vote) : ℤ) = 1).card
      = (Finset.univ.filter fun i => ((p i : Vote) : ℤ) = 1).card :=
    card_filter_comp_perm (fun i => ((p i : Vote) : ℤ)) σ 1
  have e2 : (Finset.univ.filter fun i => (((p ∘ σ) i : Vote) : ℤ) = -1).card
      = (Finset.univ.filter fun i => ((p i : Vote) : ℤ) = -1).card :=
    card_filter_comp_perm (fun i => ((p i : Vote) : ℤ)) σ (-1)
  apply Subtype.ext
  simp only [coe_twoThirds]
  rw [e1, e2]

/-- The two-thirds majority rule is positively responsive. -/
theorem isPositivelyResponsive_twoThirds [Fintype Voter] :
    IsPositivelyResponsive (twoThirds (Voter := Voter)) := by
  classical
  intro p q j hp heq hlt
  have hexpr : ∀ r : Voter → Vote,
      (((Finset.univ.filter fun i => (r i : ℤ) = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun i => (r i : ℤ) = -1).card : ℤ))
      = ∑ i, ((if (r i : ℤ) = 1 then (1 : ℤ) else 0)
        - 2 * (if (r i : ℤ) = -1 then 1 else 0)) := by
    intro r
    rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h1 : (r i : ℤ) = 1 <;> by_cases h2 : (r i : ℤ) = -1 <;> simp [h1, h2]
  rw [coe_twoThirds] at hp ⊢
  rw [hexpr p] at hp
  rw [hexpr q]
  have hpb := Set.mem_Icc.mp (p j).2
  have hqb := Set.mem_Icc.mp (q j).2
  have hterm : 0 < ((if (q j : ℤ) = 1 then (1 : ℤ) else 0)
        - 2 * (if (q j : ℤ) = -1 then 1 else 0))
      - ((if (p j : ℤ) = 1 then (1 : ℤ) else 0)
        - 2 * (if (p j : ℤ) = -1 then 1 else 0)) :=
    hterm_gen _ _ hpb.1 hpb.2 hqb.1 hqb.2 hlt
  have h0 : ∀ b ∈ Finset.univ, b ≠ j →
      (((if (q b : ℤ) = 1 then (1 : ℤ) else 0) - 2 * (if (q b : ℤ) = -1 then 1 else 0))
        - ((if (p b : ℤ) = 1 then (1 : ℤ) else 0)
          - 2 * (if (p b : ℤ) = -1 then 1 else 0))) = 0 := by
    intro b _ hbj
    have hqb : (q b : ℤ) = (p b : ℤ) := congrArg Subtype.val (heq b hbj)
    rw [hqb]
    exact sub_self _
  have h1 : j ∉ Finset.univ →
      (((if (q j : ℤ) = 1 then (1 : ℤ) else 0) - 2 * (if (q j : ℤ) = -1 then 1 else 0))
        - ((if (p j : ℤ) = 1 then (1 : ℤ) else 0)
          - 2 * (if (p j : ℤ) = -1 then 1 else 0))) = 0 :=
    fun h => absurd (Finset.mem_univ j) h
  have hdiff : (∑ i, ((if (q i : ℤ) = 1 then (1 : ℤ) else 0)
          - 2 * (if (q i : ℤ) = -1 then 1 else 0)))
      - (∑ i, ((if (p i : ℤ) = 1 then (1 : ℤ) else 0)
        - 2 * (if (p i : ℤ) = -1 then 1 else 0)))
      = ((if (q j : ℤ) = 1 then (1 : ℤ) else 0) - 2 * (if (q j : ℤ) = -1 then 1 else 0))
        - ((if (p j : ℤ) = 1 then (1 : ℤ) else 0)
          - 2 * (if (p j : ℤ) = -1 then 1 else 0)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single j h0 h1
  have hplt : (∑ i, ((if (p i : ℤ) = 1 then (1 : ℤ) else 0)
        - 2 * (if (p i : ℤ) = -1 then 1 else 0)))
      < (∑ i, ((if (q i : ℤ) = 1 then (1 : ℤ) else 0)
        - 2 * (if (q i : ℤ) = -1 then 1 else 0))) := by
    omega
  have hnonneg := Int.sign_nonneg_iff.mp hp
  exact Int.sign_eq_one_of_pos (lt_of_le_of_lt hnonneg hplt)

/-- With at least two voters, the two-thirds majority rule is not neutral. -/
theorem not_isNeutral_twoThirds [Fintype Voter] {i j : Voter} (hij : i ≠ j) :
    ¬ IsNeutral (twoThirds (Voter := Voter)) := by
  classical
  intro hNeu
  have hji : j ≠ i := Ne.symm hij
  set p : Voter → Vote :=
    fun k => if k = i then ⟨1, by decide⟩ else if k = j then ⟨-1, by decide⟩
      else ⟨0, by decide⟩ with hpdef
  have hp : ∀ k, (p k : ℤ) = (if k = i then (1 : ℤ) else if k = j then -1 else 0) := by
    intro k
    simp only [hpdef]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hji]
  have h1 : Finset.univ.filter (fun k => (p k : ℤ) = 1) = {i} := by
    apply Finset.ext
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hp k]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hji]
  have h2 : Finset.univ.filter (fun k => (p k : ℤ) = -1) = {j} := by
    apply Finset.ext
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hp k]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, hji]
  have h3 : Finset.univ.filter (fun k => (reverseVotes p k : ℤ) = 1) = {j} := by
    apply Finset.ext
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [coe_reverseVotes, hp k]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, hji]
  have h4 : Finset.univ.filter (fun k => (reverseVotes p k : ℤ) = -1) = {i} := by
    apply Finset.ext
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [coe_reverseVotes, hp k]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hji]
  have hDp : (twoThirds p : ℤ) = -1 := by
    simp only [coe_twoThirds]
    rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
    have e : (((1 : ℕ) : ℤ)) - 2 * (((1 : ℕ) : ℤ)) = -1 := by omega
    rw [e]
    exact Int.sign_eq_neg_one_of_neg (by omega)
  have hDr : (twoThirds (reverseVotes p) : ℤ) = -1 := by
    simp only [coe_twoThirds]
    rw [h3, h4, Finset.card_singleton, Finset.card_singleton]
    have e : (((1 : ℕ) : ℤ)) - 2 * (((1 : ℕ) : ℤ)) = -1 := by omega
    rw [e]
    exact Int.sign_eq_neg_one_of_neg (by omega)
  have hcon := hNeu p
  rw [hDr, hDp] at hcon
  omega

/-- Reversed majority is anonymous. -/
theorem isAnonymous_reversedMajority [Fintype Voter] :
    IsAnonymous (reversedMajority (Voter := Voter)) := by
  classical
  intro p σ
  have hsum : ∑ i, ((((p ∘ σ) i : Vote)) : ℤ) = ∑ i, ((p i : Vote) : ℤ) :=
    Equiv.sum_comp σ (fun i => ((p i : Vote) : ℤ))
  apply Subtype.ext
  simp only [coe_reversedMajority]
  rw [hsum]

/-- Reversed majority is neutral. -/
theorem isNeutral_reversedMajority [Fintype Voter] :
    IsNeutral (reversedMajority (Voter := Voter)) := by
  classical
  intro p
  have hsum : ∑ i, (reverseVotes p i : ℤ) = -∑ i, (p i : ℤ) :=
    Finset.sum_neg_distrib (fun i => (p i : ℤ))
  simp only [coe_reversedMajority]
  rw [hsum, neg_neg, Int.sign_neg, neg_neg]

/-- With at least one voter, reversed majority is not positively responsive. -/
theorem not_isPositivelyResponsive_reversedMajority [Fintype Voter] [Nonempty Voter] :
    ¬ IsPositivelyResponsive (reversedMajority (Voter := Voter)) := by
  classical
  intro hPR
  obtain ⟨i₀⟩ := ‹Nonempty Voter›
  set p : Voter → Vote := fun _ => (⟨0, by decide⟩ : Vote) with hpdef
  set v1 : Vote := (⟨1, by decide⟩ : Vote) with hv1def
  have hp0 : 0 ≤ (reversedMajority p : ℤ) := by
    simp only [coe_reversedMajority]
    have hsum : ∑ i, (p i : ℤ) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [hpdef]
    rw [hsum, neg_zero, Int.sign_zero]
  have hDq : (reversedMajority (Function.update p i₀ v1) : ℤ) = -1 := by
    simp only [coe_reversedMajority]
    have hsum : ∑ i, (((Function.update p i₀ v1 i : Vote)) : ℤ) = 1 := by
      have h : ∑ i, (((Function.update p i₀ v1 i : Vote)) : ℤ)
          = (((Function.update p i₀ v1 i₀ : Vote)) : ℤ) :=
        Finset.sum_eq_single i₀
          (fun b _ hbj => by
            rw [Function.update_of_ne hbj])
          (fun h => absurd (Finset.mem_univ i₀) h)
      rw [Function.update_self] at h
      exact h
    rw [hsum]
    exact Int.sign_eq_neg_one_of_neg (by omega)
  have hlt2 : (p i₀ : ℤ) < (((Function.update p i₀ v1 i₀ : Vote)) : ℤ) := by
    rw [Function.update_self]
    simp [hpdef, hv1def]
  have hcon := hPR p (Function.update p i₀ v1) i₀ hp0
    (fun i hi => Function.update_of_ne hi _ _) hlt2
  rw [hDq] at hcon
  omega

open Classical in
/-- **May votes of a strict profile.** For alternatives `a` and `b`, voter `i` votes `1` when it
strictly prefers `a` to `b` in `P` and `-1` otherwise; `a` plays the role of May's first
alternative. -/
noncomputable def pairVotes {Alt : Type*} (P : ArrowWanted.Profile Alt Voter) (a b : Alt) :
    Voter → Vote :=
  fun i => if (P i).lt a b then ⟨1, by decide⟩ else ⟨-1, by decide⟩

open Classical in
private theorem pairVotes_val {Alt Voter : Type*} (P : ArrowWanted.Profile Alt Voter)
    (a b : Alt) (i : Voter) :
    (pairVotes P a b i : ℤ) = (if (P i).lt a b then (1 : ℤ) else -1) := by
  unfold pairVotes
  split_ifs with h <;> rfl

open Classical in
private theorem sum_pairVotes_eq {Alt Voter : Type*} [Fintype Voter]
    (P : ArrowWanted.Profile Alt Voter) (a b : Alt) :
    ∑ i, (pairVotes P a b i : ℤ)
      = 2 * ((Finset.univ.filter fun i => (P i).lt a b).card : ℤ)
        - (Fintype.card Voter : ℤ) := by
  classical
  have hcongr : ∑ i, (pairVotes P a b i : ℤ)
      = ∑ i, (2 * (if (P i).lt a b then (1 : ℤ) else 0) - 1) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [pairVotes_val]
    split_ifs with h <;> omega
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcard : ∑ i, (if (P i).lt a b then (1 : ℤ) else 0)
      = ((Finset.univ.filter fun i => (P i).lt a b).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h <;> simp
  rw [hcard, Finset.sum_const, nsmul_one, Finset.card_univ]

private noncomputable def orderAB {Alt : Type*} {a b : Alt} (hab : a ≠ b)
    (hAlt : ∀ c, c = a ∨ c = b) : ArrowWanted.StrictTotalOrder Alt :=
  ArrowWanted.StrictTotalOrder.mk (fun x y => x = a ∧ y = b)
    (fun x h => hab (h.1.symm.trans h.2))
    (fun h1 h2 => absurd (h1.2.symm.trans h2.1).symm hab)
    (fun {x y} hne => by
      rcases hAlt x with rfl | rfl <;> rcases hAlt y with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne)

private noncomputable def orderBA {Alt : Type*} {a b : Alt} (hab : a ≠ b)
    (hAlt : ∀ c, c = a ∨ c = b) : ArrowWanted.StrictTotalOrder Alt :=
  ArrowWanted.StrictTotalOrder.mk (fun x y => x = b ∧ y = a)
    (fun x h => hab (h.2.symm.trans h.1))
    (fun h1 h2 => absurd (h2.1.symm.trans h1.2).symm hab)
    (fun {x y} hne => by
      rcases hAlt x with rfl | rfl <;> rcases hAlt y with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd rfl hne)

/-- In a strict profile no voter is indifferent: every vote is `1` or `-1`. -/
theorem pairVotes_ne_zero {Alt : Type*} (P : ArrowWanted.Profile Alt Voter) (a b : Alt)
    (i : Voter) : (pairVotes P a b i : ℤ) ≠ 0 := by
  rw [pairVotes_val]
  split_ifs with h <;> simp

/-- A voter votes `1` exactly when it strictly prefers `a` to `b`. -/
theorem pairVotes_eq_one_iff {Alt : Type*} (P : ArrowWanted.Profile Alt Voter) (a b : Alt)
    (i : Voter) : (pairVotes P a b i : ℤ) = 1 ↔ (P i).lt a b := by
  rw [pairVotes_val]
  by_cases h : (P i).lt a b <;> simp [h]

/-- For distinct `a` and `b`, a voter votes `-1` exactly when it strictly prefers `b` to `a`. -/
theorem pairVotes_eq_neg_one_iff {Alt : Type*} {a b : Alt} (hab : a ≠ b)
    (P : ArrowWanted.Profile Alt Voter) (i : Voter) :
    (pairVotes P a b i : ℤ) = -1 ↔ (P i).lt b a := by
  rw [pairVotes_val]
  by_cases h : (P i).lt a b
  · have hnb : ¬ (P i).lt b a := fun h2 => (P i).irrefl a ((P i).trans h h2)
    simp [h, hnb]
  · have hba : (P i).lt b a := ((P i).total hab).resolve_left h
    simp [h, hba]

/-- For distinct `a` and `b`, the sum of the votes is the net preference for `a` over `b`. -/
theorem sum_pairVotes {Alt : Type*} [Fintype Alt] [DecidableEq Alt] [Fintype Voter]
    {a b : Alt} (hab : a ≠ b) (P : ArrowWanted.Profile Alt Voter) :
    ∑ i, (pairVotes P a b i : ℤ) = netPreference P a b := by
  classical
  have hvote : ∀ i : Voter, (pairVotes P a b i : ℤ)
      = (if (P i).lt a b then (1 : ℤ) else 0) - (if (P i).lt b a then 1 else 0) := by
    intro i
    rw [pairVotes_val]
    by_cases h : (P i).lt a b
    · have hnb : ¬ (P i).lt b a := fun h2 => (P i).irrefl a ((P i).trans h h2)
      simp [h, hnb]
    · have hba : (P i).lt b a := ((P i).total hab).resolve_left h
      simp [h, hba]
  have hcongr : ∑ i, (pairVotes P a b i : ℤ)
      = ∑ i, ((if (P i).lt a b then (1 : ℤ) else 0)
        - (if (P i).lt b a then 1 else 0)) :=
    Finset.sum_congr rfl (fun i _ => hvote i)
  rw [hcongr, Finset.sum_sub_distrib]
  unfold netPreference
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Simple majority on the votes of a strict profile decides for `a` exactly when a strict
majority of the voters prefers `a` to `b`. -/
theorem majority_pairVotes_eq_one_iff [Fintype Voter] {Alt : Type*}
    (P : ArrowWanted.Profile Alt Voter) (a b : Alt) :
    (majority (pairVotes P a b) : ℤ) = 1 ↔ CondorcetCycle.MajorityPrefers P a b := by
  classical
  have hsupp : CondorcetCycle.supporters P a b =
      Finset.univ.filter (fun i => (P i).lt a b) := rfl
  rw [coe_majority, sum_pairVotes_eq]
  unfold CondorcetCycle.MajorityPrefers
  rw [hsupp, Int.sign_eq_one_iff_pos]
  constructor <;> intro h <;> omega

/-- For distinct `a` and `b`, simple majority on the votes of a strict profile decides for `b`
exactly when a strict majority of the voters prefers `b` to `a`. -/
theorem majority_pairVotes_eq_neg_one_iff [Fintype Voter] {Alt : Type*} {a b : Alt}
    (hab : a ≠ b) (P : ArrowWanted.Profile Alt Voter) :
    (majority (pairVotes P a b) : ℤ) = -1 ↔ CondorcetCycle.MajorityPrefers P b a := by
  classical
  have hneg : ∀ i : Voter, (pairVotes P b a i : ℤ) = -(pairVotes P a b i : ℤ) := by
    intro i
    by_cases h : (P i).lt a b
    · have hnb : ¬ (P i).lt b a := fun h2 => (P i).irrefl a ((P i).trans h h2)
      have e1 : (pairVotes P a b i : ℤ) = 1 := (pairVotes_eq_one_iff P a b i).mpr h
      have e2 : (pairVotes P b a i : ℤ) = -1 := by
        rw [pairVotes_val]
        simp [hnb]
      omega
    · have hba : (P i).lt b a := ((P i).total hab).resolve_left h
      have e1 : (pairVotes P a b i : ℤ) = -1 := by
        rw [pairVotes_val]
        simp [h]
      have e2 : (pairVotes P b a i : ℤ) = 1 := (pairVotes_eq_one_iff P b a i).mpr hba
      omega
  have hsum : ∑ i, (pairVotes P b a i : ℤ) = -∑ i, (pairVotes P a b i : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact hneg i
  have hMP : (0 : ℤ) < ∑ i, (pairVotes P b a i : ℤ)
      ↔ CondorcetCycle.MajorityPrefers P b a := by
    have h1 := majority_pairVotes_eq_one_iff (Voter := Voter) P b a
    rw [coe_majority, Int.sign_eq_one_iff_pos] at h1
    exact h1
  rw [coe_majority, Int.sign_eq_neg_one_iff_neg]
  constructor
  · intro h
    rw [← hMP]
    omega
  · intro h
    rw [← hMP] at h
    omega

/-- With an odd number of voters, simple majority on the votes of a strict profile is never
indifferent. -/
theorem majority_pairVotes_ne_zero [Fintype Voter] {Alt : Type*}
    (P : ArrowWanted.Profile Alt Voter) (a b : Alt) (hodd : Odd (Fintype.card Voter)) :
    (majority (pairVotes P a b) : ℤ) ≠ 0 := by
  classical
  intro hcon
  rw [coe_majority] at hcon
  have hsum := sum_pairVotes_eq (Voter := Voter) P a b
  obtain ⟨k, hk⟩ := hodd
  rcases lt_trichotomy (∑ i, (pairVotes P a b i : ℤ)) 0 with hneg | hzero | hpos
  · rw [Int.sign_eq_neg_one_of_neg hneg] at hcon
    omega
  · omega
  · rw [Int.sign_eq_one_of_pos hpos] at hcon
    omega

/-- **May's theorem for strict profiles.** A rule satisfying May's three conditions decides for
`a` on the votes of a strict profile exactly when a strict majority prefers `a` to `b`. -/
theorem eq_one_iff_majorityPrefers [Fintype Voter] {D : (Voter → Vote) → Vote}
    (hA : IsAnonymous D) (hN : IsNeutral D) (hP : IsPositivelyResponsive D) {Alt : Type*}
    (P : ArrowWanted.Profile Alt Voter) (a b : Alt) :
    (D (pairVotes P a b) : ℤ) = 1 ↔ CondorcetCycle.MajorityPrefers P a b := by
  have hD : D = majority := (eq_majority_iff D).mpr ⟨hA, hN, hP⟩
  rw [hD]
  exact majority_pairVotes_eq_one_iff P a b

/-- A rule satisfying May's three conditions decides for `b` on the votes of a strict profile,
for distinct `a` and `b`, exactly when a strict majority prefers `b` to `a`. -/
theorem eq_neg_one_iff_majorityPrefers [Fintype Voter] {D : (Voter → Vote) → Vote}
    (hA : IsAnonymous D) (hN : IsNeutral D) (hP : IsPositivelyResponsive D) {Alt : Type*}
    {a b : Alt} (hab : a ≠ b) (P : ArrowWanted.Profile Alt Voter) :
    (D (pairVotes P a b) : ℤ) = -1 ↔ CondorcetCycle.MajorityPrefers P b a := by
  have hD : D = majority := (eq_majority_iff D).mpr ⟨hA, hN, hP⟩
  rw [hD]
  exact majority_pairVotes_eq_neg_one_iff hab P

/-- When `a` and `b` are the only alternatives, a strict profile is determined by its votes. -/
theorem pairVotes_injective {Alt : Type*} {a b : Alt} (hAlt : ∀ c, c = a ∨ c = b) :
    Function.Injective fun P : ArrowWanted.Profile Alt Voter => pairVotes P a b := by
  intro P Q hPQ
  funext i
  have hval : (pairVotes P a b i : ℤ) = (pairVotes Q a b i : ℤ) :=
    congrArg Subtype.val (congrFun hPQ i)
  have hab : (P i).lt a b ↔ (Q i).lt a b := by
    rw [← pairVotes_eq_one_iff P a b i, ← pairVotes_eq_one_iff Q a b i, hval]
  apply MathlibExt.Order.StrictTotalOrder.ext
  funext c d
  apply propext
  rcases hAlt c with hc | hc <;> rcases hAlt d with hd | hd
  · rw [hc, hd]
    have e1 := (P i).irrefl a
    have e2 := (Q i).irrefl a
    simp [e1, e2]
  · rw [hc, hd]
    exact hab
  · rw [hc, hd]
    by_cases heq : a = b
    · subst heq
      have e1 := (P i).irrefl a
      have e2 := (Q i).irrefl a
      simp [e1, e2]
    · have hba : (P i).lt b a ↔ (Q i).lt b a := by
        rw [← pairVotes_eq_neg_one_iff heq P i, ← pairVotes_eq_neg_one_iff heq Q i,
          hval]
      exact hba
  · rw [hc, hd]
    have e1 := (P i).irrefl b
    have e2 := (Q i).irrefl b
    simp [e1, e2]

/-- When `a` and `b` are the only alternatives and are distinct, every vote profile without
indifference is the vote profile of a strict profile. -/
theorem exists_pairVotes_eq {Alt : Type*} {a b : Alt} (hab : a ≠ b) (hAlt : ∀ c, c = a ∨ c = b)
    (v : Voter → Vote) (hv : ∀ i, (v i : ℤ) ≠ 0) :
    ∃ P : ArrowWanted.Profile Alt Voter, pairVotes P a b = v := by
  classical
  set P : ArrowWanted.Profile Alt Voter :=
    fun i => if (v i : ℤ) = 1 then orderAB hab hAlt else orderBA hab hAlt with hpdef
  refine ⟨P, ?_⟩
  funext i
  apply Subtype.ext
  by_cases h : (v i : ℤ) = 1
  · have hPi : P i = orderAB hab hAlt := by simp [hpdef, h]
    have hlt : (P i).lt a b := by
      rw [hPi]
      exact ⟨rfl, rfl⟩
    rw [(pairVotes_eq_one_iff P a b i).mpr hlt]
    exact h.symm
  · have hPi : P i = orderBA hab hAlt := by simp [hpdef, h]
    have hlt : (P i).lt b a := by
      rw [hPi]
      exact ⟨rfl, rfl⟩
    have h2 : (v i : ℤ) = -1 := by
      have hb := Set.mem_Icc.mp (v i).2
      have h0 := hv i
      omega
    rw [(pairVotes_eq_neg_one_iff hab P i).mpr hlt]
    exact h2.symm

end MathlibExt.GameTheory.SocialChoice.May
