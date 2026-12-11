/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.ArrowUnanimity
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Identifying a decisive voter from extremal profiles

A split profile uses two complete ballots, differing only in whether one designated alternative
is first or last. We observe just one ordered pair in the social ranking. The number of such
observations needed in the worst case is measured for fixed lists of profiles.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.7, Definition 13.7.2 and Lemma 13.7.3, pp. 224–225,
and the proof of Theorem 13.3.1 on p. 226. The book moves a candidate from last to first and
identifies the pivotal voter across candidates. The profile tests and exact observation bound
below are derived here, not stated in the book.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.DecisiveProfiles

open ArrowWanted

variable {A V : Type*}

/-- **Extremal split profile for a coalition.**
Take an arbitrary reference strict ranking on a slate, a designated candidate $b$, and a set
of voters $S$. Members of $S$ put $b$ first and nonmembers put it last. Every voter uses the
reference comparison between any two other candidates. This defines a complete strict ballot
for each voter, not merely a vector of binary responses.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.7, Definition 13.7.2 and the proof of Lemma 13.7.3,
pp. 224–225, use extremal profiles. The common-reference construction for any coalition is ours. -/
noncomputable def splitProfile (r : StrictTotalOrder A) (b : A) (S : Set V) : Profile A V := by
  classical
  intro i
  let high := decide (i ∈ S)
  let comp := fun x y => if x = b then y ≠ b ∧ high = true else if y = b then high = false
    else r.lt x y
  refine ⟨comp, ?_, ?_, ?_⟩
  · intro x; by_cases hx : x = b <;> simp [comp, hx, r.irrefl]
  · intro x y z h g
    by_cases hx : x = b <;> by_cases hy : y = b <;> by_cases hz : z = b <;>
      simp only [comp, hx, hy, hz, ↓reduceIte] at h g ⊢ <;>
      first | exact r.trans h g | grind
  · intro x y ne; by_cases hx : x = b <;> by_cases hy : y = b <;>
      simp only [comp, hx, hy, ↓reduceIte] <;> first | exact r.total ne | cases high <;> grind

private lemma split_pair (r : StrictTotalOrder A) {b c : A} (ne : b ≠ c) (S : Set V) (i : V) :
    ((splitProfile r b S i).lt b c ↔ i ∈ S) ∧ ((splitProfile r b S i).lt c b ↔ i ∉ S) := by
  classical simp [splitProfile, ArrowWanted.StrictTotalOrder.lt, ne.symm]

/-- **The observed pair in a split election.**
For a strict social ranking rule, a reference strict ranking, a pivot $b$, a distinct rival
$c$, and a coalition $S$, the observation is true if the social output puts $b$ above $c$
when precisely $S$ places $b$ first and everyone else places it last. Only that one social
comparison, not the rest of the ranking, is returned.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.7, Lemma 13.7.3, pp. 224–225, tracks an extremal
candidate in the output. The Boolean observation of a specified pair is defined here. -/
noncomputable def observation (F : SocialWelfareFunction A V) (r : StrictTotalOrder A)
    (b c : A) (S : Set V) : Bool := by classical exact decide ((F (splitProfile r b S)).lt b c)

private lemma observed {F : SocialWelfareFunction A V} {d : V} (hd : IsDictator F d)
    (r : StrictTotalOrder A) {b c : A} (ne : b ≠ c) (S : Set V) :
    observation F r b c S = true ↔ d ∈ S := by
  classical
  simp only [observation, decide_eq_true_eq, (isDictator_iff_eq_ballot _ _).mp hd]
  exact (split_pair r ne S d).1

/-- **Off-candidate dictators and witnessed pivotal switches identify the same voter.**
On an unrestricted strict domain with at least three alternatives, associate a voter $v(b)$
with each alternative $b$. Suppose this voter dictates comparisons not involving $b$, and
there are two profiles agreeing at every other voter where $b$ changes from socially last to
socially first. Then all the associated voters coincide and each dictates every comparison.
Only the stipulated local implications and switching profiles are required: neither global
IIA nor unanimity is a separate hypothesis in this implication.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.7, proof of Theorem 13.3.1, p. 226, uses the
switching profiles and off-candidate conclusion of Lemma 13.7.4 to identify the voters.
The implication with those local hypotheses isolated is proved here. -/
theorem common_pivots (F : SocialWelfareFunction A V) (v : A → V)
    (third : ∀ b c : A, ∃ a, a ≠ b ∧ a ≠ c)
    (switches : ∀ b, ∃ p q : Profile A V, (∀ i, i ≠ v b → p i = q i) ∧
      ∀ a, a ≠ b → (F p).lt a b ∧ (F q).lt b a)
    (away : ∀ c (p : Profile A V) (a b : A), a ≠ c → b ≠ c → (p (v c)).lt a b → (F p).lt a b) :
    (∀ b c, v b = v c) ∧ ∀ b, IsDictator F (v b) := by
  have same (b c : A) : v b = v c := by
    by_cases eq : b = c
    · rw [eq]
    by_contra different
    obtain ⟨a, ab, ac⟩ := third b c
    obtain ⟨p, q, unchanged, flips⟩ := switches b
    obtain ⟨low, high⟩ := flips a ab
    rcases (p (v c)).total ab with old | new
    · rw [unchanged _ (Ne.symm different)] at old
      exact (F q).irrefl b ((F q).trans high (away c q a b ac eq old))
    · exact (F p).irrefl a ((F p).trans low (away c p b a eq ac new))
  refine ⟨same, fun b p x y xy => ?_⟩
  obtain ⟨a, ax, ay⟩ := third x y
  rw [same b a] at xy
  exact away a p x y ax.symm ay.symm xy

/-- **Decisiveness can be tested on one complete profile.**
For an unrestricted strict ranking rule satisfying unanimity on pairs and independence of
irrelevant alternatives on a finite slate of at least three candidates with a finite nonempty
electorate, fix any reference strict ranking and distinct $b,c$. A coalition can force any
unanimous strict comparison of its members at every profile exactly when society ranks $b$
above $c$ at its extremal split profile. One fixed voter belongs to exactly the coalitions
that pass this test, simultaneously for every reference ranking and every distinct pair.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.7, Lemmas 13.7.3–13.7.4 and the final argument,
pp. 224–226, identify a common pivotal voter. This single-profile equivalence for all
coalitions and comparisons is proved here using the finite Arrow theorem. -/
theorem decisive_test [Finite A] [Finite V] [Nonempty V] (F : SocialWelfareFunction A V)
    (three : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) (pu : IsPareto F) (ii : IsIIA F) :
    ∃ d : V, IsDictator F d ∧ ∀ (r : StrictTotalOrder A) (b c : A), b ≠ c → ∀ S : Set V,
      (observation F r b c S = true ↔ d ∈ S) ∧ (observation F r b c S = true ↔
        ∀ (P : Profile A V) (x y : A), x ≠ y → (∀ i ∈ S, (P i).lt x y) → (F P).lt x y) := by
  obtain ⟨d, hd⟩ := arrow_impossibility_general three F pu ii
  refine ⟨d, hd, fun r b c ne S => ⟨observed hd r ne S, ?_⟩⟩
  constructor
  · intro h P x y _ votes; exact hd P x y (votes d ((observed hd r ne S).mp h))
  · intro h; classical
    exact decide_eq_true (h _ b c ne fun i hi => (split_pair r ne S i).1.mpr hi)

/-- **The pivotal step in every order of ballot changes.**
Let an unrestricted rule on strict rankings satisfy pairwise unanimity and IIA, with a finite
nonempty electorate and a finite slate of at least three candidates. Start all voters with
$b$ last and put it first voter by voter in any order. There is a single voter $d$, independent
of the ordering and of $b$, such that after $k$ moves the social comparison puts $b$ above
any fixed rival exactly when $d$ has already moved. More precisely the sole false-to-true
step is the move with zero-based index equal to $d$'s index in the chosen ordering.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.7, proof of Lemma 13.7.3, pp. 224–225, switches
voters in sequence; p. 226 identifies the same pivotal voter across candidates. The exact
prefix formula and unique switching index for every ordering are proved here. -/
theorem pivotal_step [Finite A] [Fintype V] [Nonempty V] (F : SocialWelfareFunction A V)
    (three : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) (pu : IsPareto F) (ii : IsIIA F) :
    ∃ d : V, ∀ (r : StrictTotalOrder A) (b c : A), b ≠ c → ∀ e : V ≃ Fin (Fintype.card V),
      let ans := fun k : ℕ => observation F r b c {i | (e i).val < k}
      (∀ k, ans k = true ↔ (e d).val < k) ∧
        (∀ k, (ans k = false ∧ ans (k + 1) = true) ↔ k = (e d).val) := by
  obtain ⟨d, hd⟩ := arrow_impossibility_general three F pu ii
  refine ⟨d, fun r b c ne e => ?_⟩; dsimp only
  have ans (k : ℕ) := observed hd r ne {i | (e i).val < k}
  refine ⟨ans, fun k => ?_⟩
  simp only [Bool.eq_false_iff, ne_eq, ans]; change (¬ (e d).val < k) ∧ (e d).val < k + 1 ↔ _; omega

private lemma proj_pair (d : V) (r : StrictTotalOrder A) {b c : A} (ne : b ≠ c) (S : Set V) :
    observation (fun P : Profile A V => P d) r b c S = true ↔ d ∈ S := by
  exact observed (F := fun P => P d) (d := d) (fun _ _ _ h => h) r ne S

private lemma proj_unique (d v : V) (r : StrictTotalOrder A) {b c : A} (ne : b ≠ c)
    (hv : IsDictator (fun P : Profile A V => P d) v) : v = d := by
  have hv' := observed hv r ne ({v} : Set V)
  have hd' := proj_pair d r ne ({v} : Set V)
  exact (hd'.mp (hv'.mpr rfl)).symm

open Classical in
/-- **Identification by a fixed family of split profiles.**
For a finite slate of at least three candidates, a finite nonempty electorate, a reference
strict ballot, and a fixed distinct pair, consider $q$ coalitions chosen in advance. A decoder
can recover a dictator for every unrestricted strict social rule satisfying pairwise unanimity
and IIA, from just the $q$ social comparisons on those profiles, exactly when different voters
have different $q$-bit coalition-membership patterns. No observations on arbitrary profiles
or prior knowledge of the rule are available to this decoder.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.7, proof of Theorem 13.3.1, p. 226, identifies the
pivotal voter using comparisons on profiles. This characterization for a specified family of
binary observations is derived here, not a claim of the book. -/
theorem identifies_iff [Finite A] [Finite V] [Nonempty V]
    (three : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) (r : StrictTotalOrder A) {b c : A}
    (ne : b ≠ c) {q : ℕ} (S : Fin q → Set V) :
    (∃ decode : (Fin q → Bool) → V, ∀ F : SocialWelfareFunction A V, IsPareto F → IsIIA F →
      IsDictator F (decode (fun j => observation F r b c (S j)))) ↔
    Function.Injective (fun v : V => fun j => decide (v ∈ S j)) := by
  classical
  let code := fun v : V => fun j => decide (v ∈ S j)
  have readout {F : SocialWelfareFunction A V} {d : V} (hd : IsDictator F d) :
      (fun j => observation F r b c (S j)) = code d := by
    funext j; by_cases h : d ∈ S j
    · simp [code, h, (observed hd r ne _).mpr h]
    · simp [code, h, Bool.eq_false_iff.mpr (fun e => h ((observed hd r ne _).mp e))]
  constructor
  · rintro ⟨dec, hdec⟩ v w h
    have output (i : V) : dec (code i) = i := by
      let F := fun P : Profile A V => P i
      have h := hdec F (fun _ _ _ agr => agr i) (fun _ _ _ _ agr => agr i)
      rw [readout (F := F) (d := i) (fun _ _ _ h => h)] at h
      exact proj_unique i _ r ne h
    exact (output v).symm.trans ((congrArg dec h).trans (output w))
  · intro inj; refine ⟨Function.invFun code, fun F pu ii => ?_⟩
    obtain ⟨d, hd⟩ := arrow_impossibility_general three F pu ii
    rw [readout hd, Function.leftInverse_invFun inj]; exact hd

/-- **Sharp observation count for a finite electorate.**
With $N>0$ voters and a finite slate of at least three candidates, fix a reference order and
a distinct pivot and rival. One common decoder for all Pareto and IIA strict ranking rules
can identify the dictating voter from $q$ preselected split-profile comparisons exactly when
$N\le 2^q$, equivalently $\lceil\log_2 N\rceil\le q$. The zero-observation case is included.
Each observation returns one bit; this is not a lower bound for reading unrestricted rankings.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.7, Lemmas 13.7.3–13.7.4 and the proof on p. 226,
identify a pivotal voter. This capacity bound for fixed binary profiles is proved here. -/
theorem observation_bound [Finite A] [Fintype V] [Nonempty V]
    (three : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) (r : StrictTotalOrder A) {b c : A}
    (ne : b ≠ c) (q : ℕ) :
    (∃ (S : Fin q → Set V) (decode : (Fin q → Bool) → V), ∀ F : SocialWelfareFunction A V,
      IsPareto F → IsIIA F → IsDictator F (decode (fun j => observation F r b c (S j)))) ↔
    Nat.clog 2 (Fintype.card V) ≤ q := by
  classical
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have size : Fintype.card (Fin q → Bool) = 2 ^ q := by simp
  constructor
  · rintro ⟨S, dec, ok⟩
    have inj := (identifies_iff three r ne S).mp ⟨dec, ok⟩
    exact size ▸ Fintype.card_le_of_injective _ inj
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V) (β := Fin q → Bool)
      (by rwa [size])
    let S := fun j : Fin q => {i : V | e i j = true}
    refine ⟨S, (identifies_iff three r ne S).mpr ?_⟩
    intro v w hv; apply e.injective; funext j
    have hj := congrFun hv j
    simpa [S] using hj

end MathlibExt.GameTheory.SocialChoice.DecisiveProfiles
