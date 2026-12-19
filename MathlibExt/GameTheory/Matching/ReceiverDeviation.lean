/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import MathlibExt.GameTheory.Matching.ProposerOptimal
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic

/-!
# A receiver's report in complete deferred acceptance

The two sides have equal finite size. Every list is a permutation, with no ties, blacklists
or outside option above any partner. The procedure uses reported orders; the comparison of
outcomes always uses the receiver's unchanged true order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §10.2, p. 181, gives the simultaneous proposal rounds.
Section 10.3.2, p. 185, states that a receiver may gain; Exercise 10.3, p. 189, asks for an
instance. The market, report classification and minimum size are proved here.

`partner_iff_proposalMatching` identifies the terminal partner of a finished run with the
partner in `RuralHospitals.proposalMatching` for the same lists.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.ReceiverDeviation

private abbrev Orders (n : ℕ) := Fin n → Equiv.Perm (Fin n)

/-- **Current proposal on a complete list.**
In a balanced market of size $n$, each proposer's permutation maps positions to receivers in
order of preference. A pointer is the number of its rejected offers. If the pointer is below
$n$, the proposer offers to the receiver at that position; an exhausted list sends no offer.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §10.2, p. 181, gives the proposal rule. This pointer
encoding for Exercise 10.3, p. 189, is defined here. -/
def offer {n : ℕ} (p : Fin n → Equiv.Perm (Fin n)) (s : Fin n → ℕ) (i : Fin n) : Option (Fin n) :=
  if h : s i < n then some (p i ⟨s i, h⟩) else none

/-- **One round of receiver rejections.**
For $n$ proposers and $n$ receivers with strict complete lists, evaluate all current offers
simultaneously. Receiver $j$'s permutation gives the rank of each proposer, smaller being
better. An offering proposer advances one place exactly when some other proposer to the same
receiver has better reported rank. Held proposers remain at their current position and thus
renew the same offer next round. No pointer of an exhausted proposer advances.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §10.2 and Remark 10.2.1, p. 181, specify rejection and
renewal. The simultaneous transition used to answer Exercise 10.3, p. 189, is encoded here. -/
def advance {n : ℕ} (p r : Fin n → Equiv.Perm (Fin n)) (s : Fin n → ℕ) (i : Fin n) : ℕ :=
  match offer p s i with
  | none => s i
  | some j => if ∃ h, offer p s h = some j ∧ r j h < r j i then s i + 1 else s i

/-- **Proposal pointers after a given number of rounds.**
For equal finite sides and complete strict preference permutations, initialize every proposer
at position zero and apply the simultaneous rejection transition $t$ times. In particular the
round of proposals at state $t$ is round $t+1$ when rounds are numbered starting at one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §10.2, pp. 181–182, describes deferred acceptance.
This round numbering for the calculation in Exercise 10.3, p. 189, is defined here. -/
def state {n : ℕ} (p r : Fin n → Equiv.Perm (Fin n)) : ℕ → Fin n → ℕ
  | 0 => fun _ => 0
  | t + 1 => advance p r (state p r t)

/-- **A completed round with a perfect matching.**
For a balanced finite strict complete market at given proposal pointers, every receiver gets
exactly one offer. Since each proposer sends at most one offer and the sides have the same
size, these offers form a perfect matching and there is no rejection.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §10.2, pp. 181–182, gives the stopping rule and balanced
perfection. This certificate of a finished round for Exercise 10.3, p. 189, is defined here. -/
def Finished {n : ℕ} (p : Fin n → Equiv.Perm (Fin n)) (s : Fin n → ℕ) : Prop :=
  ∀ j, ∃! i, offer p s i = some j

/-- **A receiver's partner from an actual completed run.**
In a balanced finite market with complete strict reported preferences, proposer $i$ is the
output partner of receiver $j$ when some round started from empty holds has a perfect set of
offers with $i$ offering to $j$. This uses the proposal procedure, not selection of an arbitrary
stable matching for the reported orders.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §10.2, p. 181, specifies the output at termination.
The round-based partner relation for Exercise 10.3, p. 189, is defined here. -/
def Partner {n : ℕ} (p r : Fin n → Equiv.Perm (Fin n)) (j i : Fin n) : Prop :=
  ∃ t, Finished p (state p r t) ∧ offer p (state p r t) i = some j

private lemma stays {n : ℕ} (p r : Orders n) {t : ℕ} (h : Finished p (state p r t)) (d : ℕ) :
    state p r (t + d) = state p r t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, state, ih]; funext i
    unfold advance; split
    · rfl
    · rename_i j hi
      have no : ¬ ∃ k, offer p (state p r t) k = some j ∧ r j k < r j i := by
        rintro ⟨k, hk, lt⟩
        have e := (h j).unique hk hi
        exact lt.ne (congrArg (r j) e)
      simp [no]

/-- **Reading a receiver's output from any finished round.**
In a finite balanced complete strict market, suppose the offers after $t$ pointer updates form
a perfect matching. A proposer is the terminal partner of a receiver exactly when it offers
to that receiver in this round. In particular, waiting through further rounds changes no
matched partner.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §10.2, p. 181, specifies stopping after no rejection.
The equivalence for the persistent run used in Exercise 10.3, p. 189, is proved here. -/
theorem partner_iff_of_finished {n : ℕ} (p r : Fin n → Equiv.Perm (Fin n)) {t : ℕ}
    (h : Finished p (state p r t))
    (j i : Fin n) : Partner p r j i ↔ offer p (state p r t) i = some j := by
  constructor
  · rintro ⟨u, hu, hp⟩
    have eq : state p r u = state p r t := by
      rcases Nat.le_total u t with le | le
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le; exact (stays p r hu d).symm
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le; exact stays p r h d
    rwa [← eq]
  · exact fun hh => ⟨t, h, hh⟩

section Bridge

open MathlibExt.GameTheory.Matching.RuralHospitals

/-- **Rank order from a permutation.**
For a permutation $\sigma$ of $\{0,\dots,n-1\}$, this is the strict total order in which $a$
comes before $b$ exactly when $\sigma(a)<\sigma(b)$.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors'
version of 13 December 2016, §10.2, p. 181, describes deferred acceptance.
This order, used to translate the lists of Exercise 10.3, p. 189, is defined here. -/
def rankOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) : MathlibExt.Order.StrictTotalOrder (Fin n) where
  lt a b := σ a < σ b
  irrefl _ := lt_irrefl _
  trans h₁ h₂ := h₁.trans h₂
  total h := lt_or_gt_of_ne (σ.injective.ne h)

/-- **Proposers' lists as preferences with singles.**
For proposer lists $p$ mapping positions to receivers, proposer $i$ prefers receiver $a$ to
receiver $b$ exactly when $a$ comes at an earlier position of $p_i$, that is
$p_i^{-1}(a)<p_i^{-1}(b)$, and ranks remaining single below every receiver.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors'
version of 13 December 2016, §10.2, p. 181, describes deferred acceptance.
This translation into `RuralHospitals.MPrefsSingle` is defined here. -/
def proposerPrefs {n : ℕ} (p : Fin n → Equiv.Perm (Fin n)) : MPrefsSingle (Fin n) (Fin n) :=
  fun i => withSingleLast (rankOrder (p i).symm)

/-- **Receivers' lists as preferences with singles.**
For receiver lists $r$ mapping proposers to positions, receiver $j$ prefers proposer $a$ to
proposer $b$ exactly when $r_j(a)<r_j(b)$, and ranks remaining single below every proposer.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors'
version of 13 December 2016, §10.2, p. 181, describes deferred acceptance.
This translation into `RuralHospitals.WPrefsSingle` is defined here. -/
def receiverPrefs {n : ℕ} (r : Fin n → Equiv.Perm (Fin n)) : WPrefsSingle (Fin n) (Fin n) :=
  fun j => withSingleLast (rankOrder (r j))

variable {n : ℕ}

/- The pairs `(i, j)` such that `i` has offered to `j` at some position up to its pointer. -/
private def made (p : Fin n → Equiv.Perm (Fin n)) (s : Fin n → ℕ) : Set (Fin n × Fin n) :=
  {x | ∃ k : Fin n, k.val ≤ s x.1 ∧ p x.1 k = x.2}

private lemma offer_eq_some {p : Fin n → Equiv.Perm (Fin n)} {s : Fin n → ℕ} {i j : Fin n} :
    offer p s i = some j ↔ ∃ h : s i < n, p i ⟨s i, h⟩ = j := by
  unfold offer; split_ifs with h <;> simp [h]

private lemma advance_cases (p r : Fin n → Equiv.Perm (Fin n)) (s : Fin n → ℕ) (i : Fin n) :
    advance p r s i = s i ∨ (advance p r s i = s i + 1 ∧ ∃ j h, offer p s i = some j ∧
      offer p s h = some j ∧ r j h < r j i) := by
  unfold advance; split
  · exact Or.inl rfl
  · rename_i j hj; split_ifs with c
    · exact Or.inr ⟨rfl, j, c.choose, hj, c.choose_spec⟩
    · exact Or.inl rfl

private lemma advance_le (p r : Fin n → Equiv.Perm (Fin n)) (s : Fin n → ℕ) (i : Fin n)
    (hs : s i ≤ n) : advance p r s i ≤ n := by
  rcases advance_cases p r s i with e | ⟨e, j, -, hi, -, -⟩
  · omega
  · obtain ⟨h, -⟩ := offer_eq_some.mp hi; omega

/- A receiver keeps its best offer: the best offerer is not rejected. -/
private lemma best_stays (p r : Fin n → Equiv.Perm (Fin n)) (s : Fin n → ℕ) (j i : Fin n)
    (hi : offer p s i = some j) (best : ∀ h, offer p s h = some j → r j i ≤ r j h) :
    advance p r s i = s i := by
  rcases advance_cases p r s i with e | ⟨-, j', h, hi', hh, lt⟩
  · exact e
  · rw [hi] at hi'; cases hi'; exact absurd (best h hh) (not_le.mpr lt)

private lemma exists_best (p : Fin n → Equiv.Perm (Fin n)) (r : Fin n → Equiv.Perm (Fin n))
    (s : Fin n → ℕ) (j h : Fin n) (hh : offer p s h = some j) :
    ∃ i, offer p s i = some j ∧ ∀ h, offer p s h = some j → r j i ≤ r j h := by
  classical
  obtain ⟨i, hi, m⟩ := Finset.exists_min_image (Finset.univ.filter fun h => offer p s h = some j)
    (r j) ⟨h, by simp [hh]⟩
  exact ⟨i, (Finset.mem_filter.mp hi).2, fun h hh => m h (by simp [hh])⟩

/- The proposal invariants of the pointer trace. -/
private structure Inv (p r : Fin n → Equiv.Perm (Fin n)) (s : Fin n → ℕ) : Prop where
  bound : ∀ i, s i ≤ n
  sub : made p s ⊆ proposals (proposerPrefs p) (receiverPrefs r)
  rej : ∀ i (k : Fin n), k.val < s i → ∃ h, (h, p i k) ∈ made p s ∧ r (p i k) h < r (p i k) i
  held : ∀ j h, (h, j) ∈ made p s → ∃ i, offer p s i = some j ∧ r j i ≤ r j h

private lemma mem_proposals (p r : Fin n → Equiv.Perm (Fin n)) (i w : Fin n)
    (h : ∀ v, (p i).symm v < (p i).symm w →
      ∃ h, (h, v) ∈ proposals (proposerPrefs p) (receiverPrefs r) ∧ r v h < r v i) :
    (i, w) ∈ proposals (proposerPrefs p) (receiverPrefs r) := by
  rw [proposals, ← (proposalStep (proposerPrefs p) (receiverPrefs r)).map_lfp]
  refine ⟨trivial, fun v hv => Or.inr ?_⟩
  exact h v hv

private lemma made_mono (p r : Fin n → Equiv.Perm (Fin n)) (s : Fin n → ℕ) :
    made p s ⊆ made p (advance p r s) := by
  rintro ⟨i, j⟩ ⟨k, hk, e⟩
  refine ⟨k, ?_, e⟩
  rcases advance_cases p r s i with h | ⟨h, -⟩ <;> simp only at hk ⊢ <;> omega

private lemma rej_step (p r : Fin n → Equiv.Perm (Fin n)) (s : Fin n → ℕ) (I : Inv p r s)
    (i : Fin n) (k : Fin n) (hk : k.val < advance p r s i) :
    ∃ h, (h, p i k) ∈ made p s ∧ r (p i k) h < r (p i k) i := by
  rcases advance_cases p r s i with e | ⟨e, j, h, hi, hh, lt⟩
  · exact I.rej i k (e ▸ hk)
  · rcases Nat.lt_or_ge k.val (s i) with c | c
    · exact I.rej i k c
    · have ks : k.val = s i := by omega
      obtain ⟨b, hj⟩ := offer_eq_some.mp hi
      have kk : k = ⟨s i, b⟩ := Fin.ext ks
      subst kk; subst hj
      obtain ⟨b', -⟩ := offer_eq_some.mp hh
      exact ⟨h, ⟨⟨s h, b'⟩, le_rfl, (offer_eq_some.mp hh).choose_spec⟩, lt⟩

private lemma inv_step (p r : Fin n → Equiv.Perm (Fin n)) (s : Fin n → ℕ) (I : Inv p r s) :
    Inv p r (advance p r s) where
  bound i := advance_le p r s i (I.bound i)
  sub := by
    rintro ⟨i, w⟩ ⟨k, hk, e⟩
    simp only at hk e; subst e
    apply mem_proposals; intro v hv
    have hv' : ((p i).symm v).val < advance p r s i := lt_of_lt_of_le hv (by simpa using hk)
    obtain ⟨h, m, lt⟩ := rej_step p r s I i _ hv'
    simp only [Equiv.apply_symm_apply] at m lt
    exact ⟨h, I.sub m, lt⟩
  rej i k hk := by
    obtain ⟨h, m, lt⟩ := rej_step p r s I i k hk
    exact ⟨h, made_mono p r s m, lt⟩
  held j h := by
    rintro ⟨k, hk, e⟩
    simp only at hk e
    rcases Nat.lt_or_ge (s h) k.val with c | c
    · refine ⟨h, ?_, le_rfl⟩
      rcases advance_cases p r s h with e' | ⟨e', -⟩
      · omega
      · have ks : k.val = advance p r s h := by omega
        exact offer_eq_some.mpr ⟨ks ▸ k.isLt, by simp only [← ks]; exact e⟩
    · obtain ⟨i', hi', le'⟩ := I.held j h ⟨k, c, e⟩
      obtain ⟨i, hi, best⟩ := exists_best p r s j i' hi'
      refine ⟨i, ?_, (best i' hi').trans le'⟩
      have st := best_stays p r s j i hi best
      unfold offer at hi ⊢; rw [st]; exact hi

private lemma inv_state (p r : Fin n → Equiv.Perm (Fin n)) (t : ℕ) : Inv p r (state p r t) := by
  induction t with
  | zero =>
    refine ⟨fun _ => Nat.zero_le _, ?_, fun _ k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
    · rintro ⟨i, w⟩ ⟨k, hk, e⟩
      simp only at hk e; subst e
      apply mem_proposals; intro v hv
      simp only [state, Nat.le_zero] at hk
      simp only [Equiv.symm_apply_apply] at hv
      exact absurd hv (by rw [Fin.lt_def, hk]; exact Nat.not_lt_zero _)
    · rintro j h ⟨k, hk, e⟩
      refine ⟨h, offer_eq_some.mpr ⟨show 0 < n from Fin.pos k, ?_⟩, le_rfl⟩
      simp only [state, Nat.le_zero] at hk e ⊢
      rw [← e]; congr 1; exact Fin.ext hk.symm
  | succ t ih => exact inv_step p r _ ih

private lemma all_offer (p : Fin n → Equiv.Perm (Fin n)) (s : Fin n → ℕ) (h : Finished p s)
    (i : Fin n) : s i < n := by
  choose g hg _ using h
  have inj : Function.Injective g := fun a b e => by
    have := hg a; rw [e, hg b] at this; exact (Option.some_inj.mp this).symm
  obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.mp inj) i
  exact (offer_eq_some.mp (hg j)).1

private lemma proposals_eq (p r : Fin n → Equiv.Perm (Fin n)) (t : ℕ)
    (h : Finished p (state p r t)) :
    proposals (proposerPrefs p) (receiverPrefs r) = made p (state p r t) := by
  have I := inv_state p r t
  refine le_antisymm (OrderHom.lfp_le _ ?_) I.sub
  rintro ⟨i, w⟩ ⟨-, hw⟩
  by_contra nm
  have b := all_offer p _ h i
  have lt : (p i).symm (p i ⟨_, b⟩) < (p i).symm w := by
    simp only [Equiv.symm_apply_apply]
    by_contra c
    exact nm ⟨(p i).symm w, not_lt.mp c, by simp⟩
  rcases hw _ lt with c | ⟨g, m, lt'⟩
  · exact c trivial
  · obtain ⟨i', hi', le'⟩ := I.held _ g m
    have e := (h _).unique hi' (offer_eq_some.mpr ⟨b, rfl⟩)
    subst e
    exact absurd le' (not_le.mpr lt')

/- At a finished round, the proposal matching is read off from the current offers. -/
private theorem proposalMatching_iff_of_finished (p r : Fin n → Equiv.Perm (Fin n)) {t : ℕ}
    (h : Finished p (state p r t)) (j i : Fin n) :
    proposalMatching (proposerPrefs p) (receiverPrefs r) i = some j ↔
      offer p (state p r t) i = some j := by
  have I := inv_state p r t
  rw [proposalMatching_eq_some_iff, proposals_eq p r t h]
  constructor
  · rintro ⟨⟨k, hk, e⟩, nr⟩
    simp only at hk e; subst e
    rcases Nat.lt_or_ge k.val (state p r t i) with c | c
    · obtain ⟨g, m, lt⟩ := I.rej i k c
      exact absurd (Or.inr ⟨g, m, lt⟩) nr
    · have ks : k.val = state p r t i := le_antisymm hk c
      exact offer_eq_some.mpr ⟨ks ▸ k.isLt, by simp only [← ks]⟩
  · intro hi
    obtain ⟨b, e⟩ := offer_eq_some.mp hi
    refine ⟨⟨⟨_, b⟩, le_rfl, e⟩, ?_⟩
    rintro (c | ⟨g, m, lt⟩)
    · exact c trivial
    · obtain ⟨i', hi', le'⟩ := I.held j g m
      have := (h j).unique hi' hi; subst this
      exact absurd le' (not_le.mpr lt)

/-- **The terminal partner is the proposal matching's partner.**
In a balanced finite market with complete strict lists $p$ for proposers and $r$ for receivers,
suppose the offers after $t$ rounds form a perfect matching. Then proposer $i$ is the terminal
partner of receiver $j$ (`Partner p r j i`) if and only if `RuralHospitals.proposalMatching`
for the translated preferences `proposerPrefs p` and `receiverPrefs r` sends $i$ to $j$.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors'
version of 13 December 2016, §10.2, p. 181, describes deferred acceptance.
The comparison of terminal partners with the cumulative-proposal matching is proved
here. -/
theorem partner_iff_proposalMatching (p r : Fin n → Equiv.Perm (Fin n)) {t : ℕ}
    (h : Finished p (state p r t)) (j i : Fin n) :
    Partner p r j i ↔ proposalMatching (proposerPrefs p) (receiverPrefs r) i = some j :=
  (partner_iff_of_finished p r h j i).trans (proposalMatching_iff_of_finished p r h j i).symm

end Bridge

/-- **Preference tables for the three-pair example.**
Use labels $0,1,2$ on each side. Proposers list receivers best first as $012,021,102$.
The receivers' true orders of proposers, best first, are $201,021,012$. In the formal tables
proposers map positions to names, while receivers map names to positions. All six orders are
complete and strict.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 10.3, p. 189, asks for an instance. These
specific tables are constructed here, not supplied by the exercise. -/
def market : (Fin 3 → Equiv.Perm (Fin 3)) × (Fin 3 → Equiv.Perm (Fin 3)) :=
  (![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1], ![finRotate 3, Equiv.swap 1 2, Equiv.refl _])

/-- **The rejection chain from one adjacent swap.**
In the specified three-pair market, receiver zero alone exchanges the bottom two entries of
its true list $201$, reporting $210$. Listing the receivers approached by proposers $0,1,2$ in
that order, the truthful run has rounds $001,021$ and stops. The changed run has rounds
$001,101,100,120$ and stops. The final partner of receiver zero changes from proposer zero to
proposer two, who ranks strictly better on its original order. Every other report stays fixed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §10.3.2, p. 185, notes the possibility and Exercise 10.3,
p. 189, asks for an example. This swap, both traces and the true-order gain are proved here. -/
theorem swap_trace :
    let p := market.1; let r := market.2; let r' := Function.update r 0 (Equiv.swap 0 2)
    let old := fun t i => offer p (state p r t) i
    let new := fun t i => offer p (state p r' t) i
    (∀ i, old 0 i = some (![0, 0, 1] i) ∧ old 1 i = some (![0, 2, 1] i)) ∧
    (∀ i, new 0 i = some (![0, 0, 1] i) ∧ new 1 i = some (![1, 0, 1] i) ∧
      new 2 i = some (![1, 0, 0] i) ∧ new 3 i = some (![1, 2, 0] i)) ∧
    (¬ Finished p (state p r 0)) ∧ Finished p (state p r 1) ∧
    (∀ t : Fin 3, ¬ Finished p (state p r' t.val)) ∧ Finished p (state p r' 3) ∧
    (∀ j, j ≠ 0 → r' j = r j) ∧ r' 0 ≠ r 0 ∧ r 0 2 < r 0 0 := by
  dsimp only; unfold Finished ExistsUnique
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · intro j hj; exact Function.update_of_ne hj _ _
  · intro h; have e := Equiv.congr_fun h 0
    exact (by decide : ¬ (Equiv.swap (0 : Fin 3) 2 0 = finRotate 3 0)) e

private def six : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0]]
private noncomputable def order3 (j : Fin 6) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (six j) (Finite.injective_iff_bijective.mp (by revert j; decide))
private lemma exhaust3 (q : Equiv.Perm (Fin 3)) : ∃ j, order3 j = q := by
  have rows : ∀ i j, (∀ a, six i a = six j a) → i = j := by decide
  have inj : Function.Injective order3 := fun i j eq => rows i j (Equiv.congr_fun eq)
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by rw [Fintype.card_perm]; decide⟩
  exact bij.2 q

/-- **All profitable reports for the designated receiver.**
In the three-pair example with proposers' lists $012,021,102$ and true receivers' lists
$201,021,012$ (best first), only receiver zero may replace its ranking by a strict complete
permutation. For every report, the proposal procedure finishes in at most four rounds. There
is exactly one report giving a strictly better partner than truth: $210$, which preserves
the true first choice and only swaps the lower two. Both partners are evaluated by $201$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 10.3, p. 189, asks for one profitable report.
The classification of all six reports at this instance and the round bound are proved here. -/
theorem profitable_iff (q : Equiv.Perm (Fin 3)) :
    let p := market.1; let r := market.2; let r' := Function.update r 0 q
    Finished p (state p r' 3) ∧
    ((∃ i h, Partner p r 0 i ∧ Partner p r' 0 h ∧ r 0 h < r 0 i) ↔ q = Equiv.swap 0 2) := by
  dsimp only
  obtain ⟨j, rfl⟩ := exhaust3 q
  have term : ∀ j,
      Finished market.1 (state market.1 (Function.update market.2 0 (order3 j)) 3) := by
    unfold Finished ExistsUnique; decide
  have truth : Finished market.1 (state market.1 market.2 1) := by
    unfold Finished ExistsUnique; decide
  refine ⟨term j, ?_⟩
  simp only [partner_iff_of_finished _ _ truth, partner_iff_of_finished _ _ (term j)]
  have result : ∀ j, (∃ i h, offer market.1 (state market.1 market.2 1) i = some 0 ∧
      offer market.1 (state market.1 (Function.update market.2 0 (order3 j)) 3) h = some 0 ∧
      market.2 0 h < market.2 0 i) ↔ ∀ a, order3 j a = Equiv.swap 0 2 a := by decide
  exact (result j).trans ⟨Equiv.ext, fun eq => Equiv.congr_fun eq⟩

/-- **Receiver zero's partner under every strict complete report.**
For the displayed three-pair instance, write $q(i)$ for the reported position of proposer $i$
at receiver zero, with zero best. All other preferences remain fixed. If $q(0)<q(1)$ the
receiver ends with proposer zero. Otherwise it ends with proposer two if $q(2)<q(1)$, and
with proposer one otherwise. This is the output of completed proposal rounds, not an assumed
choice among stable matchings.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 10.3, p. 189, asks for an instance of gain.
This complete outcome map for the constructed instance is derived here. -/
theorem report_outcome (q : Equiv.Perm (Fin 3)) (i : Fin 3) :
    Partner market.1 (Function.update market.2 0 q) 0 i ↔
      i = (if q 0 < q 1 then 0 else if q 2 < q 1 then 2 else 1) := by
  obtain ⟨j, rfl⟩ := exhaust3 q
  rw [partner_iff_of_finished _ _ (profitable_iff (order3 j)).1]
  revert j i; decide

private def bit (b : Fin 2) : Equiv.Perm (Fin 2) := if b = 0 then Equiv.refl _ else Equiv.swap 0 1
private def profile2 (a b : Fin 2) : Orders 2 := ![bit a, bit b]
private lemma cover2 (q : Equiv.Perm (Fin 2)) : ∃ b, bit b = q := by
  have test : ∀ a b, bit a 0 = bit b 0 → a = b := by decide
  have inj : Function.Injective bit := fun a b e => test a b (Equiv.congr_fun e 0)
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by rw [Fintype.card_perm]; decide⟩
  exact bij.2 q
private lemma covers_profiles (p : Orders 2) : ∃ a b, profile2 a b = p := by
  obtain ⟨a, ha⟩ := cover2 (p 0); obtain ⟨b, hb⟩ := cover2 (p 1)
  exact ⟨a, b, by funext i; fin_cases i <;> assumption⟩

/-- **No receiving-side gain with fewer than three agents per side.**
In a balanced market with fewer than three agents per side and complete strict lists, keep
all proposer preferences and all other receivers' reports fixed. No receiver can obtain a
strictly preferred terminal partner by submitting another complete permutation. Both outcomes
are compared under that receiver's true order; neither omissions nor truncations are allowed.
For the empty market there is no receiver to deviate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 10.3, p. 189, asks for an instance and does not
assert a minimal size. The lower bound with complete reported lists is proved here. -/
theorem no_gain_small {n : ℕ} (hn : n < 3) (p r : Fin n → Equiv.Perm (Fin n)) (j : Fin n)
    (q : Equiv.Perm (Fin n)) (i h : Fin n) (hi : Partner p r j i)
    (hh : Partner p (Function.update r j q) j h) : ¬ r j h < r j i := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact Fin.elim0 j
  · rw [Subsingleton.elim h i]; exact lt_irrefl _
  · obtain ⟨a, b, rfl⟩ := covers_profiles p
    obtain ⟨c, d, rfl⟩ := covers_profiles r
    obtain ⟨e, rfl⟩ := cover2 q
    have term : ∀ a b c d, Finished (profile2 a b) (state (profile2 a b) (profile2 c d) 1) := by
      unfold Finished ExistsUnique; decide
    have changed : ∀ a b c d j e, Finished (profile2 a b)
        (state (profile2 a b) (Function.update (profile2 c d) j (bit e)) 1) := by
      unfold Finished ExistsUnique; decide
    have old := (partner_iff_of_finished _ _ (term a b c d) j i).mp hi
    have new := (partner_iff_of_finished _ _ (changed a b c d j e) j h).mp hh
    have ok : ∀ a b c d j e i h,
        offer (profile2 a b) (state (profile2 a b) (profile2 c d) 1) i = some j →
        offer (profile2 a b) (state (profile2 a b)
          (Function.update (profile2 c d) j (bit e)) 1) h = some j →
        ¬ profile2 c d j h < profile2 c d j i := by decide
    exact ok a b c d j e i h old new

/-- **Three agents per side is the minimum balanced size for a receiver gain.**
Among natural side sizes $n$ of balanced complete strict markets, the least size admitting
a profitable unilateral receiver report in proposer deferred acceptance is exactly three.
The altered report must be a complete permutation, no other list can change, and a strict
gain compares the partners from the two completed runs using the receiver's true positions.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 10.3, p. 189, asks for an instance, not a sharp
bound. The minimum over balanced complete markets is established here. -/
theorem least_size : IsLeast {n : ℕ | ∃ (p r : Fin n → Equiv.Perm (Fin n)) (j : Fin n)
    (q : Equiv.Perm (Fin n)) (i h : Fin n), Partner p r j i ∧
      Partner p (Function.update r j q) j h ∧ r j h < r j i} 3 := by
  constructor
  · obtain ⟨i, h, old, new, pref⟩ := (profitable_iff (Equiv.swap 0 2)).2.mpr rfl
    exact ⟨market.1, market.2, 0, Equiv.swap 0 2, i, h, old, new, pref⟩
  · rintro n ⟨p, r, j, q, i, h, old, new, gain⟩
    exact le_of_not_gt fun hn => no_gain_small hn p r j q i h old new gain

end MathlibExt.GameTheory.Matching.ReceiverDeviation
