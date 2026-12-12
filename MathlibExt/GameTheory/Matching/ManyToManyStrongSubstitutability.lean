/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ManyToMany

/-!
# Strongly substitutable preferences

Echenique and Oviedo's strong substitutability for the strict preferences over finite sets of
partners of `ManyToMany`: a partner chosen when added to a better set is also chosen when added to
a worse one. Substitutability (`IsSubstitutable`) asks this only of a set and its supersets.

## Main definitions

* `IsStronglySubstitutable P`: strong substitutability of a preference, and
  `Market.IsStronglySubstitutable m`: of every preference of a market.

## Main results

* `isStronglySubstitutable_of_separable`: separable preferences are strongly substitutable.
  `choice_eq_filter_of_separable` computes their choice: the acceptable members of the set.
* `IsStronglySubstitutable.isSubstitutable`: strongly substitutable preferences are
  substitutable.

## References

* F. Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*,
  Theoretical Economics 1 (2006), 233–273 (the published version, open access, the version read).
-/

@[expose] public section

set_option autoImplicit false

open Finset MathlibExt.Order

namespace MathlibExt.GameTheory.ManyToManyMatching

variable {α : Type*} [DecidableEq α]

/-- **Strongly substitutable preference.** In a many-to-many matching market, let $P(a)$ be the
preference of an agent $a$: a strict total order on the finite sets of possible partners of $a$,
where $S' \mathrel{P(a)} S$ says that $a$ prefers $S'$ to $S$, and let $\mathrm{Ch}(S, P(a))$ be
the most preferred subset of $S$. The preference $P(a)$ is *strongly substitutable* if, for all
sets $S, S'$ of possible partners of $a$ with $S' \mathrel{P(a)} S$ and every possible partner
$b$,

$$b \in \mathrm{Ch}(S' \cup \{b\}, P(a)) \implies b \in \mathrm{Ch}(S \cup \{b\}, P(a)).$$

In words, a partner chosen when added to a better set is also chosen when added to a worse one.
Substitutability asks this only when $S \subseteq S'$. A preference profile is strongly
substitutable if every agent's preference is.

Source: introduced here, for the strongly substitutable preferences of F. Echenique and J. Oviedo,
*A theory of stability in many-to-many matching markets*, Theoretical Economics 1 (2006),
233–273 (the published version, open access, the version read), Section 6.2, Definition 6.2
(p. 246), which is stated there for the subsets of a finite set of partners, and for preference
profiles. -/
def IsStronglySubstitutable (P : StrictTotalOrder (Finset α)) : Prop :=
  ∀ S S' : Finset α, P.lt S' S → ∀ b, b ∈ choice P (insert b S') → b ∈ choice P (insert b S)

-- The preferences of a market are strongly substitutable when every worker's and every firm's
-- preference is.
@[nolint docBlame]
def Market.IsStronglySubstitutable {W F : Type*} [DecidableEq W] [DecidableEq F]
    (m : Market W F) : Prop :=
  (∀ w, ManyToManyMatching.IsStronglySubstitutable (m.prefW w)) ∧
    ∀ f, ManyToManyMatching.IsStronglySubstitutable (m.prefF f)

/-! ### Separable preferences -/

-- The choice of a separable preference from a set is the set of its acceptable members, the
-- partners `b` with `{b} P ∅`.
theorem choice_eq_filter_of_separable {P : StrictTotalOrder (Finset α)}
    (h : ∀ (S : Finset α) (b : α), P.lt (insert b S) (S.erase b) ↔ P.lt {b} ∅)
    [DecidablePred fun b : α => P.lt {b} ∅] (S : Finset α) :
    choice P S = S.filter fun b => P.lt {b} ∅ := by
  set A := S.filter fun b => P.lt {b} ∅ with hA
  refine choice_eq_of_forall_lt P (filter_subset _ _) ?_
  -- Every other subset `T` of `S` is improved by a step toward `A`: adding a missing acceptable
  -- member or removing an unacceptable one.
  suffices H : ∀ n, ∀ T ⊆ S, (T \ A).card + (A \ T).card = n → T ≠ A → P.lt A T from
    fun T hT hne => H _ T hT rfl hne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT hn hne
    -- A step from `T` to a set `T'` that is better and nearer to `A`.
    have step : ∀ T' ⊆ S, P.lt T' T → (T' \ A).card + (A \ T').card < n → P.lt A T := by
      intro T' hT' hlt hcard
      by_cases hT'A : T' = A
      · rw [← hT'A]; exact hlt
      · exact P.trans (ih _ hcard T' hT' rfl hT'A) hlt
    by_cases hsub : A ⊆ T
    · -- `T` has an unacceptable member `b`; removing it is better.
      have hne' : ¬T ⊆ A := fun h' => hne (Subset.antisymm h' hsub)
      obtain ⟨b, hbT, hbA⟩ := not_subset.mp hne'
      have hbacc : ¬P.lt {b} ∅ := fun hb => hbA (mem_filter.mpr ⟨hT hbT, hb⟩)
      have hlt : P.lt (T.erase b) T := by
        have h1 := (h T b).not.mpr hbacc
        rw [insert_eq_of_mem hbT] at h1
        exact (P.total (Finset.erase_ne_self.mpr hbT)).resolve_right h1
      refine step (T.erase b) ((erase_subset b T).trans hT) hlt ?_
      have h1 : T.erase b \ A = (T \ A).erase b := by
        ext x; simp only [mem_sdiff, mem_erase]; tauto
      have h2 : A \ T.erase b = A \ T := by
        ext x; simp only [mem_sdiff, mem_erase]
        constructor
        · rintro ⟨hx, hx'⟩; exact ⟨hx, fun hxT => hx' ⟨fun hxb => hbA (hxb ▸ hx), hxT⟩⟩
        · rintro ⟨hx, hx'⟩; exact ⟨hx, fun h' => hx' h'.2⟩
      have hbmem : b ∈ T \ A := mem_sdiff.mpr ⟨hbT, hbA⟩
      rw [h1, h2, card_erase_of_mem hbmem]
      have : 0 < (T \ A).card := card_pos.mpr ⟨b, hbmem⟩
      omega
    · -- `A` has a member `b` missing from `T`; adding it is better.
      obtain ⟨b, hbA, hbT⟩ := not_subset.mp hsub
      have hbacc : P.lt {b} ∅ := (mem_filter.mp hbA).2
      have hlt : P.lt (insert b T) T := by
        have h1 := (h T b).mpr hbacc
        rwa [erase_eq_of_notMem hbT] at h1
      refine step (insert b T) (insert_subset ((mem_filter.mp hbA).1) hT) hlt ?_
      have h1 : insert b T \ A = T \ A := by
        ext x; simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨hx | hx, hx'⟩
          · exact absurd (hx ▸ hbA) hx'
          · exact ⟨hx, hx'⟩
        · rintro ⟨hx, hx'⟩; exact ⟨Or.inr hx, hx'⟩
      have h2 : A \ insert b T = (A \ T).erase b := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      have hbmem : b ∈ A \ T := mem_sdiff.mpr ⟨hbA, hbT⟩
      rw [h1, h2, card_erase_of_mem hbmem]
      have : 0 < (A \ T).card := card_pos.mpr ⟨b, hbmem⟩
      omega

/-- **Separable preferences are strongly substitutable.** In a many-to-many matching market, let
$P(a)$ be the preference of an agent $a$: a strict total order on the finite sets of possible
partners of $a$, where $S' \mathrel{P(a)} S$ says that $a$ prefers $S'$ to $S$, with
$\mathrm{Ch}(S, P(a))$ the most preferred subset of $S$. Let $P(a)$ be *separable*: for every set
$S$ of potential partners and every $b$, $S \cup \{b\} \mathrel{P(a)} S \setminus \{b\}$ if and
only if $\{b\} \mathrel{P(a)} \emptyset$, that is, $b$ is acceptable. Then $P(a)$ is strongly
substitutable: for all sets $S, S'$ of possible partners with $S' \mathrel{P(a)} S$ and every
possible partner $b$, $b \in \mathrm{Ch}(S' \cup \{b\}, P(a))$ implies
$b \in \mathrm{Ch}(S \cup \{b\}, P(a))$.

Source: derived here, for the discussion of strong substitutability in Section 6.3 (p. 247) of F.
Echenique and J. Oviedo, *A theory of stability in many-to-many matching markets*, Theoretical
Economics 1 (2006), 233–273 (the published version, open access, the version read), which
states, for agents without quotas and the subsets of a finite set of partners, that separability
implies strong substitutability, and omits the proof. -/
theorem isStronglySubstitutable_of_separable {P : StrictTotalOrder (Finset α)}
    (h : ∀ (S : Finset α) (b : α), P.lt (insert b S) (S.erase b) ↔ P.lt {b} ∅) :
    IsStronglySubstitutable P := by
  classical
  intro S S' _ b hb
  rw [choice_eq_filter_of_separable h] at hb ⊢
  exact mem_filter.mpr ⟨mem_insert_self b S, (mem_filter.mp hb).2⟩

/-! ### Strong substitutability implies substitutability -/

/-- **Strongly substitutable preferences are substitutable.** In a many-to-many matching market,
let $P(a)$ be the preference of an agent $a$: a strict total order on the finite sets of possible
partners of $a$, where $S' \mathrel{P(a)} S$ says that $a$ prefers $S'$ to $S$, with
$\mathrm{Ch}(S, P(a))$ the most preferred subset of $S$. If $P(a)$ is strongly substitutable (for
all sets $S, S'$ of possible partners with $S' \mathrel{P(a)} S$ and every possible partner $b$,
$b \in \mathrm{Ch}(S' \cup \{b\}, P(a))$ implies $b \in \mathrm{Ch}(S \cup \{b\}, P(a))$), then
it is substitutable: for all sets $S \subseteq S'$ of possible partners and every possible partner
$b$, $b \in \mathrm{Ch}(S' \cup \{b\}, P(a))$ implies $b \in \mathrm{Ch}(S \cup \{b\}, P(a))$.

Source: derived here, for Proposition 6.3 and its proof in Section 6.2 (p. 246) of F. Echenique
and J. Oviedo, *A theory of stability in many-to-many matching markets*, Theoretical Economics 1
(2006), 233–273 (the published version, open access, the version read), which are stated there
for the subsets of a finite set of partners. -/
theorem IsStronglySubstitutable.isSubstitutable {P : StrictTotalOrder (Finset α)}
    (h : IsStronglySubstitutable P) : IsSubstitutable P := by
  intro S S' hSS' b hb
  set C' := choice P (insert b S') with hC'
  have hsub : insert b S ⊆ insert b S' := insert_subset_insert b hSS'
  by_cases hC : C' = insert b S
  · -- The best subset of the larger set is the smaller set itself.
    have : choice P (insert b S) = C' := choice_eq_of_subset P (hC ▸ subset_rfl) hsub
    rw [this]
    exact hb
  · -- Otherwise the choice is preferred to the smaller set, and is its own choice.
    have hlt : P.lt C' (insert b S) := (choice_spec P (insert b S')).2 _ hsub (Ne.symm hC)
    have hbC : b ∈ choice P (insert b C') := by
      rw [insert_eq_of_mem hb, hC', choice_choice]
      exact hb
    have := h (insert b S) C' hlt b hbC
    rwa [insert_idem] at this

end MathlibExt.GameTheory.ManyToManyMatching
