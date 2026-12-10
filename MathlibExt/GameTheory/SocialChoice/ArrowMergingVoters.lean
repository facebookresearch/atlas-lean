/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.Arrow
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Merging two voters preserves counterexamples to Arrow's theorem

Lin and Tang's inductive proof of Arrow's theorem lowers the number of voters one at a time: for
`n ≥ 2` and finitely many alternatives, at least three, a social welfare function for `n + 1`
voters that satisfies the Pareto condition and independence of irrelevant alternatives (IIA) and is
not dictatorial gives one for `n` voters with the same three properties.

The new function makes two voters agree. For voters `x ≠ y` of `Fin (n + 1)`, it applies the old
function to the profile in which `x` copies the ballot of `y`, the other `n` voters being numbered
by `Fin n` through `Fin.succAbove x`. Each such function satisfies the Pareto condition and IIA,
and the proof shows, from IIA alone, that if all of them were dictatorial then so would be the old
function.

## Main results

* `exists_isPareto_isIIA_not_isDictatorial_of_succ`: merging two voters preserves counterexamples
  to Arrow's theorem.

## Implementation notes

The proof is that of Lemma 2 in Lin and Tang (2008), and does not use Arrow's theorem. When the
function that merges a pair of voters is dictatorial, its dictator decides, at every profile at
which the pair rank two alternatives alike, how the old function ranks them: call it a server of
the pair. Among three voters, two rank any two alternatives alike, so a server common to the three
pairs of them is a dictator. A profile at which the three voters agree shows that a server outside
the three is common to the three pairs. When every server is one of the three voters, the eight
possible cases of the source either give a common server or a profile, ranking three alternatives
first, at which the comparisons the servers force form a cycle.

## References

* F. Lin and P. Tang, "Computer-Aided Proofs of Arrow's and Other Impossibility Theorems",
  Proceedings of the 23rd AAAI Conference on Artificial Intelligence (AAAI 2008), Lemma 2 and its
  proof.
-/

public section

namespace MathlibExt.GameTheory.SocialChoice.ArrowWanted

variable {Alt : Type*}

/-! ### Merging two voters -/

-- The function for the voters `Fin n` that applies `F` to the profile in which voter `x` copies
-- the ballot of voter `x.succAbove y`, the other voters being numbered by `x.succAbove`.
private def mergeVoters {n : ℕ} (F : SocialWelfareFunction Alt (Fin (n + 1))) (x : Fin (n + 1))
    (y : Fin n) : SocialWelfareFunction Alt (Fin n) :=
  fun q => F (Fin.insertNth (α := fun _ => StrictTotalOrder Alt) x (q y) q)

private theorem mergeVoters_isPareto {n : ℕ} {F : SocialWelfareFunction Alt (Fin (n + 1))}
    (hF : IsPareto F) (x : Fin (n + 1)) (y : Fin n) : IsPareto (mergeVoters F x y) := by
  intro q a b hq
  apply hF
  rw [Fin.forall_iff_succAbove x]
  exact ⟨by simpa using hq y, fun k => by simpa using hq k⟩

private theorem mergeVoters_isIIA {n : ℕ} {F : SocialWelfareFunction Alt (Fin (n + 1))}
    (hF : IsIIA F) (x : Fin (n + 1)) (y : Fin n) : IsIIA (mergeVoters F x y) := by
  intro q₁ q₂ a b hq
  apply hF
  rw [Fin.forall_iff_succAbove x]
  exact ⟨by simpa using hq y, fun k => by simpa using hq k⟩

/-! ### Servers of pairs of voters -/

-- A voter `s` serves the pair `x`, `y` for `F` if, at every profile at which `x` and `y` compare
-- two alternatives alike, `F` compares them as `s` does.
private def Serves {V : Type*} (F : SocialWelfareFunction Alt V) (x y s : V) : Prop :=
  ∀ (p : Profile Alt V) (a b : Alt), ((p x).lt a b ↔ (p y).lt a b) → ((F p).lt a b ↔ (p s).lt a b)

private theorem Serves.left_of_right {V : Type*} {F : SocialWelfareFunction Alt V} {x y : V}
    (h : Serves F x y y) : Serves F x y x :=
  fun p a b hxy => (h p a b hxy).trans hxy.symm

-- A dictator's ballot compares any two alternatives as the social order does.
private theorem lt_iff_of_isDictator {V : Type*} {F : SocialWelfareFunction Alt V} {d : V}
    (hd : IsDictator F d) (p : Profile Alt V) (a b : Alt) : (F p).lt a b ↔ (p d).lt a b := by
  refine ⟨fun h => ?_, hd p a b⟩
  have hab : a ≠ b := fun e => (F p).irrefl a (e ▸ h)
  rcases (p d).total hab with h' | h'
  · exact h'
  · exact absurd ((F p).trans h (hd p b a h')) ((F p).irrefl a)

-- The dictator of the function that merges `x` and `x.succAbove y` serves that pair.
private theorem serves_of_isDictator_mergeVoters {n : ℕ}
    {F : SocialWelfareFunction Alt (Fin (n + 1))} (hF : IsIIA F) {x : Fin (n + 1)} {y d : Fin n}
    (hd : IsDictator (mergeVoters F x y) d) : Serves F x (x.succAbove y) (x.succAbove d) := by
  intro p a b hxy
  refine Iff.trans ?_ (lt_iff_of_isDictator hd (fun k => p (x.succAbove k)) a b)
  apply hF
  rw [Fin.forall_iff_succAbove x]
  exact ⟨by simpa using hxy, fun k => by simp⟩

-- A server common to the three pairs of three voters is a dictator: two of the three voters
-- compare any two alternatives alike.
private theorem isDictator_of_serves {V : Type*} {F : SocialWelfareFunction Alt V}
    {i₁ i₂ i₃ s : V} (h₁₂ : Serves F i₁ i₂ s) (h₁₃ : Serves F i₁ i₃ s) (h₂₃ : Serves F i₂ i₃ s) :
    IsDictator F s := by
  intro p a b hs
  by_cases h₁ : (p i₁).lt a b <;> by_cases h₂ : (p i₂).lt a b
  · exact (h₁₂ p a b (iff_of_true h₁ h₂)).mpr hs
  · by_cases h₃ : (p i₃).lt a b
    · exact (h₁₃ p a b (iff_of_true h₁ h₃)).mpr hs
    · exact (h₂₃ p a b (iff_of_false h₂ h₃)).mpr hs
  · by_cases h₃ : (p i₃).lt a b
    · exact (h₂₃ p a b (iff_of_true h₂ h₃)).mpr hs
    · exact (h₁₃ p a b (iff_of_false h₁ h₃)).mpr hs
  · exact (h₁₂ p a b (iff_of_false h₁ h₂)).mpr hs

/-! ### Orders and profiles on three alternatives -/

-- A finite type has a strict total order, from a numbering of its elements.
private theorem nonempty_strictTotalOrder_of_finite [Finite Alt] :
    Nonempty (StrictTotalOrder Alt) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin Alt
  exact ⟨StrictTotalOrder.mk (fun u v => (e u : ℕ) < e v) (fun _ => lt_irrefl _)
    (fun h₁ h₂ => h₁.trans h₂) (fun h => lt_or_gt_of_ne fun h' => h (e.injective (Fin.ext h')))⟩

-- The place of `w` in the list `x`, `y`, `z`, and `3` for every other alternative.
private def pos3 [DecidableEq Alt] (x y z w : Alt) : ℕ :=
  if w = x then 0 else if w = y then 1 else if w = z then 2 else 3

-- The strict total order that ranks `x`, then `y`, then `z` before every other alternative, and
-- the other alternatives as `o` does.
private def top3 [DecidableEq Alt] (o : StrictTotalOrder Alt) (x y z : Alt) :
    StrictTotalOrder Alt :=
  StrictTotalOrder.mk
    (fun u v => pos3 x y z u < pos3 x y z v ∨ (pos3 x y z u = pos3 x y z v ∧ o.lt u v))
    (fun u h => h.elim (lt_irrefl _) fun h => o.irrefl u h.2)
    (fun {u v w} h₁ h₂ => by
      rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inl (lt_of_lt_of_eq h₁ h₂)
      · exact Or.inl (lt_of_eq_of_lt h₁ h₂)
      · exact Or.inr ⟨h₁.trans h₂, o.trans h₁' h₂'⟩)
    (fun {u v} h => by
      rcases lt_trichotomy (pos3 x y z u) (pos3 x y z v) with h' | h' | h'
      · exact Or.inl (Or.inl h')
      · rcases o.total h with h'' | h''
        · exact Or.inl (Or.inr ⟨h', h''⟩)
        · exact Or.inr (Or.inr ⟨h'.symm, h''⟩)
      · exact Or.inr (Or.inl h'))

private theorem top3_lt [DecidableEq Alt] (o : StrictTotalOrder Alt) (x y z u v : Alt) :
    (top3 o x y z).lt u v ↔
      pos3 x y z u < pos3 x y z v ∨ (pos3 x y z u = pos3 x y z v ∧ o.lt u v) :=
  Iff.rfl

-- The profile at which `i₁`, `i₂` and `i₃` submit `r₁`, `r₂` and `r₃`, and every other voter `r₁`.
private def prof3 {V : Type*} [DecidableEq V] (i₁ i₂ i₃ : V) (r₁ r₂ r₃ : StrictTotalOrder Alt) :
    Profile Alt V :=
  fun k => if k = i₁ then r₁ else if k = i₂ then r₂ else if k = i₃ then r₃ else r₁

-- Servers that force the comparisons `a < b`, `b < c` and `c < a` at one profile contradict the
-- transitivity of the social order.
private theorem false_of_serves {V : Type*} {F : SocialWelfareFunction Alt V}
    {i₁ i₂ i₃ s₁₂ s₁₃ s₂₃ : V} (h₁₂ : Serves F i₁ i₂ s₁₂) (h₁₃ : Serves F i₁ i₃ s₁₃)
    (h₂₃ : Serves F i₂ i₃ s₂₃) (p : Profile Alt V) {a b c : Alt}
    (e₁₂ : (p i₁).lt a b ↔ (p i₂).lt a b) (e₁₃ : (p i₁).lt b c ↔ (p i₃).lt b c)
    (e₂₃ : (p i₂).lt c a ↔ (p i₃).lt c a)
    (t₁₂ : (p s₁₂).lt a b) (t₁₃ : (p s₁₃).lt b c) (t₂₃ : (p s₂₃).lt c a) : False :=
  (F p).irrefl a ((F p).trans ((F p).trans ((h₁₂ p a b e₁₂).mpr t₁₂) ((h₁₃ p b c e₁₃).mpr t₁₃))
    ((h₂₃ p c a e₂₃).mpr t₂₃))

-- A server `s` of one pair of voters, both other than `s`, is the server of every other such
-- pair: at a profile at which every voter other than `s` submits one ballot and `s` another,
-- the social order is that of each server.
private theorem eq_of_serves {V : Type*} {F : SocialWelfareFunction Alt V} {a b : Alt}
    (hab : a ≠ b) (o : StrictTotalOrder Alt) {x y x' y' s t : V} (hs : Serves F x y s)
    (ht : Serves F x' y' t) (hx : x ≠ s) (hy : y ≠ s) (hx' : x' ≠ s) (hy' : y' ≠ s) : t = s := by
  classical
  by_contra hts
  let p : Profile Alt V := fun k => if k = s then top3 o b a a else top3 o a b b
  have h₁ := hs p a b (by simp [p, hx, hy])
  have h₂ := ht p a b (by simp [p, hx', hy'])
  have hσ : (p t).lt a b := by simp [p, hts, top3_lt, pos3, hab.symm]
  have hτ : ¬(p s).lt a b := by simp [p, top3_lt, pos3, hab]
  exact hτ (h₁.mp (h₂.mpr hσ))

/-! ### Some merged function is not dictatorial -/

-- If every function that merges two voters is dictatorial, then so is `F`.
private theorem isDictatorial_of_forall_isDictatorial_mergeVoters [Finite Alt] {n : ℕ} (hn : 2 ≤ n)
    {F : SocialWelfareFunction Alt (Fin (n + 1))} (hF : IsIIA F) {a b c : Alt} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (h : ∀ x y, IsDictatorial (mergeVoters F x y)) :
    IsDictatorial F := by
  classical
  obtain ⟨o⟩ := nonempty_strictTotalOrder_of_finite (Alt := Alt)
  obtain ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃⟩ : ∃ i₁ i₂ i₃ : Fin (n + 1), i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
      by simp [Fin.ext_iff]⟩
  -- The servers of the three pairs, from the dictators of the functions that merge them.
  obtain ⟨y₁₂, hy₁₂⟩ := Fin.exists_succAbove_eq h₁₂.symm
  obtain ⟨y₁₃, hy₁₃⟩ := Fin.exists_succAbove_eq h₁₃.symm
  obtain ⟨y₂₃, hy₂₃⟩ := Fin.exists_succAbove_eq h₂₃.symm
  obtain ⟨d₁₂, hd₁₂⟩ := h i₁ y₁₂
  obtain ⟨d₁₃, hd₁₃⟩ := h i₁ y₁₃
  obtain ⟨d₂₃, hd₂₃⟩ := h i₂ y₂₃
  have S₁₂ := serves_of_isDictator_mergeVoters hF hd₁₂
  have S₁₃ := serves_of_isDictator_mergeVoters hF hd₁₃
  have S₂₃ := serves_of_isDictator_mergeVoters hF hd₂₃
  rw [hy₁₂] at S₁₂
  rw [hy₁₃] at S₁₃
  rw [hy₂₃] at S₂₃
  have n₁₂ : i₁.succAbove d₁₂ ≠ i₁ := Fin.succAbove_ne _ _
  have n₁₃ : i₁.succAbove d₁₃ ≠ i₁ := Fin.succAbove_ne _ _
  have n₂₃ : i₂.succAbove d₂₃ ≠ i₂ := Fin.succAbove_ne _ _
  generalize i₁.succAbove d₁₂ = s₁₂ at S₁₂ n₁₂
  generalize i₁.succAbove d₁₃ = s₁₃ at S₁₃ n₁₃
  generalize i₂.succAbove d₂₃ = s₂₃ at S₂₃ n₂₃
  -- A server outside the three voters serves the three pairs.
  by_cases o₁₂ : s₁₂ ≠ i₂ ∧ s₁₂ ≠ i₃
  · have e₁₃ := eq_of_serves hab o S₁₂ S₁₃ n₁₂.symm o₁₂.1.symm n₁₂.symm o₁₂.2.symm
    have e₂₃ := eq_of_serves hab o S₁₂ S₂₃ n₁₂.symm o₁₂.1.symm o₁₂.1.symm o₁₂.2.symm
    exact ⟨s₁₂, isDictator_of_serves S₁₂ (e₁₃ ▸ S₁₃) (e₂₃ ▸ S₂₃)⟩
  by_cases o₁₃ : s₁₃ ≠ i₂ ∧ s₁₃ ≠ i₃
  · have e₁₂ := eq_of_serves hab o S₁₃ S₁₂ n₁₃.symm o₁₃.2.symm n₁₃.symm o₁₃.1.symm
    have e₂₃ := eq_of_serves hab o S₁₃ S₂₃ n₁₃.symm o₁₃.2.symm o₁₃.1.symm o₁₃.2.symm
    exact ⟨s₁₃, isDictator_of_serves (e₁₂ ▸ S₁₂) S₁₃ (e₂₃ ▸ S₂₃)⟩
  by_cases o₂₃ : s₂₃ ≠ i₁ ∧ s₂₃ ≠ i₃
  · have e₁₂ := eq_of_serves hab o S₂₃ S₁₂ n₂₃.symm o₂₃.2.symm o₂₃.1.symm n₂₃.symm
    have e₁₃ := eq_of_serves hab o S₂₃ S₁₃ n₂₃.symm o₂₃.2.symm o₂₃.1.symm o₂₃.2.symm
    exact ⟨s₂₃, isDictator_of_serves (e₁₂ ▸ S₁₂) (e₁₃ ▸ S₁₃) S₂₃⟩
  -- Every server is one of the three voters: the eight cases of the source.
  have m₁₂ : s₁₂ = i₂ ∨ s₁₂ = i₃ := by tauto
  have m₁₃ : s₁₃ = i₂ ∨ s₁₃ = i₃ := by tauto
  have m₂₃ : s₂₃ = i₁ ∨ s₂₃ = i₃ := by tauto
  clear h hd₁₂ hd₁₃ hd₂₃ hy₁₂ hy₁₃ hy₂₃ n₁₂ n₁₃ n₂₃ o₁₂ o₁₃ o₂₃ hF
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  have h₂₁ := h₁₂.symm
  have h₃₁ := h₁₃.symm
  have h₃₂ := h₂₃.symm
  rcases m₁₂ with e₁₂ | e₁₂ <;> rcases m₁₃ with e₁₃ | e₁₃ <;> rcases m₂₃ with e₂₃ | e₂₃ <;>
    rw [e₁₂] at S₁₂ <;> rw [e₁₃] at S₁₃ <;> rw [e₂₃] at S₂₃
  · -- The servers `i₂`, `i₂`, `i₁`.
    refine (false_of_serves S₁₂ S₁₃ S₂₃
      (prof3 i₁ i₂ i₃ (top3 o c a b) (top3 o a b c) (top3 o a c b)) (a := a) (b := b) (c := c)
      ?_ ?_ ?_ ?_ ?_ ?_).elim <;>
    simp [prof3, top3_lt, pos3, *]
  · -- The servers `i₂`, `i₂`, `i₃`: `i₂` serves the three pairs.
    exact ⟨i₂, isDictator_of_serves S₁₂ S₁₃ S₂₃.left_of_right⟩
  · -- The servers `i₂`, `i₃`, `i₁`: `i₁` serves the three pairs.
    exact ⟨i₁, isDictator_of_serves S₁₂.left_of_right S₁₃.left_of_right S₂₃⟩
  · -- The servers `i₂`, `i₃`, `i₃`.
    refine (false_of_serves S₁₂ S₁₃ S₂₃
      (prof3 i₁ i₂ i₃ (top3 o a b c) (top3 o c a b) (top3 o b c a)) (a := a) (b := b) (c := c)
      ?_ ?_ ?_ ?_ ?_ ?_).elim <;>
    simp [prof3, top3_lt, pos3, *]
  · -- The servers `i₃`, `i₂`, `i₁`.
    refine (false_of_serves S₁₂ S₁₃ S₂₃
      (prof3 i₁ i₂ i₃ (top3 o c b a) (top3 o b a c) (top3 o a c b)) (a := a) (b := b) (c := c)
      ?_ ?_ ?_ ?_ ?_ ?_).elim <;>
    simp [prof3, top3_lt, pos3, *]
  · -- The servers `i₃`, `i₂`, `i₃`.
    refine (false_of_serves S₁₂ S₁₃ S₂₃
      (prof3 i₁ i₂ i₃ (top3 o c b a) (top3 o b c a) (top3 o c a b)) (a := a) (b := b) (c := c)
      ?_ ?_ ?_ ?_ ?_ ?_).elim <;>
    simp [prof3, top3_lt, pos3, *]
  · -- The servers `i₃`, `i₃`, `i₁`.
    refine (false_of_serves S₁₂ S₁₃ S₂₃
      (prof3 i₁ i₂ i₃ (top3 o b c a) (top3 o b a c) (top3 o a b c)) (a := a) (b := b) (c := c)
      ?_ ?_ ?_ ?_ ?_ ?_).elim <;>
    simp [prof3, top3_lt, pos3, *]
  · -- The servers `i₃`, `i₃`, `i₃`: `i₃` serves the three pairs.
    exact ⟨i₃, isDictator_of_serves S₁₂ S₁₃ S₂₃⟩

/-! ### Main result -/

/-- **Merging two voters preserves counterexamples to Arrow's theorem.** Let $n \ge 2$, and let
the alternatives form a finite type with at least three distinct elements. If some social welfare
function for the $n + 1$ voters `Fin (n + 1)` and these alternatives, which assigns a strict
total order of the alternatives to each profile of strict total orders (one per voter), satisfies
the Pareto condition and independence of irrelevant alternatives and is not dictatorial, then some
social welfare function for the $n$ voters `Fin n` and the same alternatives satisfies the Pareto
condition and independence of irrelevant alternatives and is not dictatorial.

Source: F. Lin and P. Tang, "Computer-Aided Proofs of Arrow's and Other Impossibility Theorems",
Proceedings of the 23rd AAAI Conference on Artificial Intelligence (AAAI 2008), Lemma 2; journal
version P. Tang and F. Lin, "Computer-aided proofs of Arrow's and other impossibility theorems",
Artificial Intelligence (2009). -/
theorem exists_isPareto_isIIA_not_isDictatorial_of_succ [Finite Alt] {n : ℕ} (hn : 2 ≤ n)
    (hAlt : ∃ a b c : Alt, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (h : ∃ F : SocialWelfareFunction Alt (Fin (n + 1)),
      IsPareto F ∧ IsIIA F ∧ ¬IsDictatorial F) :
    ∃ G : SocialWelfareFunction Alt (Fin n), IsPareto G ∧ IsIIA G ∧ ¬IsDictatorial G := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hAlt
  obtain ⟨F, hP, hI, hD⟩ := h
  by_contra hG
  push Not at hG
  exact hD (isDictatorial_of_forall_isDictatorial_mergeVoters hn hI hab hac hbc
    fun x y => hG _ (mergeVoters_isPareto hP x y) (mergeVoters_isIIA hI x y))

end MathlibExt.GameTheory.SocialChoice.ArrowWanted
