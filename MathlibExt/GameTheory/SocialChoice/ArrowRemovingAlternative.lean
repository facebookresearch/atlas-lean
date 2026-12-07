/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.Arrow
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Removing an alternative preserves counterexamples to Arrow's theorem

Lin and Tang's inductive proof of Arrow's theorem lowers the number of alternatives one at a time:
for `m ≥ 3`, a social welfare function for `m + 1` alternatives that satisfies the Pareto condition
and independence of irrelevant alternatives (IIA) and is not dictatorial gives one for `m`
alternatives and the same voters with the same three properties.

The new function removes an alternative `a`: it applies the old function to the profile in which
every voter ranks `a` last, and compares the other alternatives as the social order does. Each such
function satisfies the Pareto condition and IIA, and the proof shows, from IIA and the old
function's non-dictatorship alone, that for some `a` it is not dictatorial. A bijection between the
remaining alternatives and any set of `m` alternatives then carries it over.

## Main results

* `exists_isPareto_isIIA_not_isDictatorial_of_card_eq_add_one`: removing an alternative preserves
  counterexamples to Arrow's theorem.

## Implementation notes

The proof is that of Lemma 1 in Lin and Tang (2008), and does not use Arrow's theorem. By IIA,
moving `a` to the bottom of every ballot changes no social comparison of two other alternatives, so
a dictator of the function without `a` decides how the old function compares any two alternatives
other than `a`. If the function without `b` has a dictator `d₁`, the old function's
non-dictatorship gives a profile and alternatives `c`, `d` that `d₁` ranks one way and the social
order the other. For an alternative `e` other than `b`, `c` and `d`, a dictator of the function
without `e` is then neither `d₁`, by `c` and `d`, nor another voter, by two alternatives other than
`b` and `e` that the two voters rank in opposite orders. The proof uses neither that there are
finitely many voters nor that there are at least two, so the statement allows any set of voters.

## References

* F. Lin and P. Tang, "Computer-Aided Proofs of Arrow's and Other Impossibility Theorems",
  Proceedings of the 23rd AAAI Conference on Artificial Intelligence (AAAI 2008), Lemma 1 and its
  proof.
-/

public section

namespace MathlibExt.GameTheory.SocialChoice.ArrowWanted

variable {Alt Voter : Type*}

/-! ### Orders through an injection, with an alternative ranked last, and reversed -/

-- The strict total order that `o` induces through the injective map `f`.
private def comapOrder {β : Type*} (f : Alt → β) (hf : Function.Injective f)
    (o : StrictTotalOrder β) : StrictTotalOrder Alt :=
  StrictTotalOrder.mk (fun u v => o.lt (f u) (f v)) (fun u => o.irrefl (f u))
    (fun h₁ h₂ => o.trans h₁ h₂) (fun h => o.total (hf.ne h))

private theorem comapOrder_lt {β : Type*} (f : Alt → β) (hf : Function.Injective f)
    (o : StrictTotalOrder β) (u v : Alt) : (comapOrder f hf o).lt u v ↔ o.lt (f u) (f v) :=
  Iff.rfl

-- The strict total order that ranks `a` last and the other alternatives as `o` does.
private def lastOrder [DecidableEq Alt] (a : Alt) (o : StrictTotalOrder {x // x ≠ a}) :
    StrictTotalOrder Alt :=
  StrictTotalOrder.mk
    (fun u v => if hu : u = a then False else if hv : v = a then True else o.lt ⟨u, hu⟩ ⟨v, hv⟩)
    (fun u => by
      by_cases hu : u = a
      · simp [hu]
      · simpa [hu] using o.irrefl ⟨u, hu⟩)
    (fun {u v w} h₁ h₂ => by
      by_cases hu : u = a
      · simp [hu] at h₁
      by_cases hv : v = a
      · simp [hv] at h₂
      by_cases hw : w = a
      · simp [hu, hw]
      simp only [hu, hv, hw, ↓reduceDIte] at h₁ h₂ ⊢
      exact o.trans h₁ h₂)
    (fun {u v} h => by
      by_cases hu : u = a <;> by_cases hv : v = a
      · exact absurd (hu.trans hv.symm) h
      · simp [hu, hv]
      · simp [hu, hv]
      · simpa [hu, hv] using
          o.total (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) fun e => h (congrArg Subtype.val e))

private theorem lastOrder_lt [DecidableEq Alt] {a : Alt} (o : StrictTotalOrder {x // x ≠ a})
    {u v : Alt} (hu : u ≠ a) (hv : v ≠ a) : (lastOrder a o).lt u v ↔ o.lt ⟨u, hu⟩ ⟨v, hv⟩ := by
  change (if hu : u = a then False else if hv : v = a then True else o.lt ⟨u, hu⟩ ⟨v, hv⟩) ↔ _
  simp only [hu, hv, ↓reduceDIte]

-- The reverse of a strict total order.
private def revOrder (o : StrictTotalOrder Alt) : StrictTotalOrder Alt :=
  StrictTotalOrder.mk (fun u v => o.lt v u) (fun u => o.irrefl u) (fun h₁ h₂ => o.trans h₂ h₁)
    (fun h => (o.total h).symm)

private theorem revOrder_lt (o : StrictTotalOrder Alt) (u v : Alt) :
    (revOrder o).lt u v ↔ o.lt v u :=
  Iff.rfl

/-! ### Removing an alternative -/

-- The function for the alternatives other than `a` that applies `F` to the profile in which every
-- voter ranks `a` last, and compares the other alternatives as the social order does.
private def removeAlt [DecidableEq Alt] (F : SocialWelfareFunction Alt Voter) (a : Alt) :
    SocialWelfareFunction {x // x ≠ a} Voter :=
  fun q => comapOrder Subtype.val Subtype.val_injective (F fun i => lastOrder a (q i))

private theorem removeAlt_isPareto [DecidableEq Alt] {F : SocialWelfareFunction Alt Voter}
    (hF : IsPareto F) (a : Alt) : IsPareto (removeAlt F a) := fun q x y h =>
  hF _ _ _ fun i => (lastOrder_lt (q i) x.2 y.2).mpr (h i)

private theorem removeAlt_isIIA [DecidableEq Alt] {F : SocialWelfareFunction Alt Voter}
    (hF : IsIIA F) (a : Alt) : IsIIA (removeAlt F a) := fun q₁ q₂ x y h =>
  hF _ _ _ _ fun i => by rw [lastOrder_lt _ x.2 y.2, lastOrder_lt _ x.2 y.2]; exact h i

-- Moving `a` to the bottom of every ballot changes no social comparison of other alternatives.
private theorem lt_iff_lt_lastOrder [DecidableEq Alt] {F : SocialWelfareFunction Alt Voter}
    (hF : IsIIA F) (p : Profile Alt Voter) {a u v : Alt} (hu : u ≠ a) (hv : v ≠ a) :
    (F p).lt u v ↔
      (F fun i => lastOrder a (comapOrder Subtype.val Subtype.val_injective (p i))).lt u v :=
  hF _ _ _ _ fun i => by rw [lastOrder_lt _ hu hv]; rfl

-- A dictator of the function without `a` decides how `F` compares two alternatives other than
-- `a`, at every profile.
private theorem lt_of_isDictator_removeAlt [DecidableEq Alt]
    {F : SocialWelfareFunction Alt Voter} (hF : IsIIA F) {a : Alt} {d : Voter}
    (hd : IsDictator (removeAlt F a) d) (p : Profile Alt Voter) {u v : Alt} (hu : u ≠ a)
    (hv : v ≠ a) (h : (p d).lt u v) : (F p).lt u v :=
  (lt_iff_lt_lastOrder hF p hu hv).mpr
    (hd (fun i => comapOrder Subtype.val Subtype.val_injective (p i)) ⟨u, hu⟩ ⟨v, hv⟩ h)

-- With at least four alternatives, removing some alternative leaves a function that is not
-- dictatorial.
private theorem exists_not_isDictatorial_removeAlt [Fintype Alt] [DecidableEq Alt]
    (h4 : 4 ≤ Fintype.card Alt) {F : SocialWelfareFunction Alt Voter} (hF : IsIIA F)
    (hD : ¬IsDictatorial F) : ∃ a, ¬IsDictatorial (removeAlt F a) := by
  classical
  obtain ⟨b⟩ : Nonempty Alt := Fintype.card_pos_iff.mp (by omega)
  by_contra hall
  push Not at hall
  -- The dictator `d₁` without `b` is no dictator of `F`.
  obtain ⟨d₁, hd₁⟩ := hall b
  have hn₁ : ¬IsDictator F d₁ := fun h => hD ⟨d₁, h⟩
  simp only [IsDictator, not_forall] at hn₁
  obtain ⟨p, c, d, hcd, hn⟩ := hn₁
  -- An alternative `e` other than `b`, `c` and `d`.
  have h3 : ({b, c, d} : Finset Alt).card < (Finset.univ : Finset Alt).card := by
    have := Finset.card_le_three (a := b) (b := c) (c := d)
    rw [Finset.card_univ]
    omega
  obtain ⟨e, -, he⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  obtain ⟨heb, hec, hed⟩ := he
  obtain ⟨d₂, hd₂⟩ := hall e
  by_cases h₁₂ : d₂ = d₁
  · -- The same dictator without `e` makes `F` rank `c` above `d` at `p`.
    subst h₁₂
    exact hn (lt_of_isDictator_removeAlt hF hd₂ p (Ne.symm hec) (Ne.symm hed) hcd)
  · -- Two alternatives other than `b` and `e`, which `d₁` and `d₂` rank in opposite orders.
    have h2 : 1 < (Finset.univ \ {b, e} : Finset Alt).card := by
      have := Finset.card_le_two (a := b) (b := e)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    obtain ⟨a₁, ha₁, a₂, ha₂, h₁₂'⟩ := Finset.one_lt_card.mp h2
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at ha₁ ha₂
    obtain ⟨o, ho⟩ : ∃ o : StrictTotalOrder Alt, o.lt a₁ a₂ :=
      ((p d₁).total h₁₂').elim (fun h => ⟨p d₁, h⟩) fun h => ⟨revOrder (p d₁), h⟩
    let p' : Profile Alt Voter := fun k => if k = d₁ then o else revOrder o
    have h₁ : (F p').lt a₁ a₂ :=
      lt_of_isDictator_removeAlt hF hd₁ p' ha₁.1 ha₂.1 (by simpa [p'] using ho)
    have h₂ : (F p').lt a₂ a₁ :=
      lt_of_isDictator_removeAlt hF hd₂ p' ha₂.2 ha₁.2 (by simpa [p', h₁₂, revOrder_lt] using ho)
    exact (F p').irrefl a₁ ((F p').trans h₁ h₂)

/-! ### Relabelling the alternatives -/

-- The function for the alternatives `β` that `G` gives through the bijection `e`.
private def relabel {β : Type*} (e : Alt ≃ β) (G : SocialWelfareFunction Alt Voter) :
    SocialWelfareFunction β Voter :=
  fun q => comapOrder e.symm e.symm.injective (G fun i => comapOrder e e.injective (q i))

private theorem relabel_isPareto {β : Type*} (e : Alt ≃ β) {G : SocialWelfareFunction Alt Voter}
    (hG : IsPareto G) : IsPareto (relabel e G) := fun q x y h =>
  hG _ _ _ fun i => by simpa [comapOrder_lt] using h i

private theorem relabel_isIIA {β : Type*} (e : Alt ≃ β) {G : SocialWelfareFunction Alt Voter}
    (hG : IsIIA G) : IsIIA (relabel e G) := fun q₁ q₂ x y h =>
  hG _ _ _ _ fun i => by simpa [comapOrder_lt] using h i

-- A dictator of the relabelled function is one of `G`, which compares two alternatives at every
-- profile as at the profile it gets back through `e`, by independence of irrelevant alternatives.
private theorem not_isDictatorial_relabel {β : Type*} (e : Alt ≃ β)
    {G : SocialWelfareFunction Alt Voter} (hI : IsIIA G) (hD : ¬IsDictatorial G) :
    ¬IsDictatorial (relabel e G) := by
  rintro ⟨d, hd⟩
  refine hD ⟨d, fun p x y h => ?_⟩
  have h' := hd (fun i => comapOrder e.symm e.symm.injective (p i)) (e x) (e y)
    (by simpa [comapOrder_lt] using h)
  simp only [relabel, comapOrder_lt, Equiv.symm_apply_apply] at h'
  exact (hI _ _ _ _ fun i => by simp [comapOrder_lt]).mp h'

/-! ### Main result -/

/-- **Removing an alternative preserves counterexamples to Arrow's theorem.** Let $m \ge 3$, let
the voters form any set $N$, and let $O$ and $O'$ be finite sets of $m + 1$ and $m$ alternatives. If
some social welfare function for the voters $N$ and the alternatives $O$, which assigns a strict
total order of $O$ to each profile of strict total orders of $O$ (one per voter), satisfies the
Pareto condition and independence of irrelevant alternatives and is not dictatorial, then some
social welfare function for the voters $N$ and the alternatives $O'$ satisfies the Pareto condition
and independence of irrelevant alternatives and is not dictatorial.

Source's version: Lin and Tang state it for a finite set of $n \ge 2$ voters (Lemma 1).

Source: F. Lin and P. Tang, "Computer-Aided Proofs of Arrow's and Other Impossibility Theorems",
Proceedings of the 23rd AAAI Conference on Artificial Intelligence (AAAI 2008), Lemma 1; journal
version P. Tang and F. Lin, "Computer-aided proofs of Arrow's and other impossibility theorems",
Artificial Intelligence (2009). -/
theorem exists_isPareto_isIIA_not_isDictatorial_of_card_eq_add_one {Alt' : Type*} [Finite Alt]
    [Finite Alt'] (hm : 3 ≤ Nat.card Alt') (hcard : Nat.card Alt = Nat.card Alt' + 1)
    (h : ∃ F : SocialWelfareFunction Alt Voter, IsPareto F ∧ IsIIA F ∧ ¬IsDictatorial F) :
    ∃ G : SocialWelfareFunction Alt' Voter, IsPareto G ∧ IsIIA G ∧ ¬IsDictatorial G := by
  classical
  have := Fintype.ofFinite Alt
  have := Fintype.ofFinite Alt'
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  rw [Nat.card_eq_fintype_card] at hm
  obtain ⟨F, hP, hI, hD⟩ := h
  obtain ⟨a, ha⟩ := exists_not_isDictatorial_removeAlt (by omega) hI hD
  obtain ⟨e⟩ : Nonempty ({x // x ≠ a} ≃ Alt') := Fintype.card_eq.mp (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    omega)
  exact ⟨relabel e (removeAlt F a), relabel_isPareto e (removeAlt_isPareto hP a),
    relabel_isIIA e (removeAlt_isIIA hI a), not_isDictatorial_relabel e (removeAlt_isIIA hI a) ha⟩

end MathlibExt.GameTheory.SocialChoice.ArrowWanted
