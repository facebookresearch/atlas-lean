/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.RuralHospitals

/-! # Two-sided matching: exchanging the sides, acceptable partners and complete lists

Two models of a marriage market are in use: the stable marriage model of
`MathlibExt.Combinatorics.Matching.GaleShapley` (complete strict preferences, perfect matchings
`M ≃ W`) and the model with singles of `MathlibExt.GameTheory.Matching.RuralHospitals` (each agent
strictly ranks the agents of the other side together with remaining single, `none`, and a matching
is a partial bijection `M ≃. W`). Following A. E. Roth, *Deferred acceptance algorithms: history,
theory, practice, and open questions*, International Journal of Game Theory 36 (2008), §1 (author
manuscript, pp. 2–3), a partner is *unacceptable* to an agent who prefers remaining single to it,
and *acceptable* otherwise. A preference list is called *complete* here when every partner is
acceptable, as in the stable marriage model.

Main results:

* `isStable_symm_iff`: in the stable marriage model, stability does not depend on which side is
  called the men, as `isStableSingle_symm_iff` says for the model with singles.
* `isCompleteList_iff`: the complete lists are exactly the lists `withSingleLast T` through which
  the stable marriage model embeds in the model with singles, with `T` the induced ranking of the
  partners (`partnerOrder`).
* `isStableSingle_iff_acceptable`: individual rationality says that a stable matching pairs only
  mutually acceptable partners.
* `isSome_of_isStableSingle_of_isCompleteList`, `isSome_symm_of_isStableSingle_of_isCompleteList`:
  with complete lists and finite sides of equal size, every stable matching matches every
  agent.

Without complete lists or sides of equal size, an agent can be single at every stable matching;
nothing here identifies such a market with one that has complete lists.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Matching.GaleShapley

/-- **Stability does not depend on which side is called the men.** A perfect matching `μ` between
`M` and `W` is stable for the preferences `mp` of `M` and `wp` of `W` if and only if its inverse is
stable for the market with the two sides exchanged (`W` as the first side, with the same
preferences). -/
theorem isStable_symm_iff {M W : Type*} (mp : MPrefs M W) (wp : WPrefs M W)
    (μ : PerfectMatching M W) : IsStable wp mp μ.symm ↔ IsStable mp wp μ := by
  refine ⟨fun h m w hb => h w m hb.symm, fun h w m hb => h m w hb.symm⟩

end MathlibExt.Combinatorics.Matching.GaleShapley

namespace MathlibExt.GameTheory.Matching.RuralHospitals

open MathlibExt.Order

variable {α : Type*}

/-- **Acceptable partner.** For a strict ranking `T` of the partners `α` and of remaining single
(`none`), the partner `a` is acceptable when `T` ranks `a` above remaining single. A partner that
is not acceptable is ranked below remaining single (`not_acceptable_iff`): the agent prefers
remaining single to it (Roth, *IJGT* 36 (2008), §1, author manuscript, p. 2). -/
def Acceptable (T : StrictTotalOrder (Option α)) (a : α) : Prop :=
  T.lt (some a) none

/-- **Unacceptable partners are ranked below remaining single.** -/
theorem not_acceptable_iff {T : StrictTotalOrder (Option α)} {a : α} :
    ¬ Acceptable T a ↔ T.lt none (some a) := by
  refine ⟨fun h => (T.total (Option.some_ne_none a)).resolve_left h,
    fun h hacc => T.irrefl none (T.trans h hacc)⟩

/-- **Complete preference list.** A strict ranking of the partners `α` and of remaining single is
complete when every partner is acceptable, that is, ranked above remaining single. -/
def IsCompleteList (T : StrictTotalOrder (Option α)) : Prop :=
  ∀ a, Acceptable T a

/-- **Ranking of the partners.** A strict ranking `T` of the partners `α` and of remaining single
ranks the partners themselves: `a` before `b` when `T` ranks `some a` before `some b`. -/
def partnerOrder (T : StrictTotalOrder (Option α)) : StrictTotalOrder α where
  lt a b := T.lt (some a) (some b)
  irrefl a := T.irrefl (some a)
  trans h₁ h₂ := T.trans h₁ h₂
  total h := T.total fun e => h (Option.some_injective _ e)

/-- **The partners keep their ranking when remaining single is ranked last.** -/
theorem partnerOrder_withSingleLast (T : StrictTotalOrder α) :
    partnerOrder (withSingleLast T) = T := by
  ext a b
  rfl

/-- **Remaining single ranked last gives a complete list.** -/
theorem isCompleteList_withSingleLast (T : StrictTotalOrder α) :
    IsCompleteList (withSingleLast T) := by
  exact fun _ => True.intro

/-- **Complete lists are the lists with remaining single ranked last.** A strict ranking `T` of
the partners `α` and of remaining single is complete if and only if it is `withSingleLast` of its
ranking of the partners. -/
theorem isCompleteList_iff (T : StrictTotalOrder (Option α)) :
    IsCompleteList T ↔ T = withSingleLast (partnerOrder T) := by
  constructor
  · intro h
    ext a b
    match a, b with
    | some a, some b => rfl
    | some a, none => exact iff_true_intro (h a)
    | none, some b => exact iff_false_intro fun hlt => T.irrefl none (T.trans hlt (h b))
    | none, none => exact iff_false_intro (T.irrefl none)
  · intro h
    rw [h]
    exact isCompleteList_withSingleLast _

variable {M W : Type*} {mp : MPrefsSingle M W} {wp : WPrefsSingle M W} {μ : M ≃. W}

/-- **Stability in terms of acceptability.** A partial bijection `μ` is stable with singles if and
only if it matches only mutually acceptable partners, and no man and woman each prefer the other
to the assigned partner (Roth, *IJGT* 36 (2008), §1, author manuscript, pp. 2–3: a matching is
stable when no individual and no pair blocks it). -/
theorem isStableSingle_iff_acceptable :
    IsStableSingle mp wp μ ↔
      (∀ m w, μ m = some w → Acceptable (mp m) w ∧ Acceptable (wp w) m) ∧
        ∀ m w, ¬ ((mp m).lt (some w) (μ m) ∧ (wp w).lt (some m) (μ.symm w)) := by
  constructor
  · rintro ⟨ir_m, ir_w, nb⟩
    refine ⟨?_, nb⟩
    intro m w h
    have hsym : μ.symm w = some m := μ.eq_some_iff.2 h
    have hne_m : (none : Option W) ≠ μ m := by
      rw [h]
      exact (Option.some_ne_none w).symm
    have hne_w : (none : Option M) ≠ μ.symm w := by
      rw [hsym]
      exact (Option.some_ne_none m).symm
    constructor
    · have hlt := ((mp m).total hne_m).resolve_left (ir_m m)
      rwa [h] at hlt
    · have hlt := ((wp w).total hne_w).resolve_left (ir_w w)
      rwa [hsym] at hlt
  · rintro ⟨mutacc, nb⟩
    refine ⟨?_, ?_, nb⟩
    · intro m hlt
      rcases hm : μ m with _ | w
      · rw [hm] at hlt
        exact (mp m).irrefl _ hlt
      · have h1 := (mutacc m w hm).1
        rw [hm] at hlt
        exact (mp m).irrefl _ ((mp m).trans hlt h1)
    · intro w hlt
      rcases hs : μ.symm w with _ | m
      · rw [hs] at hlt
        exact (wp w).irrefl _ hlt
      · have h1 := (mutacc m w (μ.eq_some_iff.1 hs)).2
        rw [hs] at hlt
        exact (wp w).irrefl _ ((wp w).trans hlt h1)

/-- **Stable matchings pair only mutually acceptable partners.** -/
theorem IsStableSingle.acceptable (hμ : IsStableSingle mp wp μ) {m : M} {w : W}
    (h : μ m = some w) : Acceptable (mp m) w ∧ Acceptable (wp w) m := by
  exact (isStableSingle_iff_acceptable.1 hμ).1 m w h

/-- **With complete lists and sides of equal size, every man is matched.** If the two sides are
finite of the same size and every agent's list is complete, every stable matching with singles
matches every man. This extends `isSome_of_isStableSingle_withSingleLast` from the lists built by
`withSingleLast` to all complete lists. -/
theorem isSome_of_isStableSingle_of_isCompleteList [Fintype M] [Fintype W]
    (hCard : Fintype.card M = Fintype.card W) (hm : ∀ m, IsCompleteList (mp m))
    (hw : ∀ w, IsCompleteList (wp w)) (hμ : IsStableSingle mp wp μ) (m : M) :
    (μ m).isSome := by
  have hmp : mp = fun m => withSingleLast (partnerOrder (mp m)) :=
    funext fun m => (isCompleteList_iff _).1 (hm m)
  have hwp : wp = fun w => withSingleLast (partnerOrder (wp w)) :=
    funext fun w => (isCompleteList_iff _).1 (hw w)
  rw [hmp, hwp] at hμ
  exact isSome_of_isStableSingle_withSingleLast hCard _ _ hμ m

/-- **With complete lists and sides of equal size, every woman is matched.** If the two sides
are finite of the same size and every agent's list is complete, every stable matching with
singles matches every woman. -/
theorem isSome_symm_of_isStableSingle_of_isCompleteList [Fintype M] [Fintype W]
    (hCard : Fintype.card M = Fintype.card W) (hm : ∀ m, IsCompleteList (mp m))
    (hw : ∀ w, IsCompleteList (wp w)) (hμ : IsStableSingle mp wp μ) (w : W) :
    (μ.symm w).isSome := by
  have hμs : IsStableSingle wp mp μ.symm := (isStableSingle_symm_iff mp wp μ).2 hμ
  exact isSome_of_isStableSingle_of_isCompleteList hCard.symm hw hm hμs w

end MathlibExt.GameTheory.Matching.RuralHospitals
