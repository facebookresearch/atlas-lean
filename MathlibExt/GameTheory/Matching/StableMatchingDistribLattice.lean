/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.StableMatchingLattice
public import MathlibExt.GameTheory.Matching.TwoSidedMatching
public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic

/-! # The distributive lattice of stable matchings

For a marriage market with finite sides and strict complete preferences
(`MathlibExt.Combinatorics.Matching.GaleShapley`), the stable perfect matchings, ordered by the
men's common preference (`μ ≤ ν` when every man weakly prefers his partner in `ν` to his partner
in `μ`), form a distributive lattice. The join gives every man the better of his two partners
(`MathlibExt.GameTheory.Matching.StableMatchingLattice.menJoin`); the meet gives every woman the
better of her two partners, the men's join of the market with the sides exchanged. When the two
sides have the same size the lattice is bounded: its top is the man-optimal and its bottom the
woman-optimal stable matching. This is Conway's theorem as presented by D. Gusfield and
R. W. Irving, *The Stable Marriage Problem: Structure and Algorithms*, MIT Press, 1989, §1.3.1,
and by B. Klaus, D. F. Manlove and F. Rossi, "Matching under Preferences", in F. Brandt et al.
(eds.), *Handbook of Computational Social Choice*, Cambridge, 2016, §14.2.2 (before
Theorem 14.6).

Main results:

* `menWeaklyPrefer_iff_womenWeaklyPrefer`: opposition of interests: between stable matchings,
  the men weakly prefer `ν` to `μ` exactly when the women weakly prefer `μ` to `ν`.
* `StableMatching`, with `PartialOrder`, `DistribLattice` and (for sides in bijection)
  `BoundedOrder` instances.
* `sup_apply`, `inf_symm_apply`: the join is the men's pointwise best, the meet the women's
  pointwise best; `inf_apply_eq_or`, `sup_symm_eq_or`: each agent keeps one of their partners.
* `not_lt_sup_symm_left`, `not_lt_inf_apply_left` and their right versions: in the join every
  woman, and in the meet every man, is weakly worse off.
* `le_top`, `bot_le`: the top is man-optimal, the bottom woman-optimal.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.StableMatchingDistribLattice

open MathlibExt.Combinatorics.Matching.GaleShapley
open MathlibExt.GameTheory.Matching.StableMatchingLattice

variable {M W : Type*}

/-! ### Strict total orders -/

/-- **Weak preference is transitive.** -/
theorem not_lt_trans' {α : Type*} (T : MathlibExt.Order.StrictTotalOrder α)
    {a b c : α} (hab : ¬ T.lt a b) (hbc : ¬ T.lt b c) : ¬ T.lt a c := by
  intro hac
  by_cases e : a = b
  · subst e
    exact hbc hac
  · rcases T.total e with h | h
    · exact hab h
    · exact hbc (T.trans h hac)

/-- **Weak preference both ways is equality.** -/
theorem eq_of_not_lt_of_not_lt {α : Type*}
    (T : MathlibExt.Order.StrictTotalOrder α) {a b : α}
    (h₁ : ¬ T.lt a b) (h₂ : ¬ T.lt b a) : a = b := by
  by_contra e
  rcases T.total e with h | h
  · exact h₁ h
  · exact h₂ h

/-- **Preference rank**: the number of elements strictly preferred to `a`. -/
def prefRank {α : Type*} [Fintype α]
    (T : MathlibExt.Order.StrictTotalOrder α) [DecidableRel T.lt]
    (a : α) : ℕ :=
  (Finset.univ.filter fun x => T.lt x a).card

/-- **A preferred element has a smaller rank.** -/
theorem prefRank_lt {α : Type*} [Fintype α]
    {T : MathlibExt.Combinatorics.Matching.GaleShapley.StrictTotalOrder α} [DecidableRel T.lt]
    {a b : α} (h : T.lt a b) : prefRank T a < prefRank T b := by
  unfold prefRank
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact T.trans hx h
  · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)
    exact T.irrefl a (Finset.mem_filter.1 this).2

/-- In a finite strict total order, `¬ T.lt a b` implies `prefRank T b ≤ prefRank T a`. -/
theorem prefRank_le_of_not_lt {α : Type*} [Fintype α]
    {T : MathlibExt.Combinatorics.Matching.GaleShapley.StrictTotalOrder α} [DecidableRel T.lt]
    {a b : α} (h : ¬ T.lt a b) : prefRank T b ≤ prefRank T a := by
  by_cases e : a = b
  · subst e
    exact le_refl _
  · exact (prefRank_lt ((T.total e).resolve_left h)).le

/-- In a finite strict total order, `prefRank T b ≤ prefRank T a` implies `¬ T.lt a b`. -/
theorem not_lt_of_prefRank_le {α : Type*} [Fintype α]
    {T : MathlibExt.Combinatorics.Matching.GaleShapley.StrictTotalOrder α} [DecidableRel T.lt]
    {a b : α} (h : prefRank T b ≤ prefRank T a) : ¬ T.lt a b :=
  fun h' => absurd h (not_le.2 (prefRank_lt h'))

/-! ### Side-specified dominance -/

/-- **The men weakly prefer `ν` to `μ`**: no man strictly prefers his partner in `μ` to his
partner in `ν`. -/
def MenWeaklyPrefer (mp : MPrefs M W) (μ ν : PerfectMatching M W) : Prop :=
  ∀ m, ¬ (mp m).lt (μ m) (ν m)

/-- **The women weakly prefer `ν` to `μ`**: no woman strictly prefers her partner in `μ` to her
partner in `ν`. -/
def WomenWeaklyPrefer (wp : WPrefs M W) (μ ν : PerfectMatching M W) : Prop :=
  ∀ w, ¬ (wp w).lt (μ.symm w) (ν.symm w)

/-- **Stable matchings of a marriage market.** A perfect matching together with a proof that it
is stable. -/
@[ext]
structure StableMatching (mp : MPrefs M W) (wp : WPrefs M W) where
  /-- The perfect matching. -/
  matching : PerfectMatching M W
  /-- It is stable. -/
  isStable : IsStable mp wp matching

variable {mp : MPrefs M W} {wp : WPrefs M W}

/-- **Exchanging the sides back.** A matching stable for the market with the sides exchanged
has a stable inverse. -/
theorem isStable_symm_of_swap {κ : PerfectMatching W M} (h : IsStable wp mp κ) :
    IsStable mp wp κ.symm :=
  (isStable_symm_iff mp wp κ.symm).1 (by rw [Equiv.symm_symm]; exact h)

/-- **Opposition of interests** (Knuth 1976, after Conway; Gusfield and Irving 1989, §1.3.1):
if every man weakly prefers `ν` to the stable matching `μ`, every woman weakly prefers `μ`
to `ν`. -/
theorem womenWeaklyPrefer_of_menWeaklyPrefer {μ ν : PerfectMatching M W}
    (hμ : IsStable mp wp μ) (h : MenWeaklyPrefer mp μ ν) : WomenWeaklyPrefer wp ν μ := by
  intro w hw
  obtain ⟨m, rfl⟩ : ∃ m, ν m = w := ⟨ν.symm w, ν.apply_symm_apply w⟩
  rw [Equiv.symm_apply_apply] at hw
  have hne : μ m ≠ ν m := by
    intro e
    rw [← e, Equiv.symm_apply_apply] at hw
    exact (wp (μ m)).irrefl m hw
  have hlt : (mp m).lt (ν m) (μ m) := ((mp m).total hne).resolve_left (h m)
  exact hμ m (ν m) ⟨hlt, hw⟩

/-- **Opposition of interests, the women's side**: if every woman weakly prefers `μ` to the
stable matching `ν`, every man weakly prefers `ν` to `μ`. -/
theorem menWeaklyPrefer_of_womenWeaklyPrefer {μ ν : PerfectMatching M W}
    (hν : IsStable mp wp ν) (h : WomenWeaklyPrefer wp ν μ) : MenWeaklyPrefer mp μ ν := by
  have hs : IsStable wp mp ν.symm := (isStable_symm_iff mp wp ν).2 hν
  have key := womenWeaklyPrefer_of_menWeaklyPrefer (mp := wp) (wp := mp) (μ := ν.symm)
    (ν := μ.symm) hs h
  intro m
  have hm := key m
  simpa only [Equiv.symm_symm] using hm

/-- For stable μ and ν, all men weakly prefer ν to μ iff all women weakly prefer μ to ν. -/
theorem menWeaklyPrefer_iff_womenWeaklyPrefer {μ ν : PerfectMatching M W}
    (hμ : IsStable mp wp μ) (hν : IsStable mp wp ν) :
    MenWeaklyPrefer mp μ ν ↔ WomenWeaklyPrefer wp ν μ :=
  ⟨womenWeaklyPrefer_of_menWeaklyPrefer hμ, menWeaklyPrefer_of_womenWeaklyPrefer hν⟩

/-! ### The men's order -/

/-- **The men's order on stable matchings**: `μ ≤ ν` when every man weakly prefers his partner
in `ν` to his partner in `μ` (Gusfield and Irving 1989, §1.3.1, the dominance order). -/
instance : PartialOrder (StableMatching mp wp) where
  le μ ν := MenWeaklyPrefer mp μ.matching ν.matching
  le_refl μ := by
    intro m
    exact (mp m).irrefl _
  le_trans μ ν ρ h₁ h₂ := by
    intro m
    exact not_lt_trans' (mp m) (h₁ m) (h₂ m)
  le_antisymm μ ν h₁ h₂ :=
    StableMatching.ext (Equiv.ext fun m => eq_of_not_lt_of_not_lt (mp m) (h₁ m) (h₂ m))

/-- **The order is the men's weak preference.** -/
theorem le_iff_menWeaklyPrefer {μ ν : StableMatching mp wp} :
    μ ≤ ν ↔ MenWeaklyPrefer mp μ.matching ν.matching :=
  Iff.rfl

/-- **The order is the reverse of the women's weak preference.** -/
theorem le_iff_womenWeaklyPrefer {μ ν : StableMatching mp wp} :
    μ ≤ ν ↔ WomenWeaklyPrefer wp ν.matching μ.matching :=
  le_iff_menWeaklyPrefer.trans (menWeaklyPrefer_iff_womenWeaklyPrefer μ.isStable ν.isStable)

/-! ### Extreme stable matchings -/

section Extremes

variable [Fintype M] [Fintype W]

/-- **A man-optimal stable matching**, for sides of the same size
(`StableMatchingLattice.exists_stable_forall_not_lt`). -/
noncomputable def manOptimal (hCard : Fintype.card M = Fintype.card W) : StableMatching mp wp :=
  ⟨Classical.choose (exists_stable_forall_not_lt (mp := mp) wp hCard),
    (Classical.choose_spec (exists_stable_forall_not_lt (mp := mp) wp hCard)).1⟩

/-- **The man-optimal stable matching is greatest.** -/
theorem le_manOptimal (hCard : Fintype.card M = Fintype.card W) (μ : StableMatching mp wp) :
    μ ≤ manOptimal hCard :=
  le_iff_menWeaklyPrefer.2 fun m =>
    (Classical.choose_spec (exists_stable_forall_not_lt (mp := mp) wp hCard)).2 μ.matching
      μ.isStable m

/-- **A woman-optimal stable matching**: the man-optimal one of the market with the sides
exchanged, read from the men's side. -/
noncomputable def womanOptimal (hCard : Fintype.card M = Fintype.card W) :
    StableMatching mp wp :=
  ⟨(Classical.choose (exists_stable_forall_not_lt (mp := wp) mp hCard.symm)).symm,
    isStable_symm_of_swap
      (Classical.choose_spec (exists_stable_forall_not_lt (mp := wp) mp hCard.symm)).1⟩

/-- **The woman-optimal stable matching is least.** -/
theorem womanOptimal_le (hCard : Fintype.card M = Fintype.card W) (μ : StableMatching mp wp) :
    womanOptimal hCard ≤ μ := by
  rw [le_iff_womenWeaklyPrefer]
  intro w
  exact (Classical.choose_spec (exists_stable_forall_not_lt (mp := wp) mp hCard.symm)).2
    μ.matching.symm ((isStable_symm_iff mp wp _).2 μ.isStable) w

/-- **Sides in bijection have the same size.** -/
@[deprecated "Use `Fintype.card_eq`." (since := "2026-12-15")]
theorem card_eq_of_nonempty [Nonempty (M ≃ W)] : Fintype.card M = Fintype.card W :=
  Fintype.card_eq.mpr ‹Nonempty (M ≃ W)›

/-- **Bounded order**: for sides in bijection, the top is man-optimal and the bottom is
woman-optimal. -/
noncomputable instance [Nonempty (M ≃ W)] : BoundedOrder (StableMatching mp wp) where
  top := manOptimal (Fintype.card_eq.mpr ‹_›)
  le_top := le_manOptimal (Fintype.card_eq.mpr ‹_›)
  bot := womanOptimal (Fintype.card_eq.mpr ‹_›)
  bot_le := womanOptimal_le (Fintype.card_eq.mpr ‹_›)

/-- **No man prefers any stable partner to his partner in the top.** -/
theorem not_lt_top_apply [Nonempty (M ≃ W)] (μ : StableMatching mp wp) (m : M) :
    ¬ (mp m).lt (μ.matching m) ((⊤ : StableMatching mp wp).matching m) :=
  le_iff_menWeaklyPrefer.1 (le_top : μ ≤ ⊤) m

/-- **No woman prefers any stable partner to her partner in the bottom.** -/
theorem not_lt_bot_symm_apply [Nonempty (M ≃ W)] (μ : StableMatching mp wp) (w : W) :
    ¬ (wp w).lt (μ.matching.symm w) ((⊥ : StableMatching mp wp).matching.symm w) :=
  le_iff_womenWeaklyPrefer.1 (bot_le : ⊥ ≤ μ) w

end Extremes

/-! ### Join, meet and distributivity -/

section Lattice

variable [Fintype M] [Fintype W] [∀ m, DecidableRel (mp m).lt] [∀ w, DecidableRel (wp w).lt]

/-- **Join**: every man gets the better of his two partners (Conway's men's join). -/
noncomputable def stableJoin (μ ν : StableMatching mp wp) : StableMatching mp wp :=
  ⟨menJoin wp μ.isStable ν.isStable, isStable_menJoin wp μ.isStable ν.isStable⟩

/-- **Meet**: every woman gets the better of her two partners (the men's join of the market with
the sides exchanged). -/
noncomputable def stableMeet (μ ν : StableMatching mp wp) : StableMatching mp wp :=
  ⟨(menJoin mp ((isStable_symm_iff mp wp _).2 μ.isStable)
      ((isStable_symm_iff mp wp _).2 ν.isStable)).symm,
    isStable_symm_of_swap (isStable_menJoin mp ((isStable_symm_iff mp wp _).2 μ.isStable)
      ((isStable_symm_iff mp wp _).2 ν.isStable))⟩

omit [∀ w, DecidableRel (wp w).lt] in
theorem stableJoin_apply (μ ν : StableMatching mp wp) (m : M) :
    (stableJoin μ ν).matching m = menJoinFun mp μ.matching ν.matching m :=
  rfl

omit [∀ m, DecidableRel (mp m).lt] in
theorem stableMeet_symm_apply (μ ν : StableMatching mp wp) (w : W) :
    (stableMeet μ ν).matching.symm w = menJoinFun wp μ.matching.symm ν.matching.symm w :=
  rfl

omit [∀ w, DecidableRel (wp w).lt] in
theorem stableJoin_apply_eq_or (μ ν : StableMatching mp wp) (m : M) :
    (stableJoin μ ν).matching m = μ.matching m ∨ (stableJoin μ ν).matching m = ν.matching m :=
  menJoinFun_eq_or (mp := mp) μ.matching ν.matching m

omit [∀ m, DecidableRel (mp m).lt] in
theorem stableMeet_apply_eq_or (μ ν : StableMatching mp wp) (m : M) :
    (stableMeet μ ν).matching m = μ.matching m ∨ (stableMeet μ ν).matching m = ν.matching m := by
  have h := menJoin_symm_eq_or (mp := wp) mp ((isStable_symm_iff mp wp _).2 μ.isStable)
    ((isStable_symm_iff mp wp _).2 ν.isStable) m
  simp only [Equiv.symm_symm] at h
  exact h

omit [∀ w, DecidableRel (wp w).lt] in
theorem le_stableJoin_left (μ ν : StableMatching mp wp) : μ ≤ stableJoin μ ν :=
  le_iff_menWeaklyPrefer.2 fun m => not_lt_menJoinFun_left (mp := mp) μ.matching ν.matching m

omit [∀ w, DecidableRel (wp w).lt] in
theorem le_stableJoin_right (μ ν : StableMatching mp wp) : ν ≤ stableJoin μ ν :=
  le_iff_menWeaklyPrefer.2 fun m => not_lt_menJoinFun_right (mp := mp) μ.matching ν.matching m

omit [∀ w, DecidableRel (wp w).lt] in
theorem stableJoin_le {μ ν ρ : StableMatching mp wp} (h₁ : μ ≤ ρ) (h₂ : ν ≤ ρ) :
    stableJoin μ ν ≤ ρ := by
  rw [le_iff_menWeaklyPrefer]
  intro m
  rcases stableJoin_apply_eq_or μ ν m with e | e
  · rw [e]
    exact le_iff_menWeaklyPrefer.1 h₁ m
  · rw [e]
    exact le_iff_menWeaklyPrefer.1 h₂ m

omit [∀ m, DecidableRel (mp m).lt] in
theorem stableMeet_le_left (μ ν : StableMatching mp wp) : stableMeet μ ν ≤ μ :=
  le_iff_womenWeaklyPrefer.2 fun w =>
    not_lt_menJoinFun_left (mp := wp) μ.matching.symm ν.matching.symm w

omit [∀ m, DecidableRel (mp m).lt] in
theorem stableMeet_le_right (μ ν : StableMatching mp wp) : stableMeet μ ν ≤ ν :=
  le_iff_womenWeaklyPrefer.2 fun w =>
    not_lt_menJoinFun_right (mp := wp) μ.matching.symm ν.matching.symm w

omit [∀ m, DecidableRel (mp m).lt] in
theorem le_stableMeet {μ ν ρ : StableMatching mp wp} (h₁ : ρ ≤ μ) (h₂ : ρ ≤ ν) :
    ρ ≤ stableMeet μ ν := by
  rw [le_iff_womenWeaklyPrefer]
  intro w
  rw [stableMeet_symm_apply]
  rcases menJoinFun_eq_or (mp := wp) μ.matching.symm ν.matching.symm w with e | e
  · rw [e]
    exact le_iff_womenWeaklyPrefer.1 h₁ w
  · rw [e]
    exact le_iff_womenWeaklyPrefer.1 h₂ w

/-- For stable matchings `x`, `y`, and `z` in a finite strict market, the men's order satisfies
`(x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)`, with `stableJoin` and `stableMeet` as the two operations. -/
theorem stableMeet_stableJoin_le (x y z : StableMatching mp wp) :
    stableMeet (stableJoin x y) (stableJoin x z) ≤ stableJoin x (stableMeet y z) := by
  rw [le_iff_menWeaklyPrefer]
  intro m
  apply not_lt_of_prefRank_le
  have a₁ := prefRank_le_of_not_lt (le_iff_menWeaklyPrefer.1 (le_stableJoin_left x y) m)
  have a₂ := prefRank_le_of_not_lt (le_iff_menWeaklyPrefer.1 (le_stableJoin_right x y) m)
  have a₃ := (stableJoin_apply_eq_or x y m).imp (congrArg (prefRank (mp m)))
    (congrArg (prefRank (mp m)))
  have b₁ := prefRank_le_of_not_lt (le_iff_menWeaklyPrefer.1 (le_stableJoin_left x z) m)
  have b₂ := prefRank_le_of_not_lt (le_iff_menWeaklyPrefer.1 (le_stableJoin_right x z) m)
  have b₃ := (stableJoin_apply_eq_or x z m).imp (congrArg (prefRank (mp m)))
    (congrArg (prefRank (mp m)))
  have c₁ := prefRank_le_of_not_lt
    (le_iff_menWeaklyPrefer.1 (stableMeet_le_left (stableJoin x y) (stableJoin x z)) m)
  have c₂ := prefRank_le_of_not_lt
    (le_iff_menWeaklyPrefer.1 (stableMeet_le_right (stableJoin x y) (stableJoin x z)) m)
  have c₃ := (stableMeet_apply_eq_or (stableJoin x y) (stableJoin x z) m).imp
    (congrArg (prefRank (mp m))) (congrArg (prefRank (mp m)))
  have d₁ := prefRank_le_of_not_lt (le_iff_menWeaklyPrefer.1 (stableMeet_le_left y z) m)
  have d₂ := prefRank_le_of_not_lt (le_iff_menWeaklyPrefer.1 (stableMeet_le_right y z) m)
  have d₃ := (stableMeet_apply_eq_or y z m).imp (congrArg (prefRank (mp m)))
    (congrArg (prefRank (mp m)))
  have e₁ := prefRank_le_of_not_lt
    (le_iff_menWeaklyPrefer.1 (le_stableJoin_left x (stableMeet y z)) m)
  have e₂ := prefRank_le_of_not_lt
    (le_iff_menWeaklyPrefer.1 (le_stableJoin_right x (stableMeet y z)) m)
  have e₃ := (stableJoin_apply_eq_or x (stableMeet y z) m).imp (congrArg (prefRank (mp m)))
    (congrArg (prefRank (mp m)))
  omega

/-- **Conway's theorem** (Gusfield and Irving 1989, §1.3.1; Klaus, Manlove and Rossi 2016,
§14.2.2): the stable matchings form a distributive lattice under the men's order, with the
men's pointwise best as join and the women's pointwise best as meet. -/
noncomputable instance : DistribLattice (StableMatching mp wp) where
  __ := (inferInstance : PartialOrder (StableMatching mp wp))
  sup := stableJoin
  le_sup_left := le_stableJoin_left
  le_sup_right := le_stableJoin_right
  sup_le _ _ _ h₁ h₂ := stableJoin_le h₁ h₂
  inf := stableMeet
  inf_le_left := stableMeet_le_left
  inf_le_right := stableMeet_le_right
  le_inf _ _ _ h₁ h₂ := le_stableMeet h₁ h₂
  le_sup_inf := stableMeet_stableJoin_le

theorem sup_eq_stableJoin (μ ν : StableMatching mp wp) : μ ⊔ ν = stableJoin μ ν :=
  rfl

theorem inf_eq_stableMeet (μ ν : StableMatching mp wp) : μ ⊓ ν = stableMeet μ ν :=
  rfl

/-- **In the join every man gets the better of his two partners.** -/
theorem sup_apply (μ ν : StableMatching mp wp) (m : M) :
    (μ ⊔ ν).matching m = menJoinFun mp μ.matching ν.matching m :=
  rfl

/-- **In the meet every woman gets the better of her two partners.** -/
theorem inf_symm_apply (μ ν : StableMatching mp wp) (w : W) :
    (μ ⊓ ν).matching.symm w = menJoinFun wp μ.matching.symm ν.matching.symm w :=
  rfl

theorem sup_apply_eq_or (μ ν : StableMatching mp wp) (m : M) :
    (μ ⊔ ν).matching m = μ.matching m ∨ (μ ⊔ ν).matching m = ν.matching m :=
  stableJoin_apply_eq_or μ ν m

theorem inf_apply_eq_or (μ ν : StableMatching mp wp) (m : M) :
    (μ ⊓ ν).matching m = μ.matching m ∨ (μ ⊓ ν).matching m = ν.matching m :=
  stableMeet_apply_eq_or μ ν m

theorem sup_symm_eq_or (μ ν : StableMatching mp wp) (w : W) :
    (μ ⊔ ν).matching.symm w = μ.matching.symm w ∨ (μ ⊔ ν).matching.symm w = ν.matching.symm w :=
  menJoin_symm_eq_or wp μ.isStable ν.isStable w

/-- **Men weakly gain in the join** (first argument). -/
theorem not_lt_sup_apply_left (μ ν : StableMatching mp wp) (m : M) :
    ¬ (mp m).lt (μ.matching m) ((μ ⊔ ν).matching m) :=
  le_iff_menWeaklyPrefer.1 (le_stableJoin_left μ ν) m

/-- **Men weakly gain in the join** (second argument). -/
theorem not_lt_sup_apply_right (μ ν : StableMatching mp wp) (m : M) :
    ¬ (mp m).lt (ν.matching m) ((μ ⊔ ν).matching m) :=
  le_iff_menWeaklyPrefer.1 (le_stableJoin_right μ ν) m

/-- **Women weakly lose in the join** (first argument). -/
theorem not_lt_sup_symm_left (μ ν : StableMatching mp wp) (w : W) :
    ¬ (wp w).lt ((μ ⊔ ν).matching.symm w) (μ.matching.symm w) :=
  not_lt_menJoin_symm_left wp μ.isStable ν.isStable w

/-- **Women weakly lose in the join** (second argument). -/
theorem not_lt_sup_symm_right (μ ν : StableMatching mp wp) (w : W) :
    ¬ (wp w).lt ((μ ⊔ ν).matching.symm w) (ν.matching.symm w) :=
  not_lt_menJoin_symm_right wp μ.isStable ν.isStable w

/-- **Women weakly gain in the meet** (first argument). -/
theorem not_lt_inf_symm_left (μ ν : StableMatching mp wp) (w : W) :
    ¬ (wp w).lt (μ.matching.symm w) ((μ ⊓ ν).matching.symm w) :=
  not_lt_menJoinFun_left (mp := wp) μ.matching.symm ν.matching.symm w

/-- **Women weakly gain in the meet** (second argument). -/
theorem not_lt_inf_symm_right (μ ν : StableMatching mp wp) (w : W) :
    ¬ (wp w).lt (ν.matching.symm w) ((μ ⊓ ν).matching.symm w) :=
  not_lt_menJoinFun_right (mp := wp) μ.matching.symm ν.matching.symm w

/-- **Men weakly lose in the meet** (first argument). -/
theorem not_lt_inf_apply_left (μ ν : StableMatching mp wp) (m : M) :
    ¬ (mp m).lt ((μ ⊓ ν).matching m) (μ.matching m) :=
  le_iff_menWeaklyPrefer.1 (stableMeet_le_left μ ν) m

/-- **Men weakly lose in the meet** (second argument). -/
theorem not_lt_inf_apply_right (μ ν : StableMatching mp wp) (m : M) :
    ¬ (mp m).lt ((μ ⊓ ν).matching m) (ν.matching m) :=
  le_iff_menWeaklyPrefer.1 (stableMeet_le_right μ ν) m

/-- Conway's distributive laws for stable matchings: in a finite marriage market with strict
complete preferences, meet distributes over join and join distributes over meet in the men's order.
See Gusfield and Irving (1989), §1.3.1. -/
theorem stableMatching_distributive (x y z : StableMatching mp wp) :
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) ∧ x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) := by
  constructor
  · rw [inf_sup_left]
  · rw [sup_inf_left]

end Lattice

end MathlibExt.GameTheory.Matching.StableMatchingDistribLattice
