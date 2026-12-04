/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Sym.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.GameTheory.SpragueGrundy

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Three-heap Nim with finitely many forbidden positions

CIS-Nim deletes a finite set of unlabeled positions from ordinary three-heap Nim.
Its moves reduce one heap and avoid the deleted positions. We use the normal-play
P-positions of the resulting impartial game and count them by weakly increasing
heap triples. For a positive integer scale, the count divided by the square of the
cutoff converges along dyadic multiples of that scale, with limit at least 1/384.

The proof counts labeled triples using pairs whose unique P-position completion
lies outside the cutoff. The dyadic approximations either stabilize or are controlled
by transporting configurations with a decreasing weighted potential. Passing from
labeled to unlabeled counts incurs an error bounded linearly in the cutoff.

Promoted from the Formal-Math repository's FormalizedPapers formalization of Scott M.
Garrabrant, Eric J. Friedman, and Adam Scott Landsberg, *Cofinite Induced
Subgraphs of Impartial Combinatorial Games: An Analysis of CIS-Nim*,
arXiv:1201.0405v1, Theorem 6.1.
-/

namespace MetaMathlibExt.CISNim

open Filter SpragueGrundy
open scoped Topology

@[expose] public section

/-- The unlabeled position with heap sizes `x`, `y`, and `z`. -/
def triple (x y z : ℕ) : Sym ℕ 3 :=
  Sym.cons x (Sym.cons y (Sym.cons z Sym.nil))

/-- Exchanging the first two heaps leaves the unlabeled position unchanged. -/
theorem triple_swap (x y z : ℕ) : triple x y z = triple y x z :=
  Sym.cons_swap x y _

/-- Exchanging the last two heaps leaves the unlabeled position unchanged. -/
theorem triple_swap_last (x y z : ℕ) : triple x y z = triple x z y :=
  congrArg (Sym.cons x) (Sym.cons_swap y z Sym.nil)

private theorem NimTriple_sum (x y z : ℕ) : (triple x y z).val.sum = x + y + z := by
  simp [triple, Sym.cons, Sym.nil, Nat.add_assoc]

/-- A labeled heap triple whose unlabeled position is outside the forbidden set `F`. -/
abbrev Position (F : Finset (Sym ℕ 3)) :=
  {p : ℕ × ℕ × ℕ // triple p.1 p.2.1 p.2.2 ∉ F}

/-- All legal one-heap reductions of a labeled position. -/
def moves (F : Finset (Sym ℕ 3)) (p : Position F) : Finset (Position F) :=
  (((Finset.range p.1.1).image (fun a => (a, p.1.2.1, p.1.2.2))) ∪
    ((Finset.range p.1.2.1).image (fun b => (p.1.1, b, p.1.2.2))) ∪
    ((Finset.range p.1.2.2).image (fun c => (p.1.1, p.1.2.1, c)))).subtype
      (fun q => triple q.1 q.2.1 q.2.2 ∉ F)

/-- A legal target is a move precisely when it strictly reduces one heap. -/
theorem mem_moves (F : Finset (Sym ℕ 3)) (p q : Position F) :
    q ∈ moves F p ↔
      (∃ a < p.1.1, (a, p.1.2.1, p.1.2.2) = q.1) ∨
      (∃ b < p.1.2.1, (p.1.1, b, p.1.2.2) = q.1) ∨
      (∃ c < p.1.2.2, (p.1.1, p.1.2.1, c) = q.1) := by
  simp only [moves, Finset.mem_subtype, Finset.mem_union, Finset.mem_image, Finset.mem_range,
    or_assoc]

/-- Three-heap Nim on the complement of `F`, ranked by total heap size.
The starting position has two empty heaps and total size greater than that of
every forbidden position. -/
abbrev game (F : Finset (Sym ℕ 3)) : ImpartialGame where
  Pos := Position F
  eqDec := inferInstance
  moves := moves F
  rank p := p.1.1 + p.1.2.1 + p.1.2.2
  rank_lt p q h := by
    rcases (mem_moves F p q).mp h with ⟨a, ha, he⟩ | ⟨b, hb, he⟩ | ⟨c, hc, he⟩ <;>
      rw [← he] <;> dsimp only <;> omega
  start := ⟨(F.sup (fun p => p.val.sum) + 1, 0, 0), by
    intro h
    have hle := Finset.le_sup (f := fun p : Sym ℕ 3 => p.val.sum) h
    simp only [NimTriple_sum, Nat.add_zero] at hle
    omega⟩

/-- The rank of a position is the sum of its three heap sizes. -/
theorem game_rank (F : Finset (Sym ℕ 3)) (p : Position F) :
    (game F).rank p = p.1.1 + p.1.2.1 + p.1.2.2 :=
  rfl

/-- The chosen start has two empty heaps and one heap larger than every forbidden total. -/
theorem game_start (F : Finset (Sym ℕ 3)) :
    ((game F).start : Position F).1 = (F.sup (fun p => p.val.sum) + 1, 0, 0) :=
  rfl

/-- A legal position is a P-position exactly when no legal one-heap reduction is a P-position. -/
theorem isP_iff_forall_reductions (F : Finset (Sym ℕ 3)) (x y z : ℕ)
    (h : triple x y z ∉ F) :
    IsP (game F) ⟨(x, y, z), h⟩ ↔
      (∀ a < x, ∀ ha : triple a y z ∉ F, ¬ IsP (game F) ⟨(a, y, z), ha⟩) ∧
      (∀ b < y, ∀ hb : triple x b z ∉ F, ¬ IsP (game F) ⟨(x, b, z), hb⟩) ∧
      (∀ c < z, ∀ hc : triple x y c ∉ F, ¬ IsP (game F) ⟨(x, y, c), hc⟩) := by
  rw [SpragueGrundy.isP_iff]
  constructor
  · intro hp
    refine ⟨fun a ha hF => ?_, fun b hb hF => ?_, fun c hc hF => ?_⟩
    · exact hp _ ((mem_moves F _ ⟨(a, y, z), hF⟩).mpr (.inl ⟨a, ha, rfl⟩))
    · exact hp _ ((mem_moves F _ ⟨(x, b, z), hF⟩).mpr (.inr (.inl ⟨b, hb, rfl⟩)))
    · exact hp _ ((mem_moves F _ ⟨(x, y, c), hF⟩).mpr (.inr (.inr ⟨c, hc, rfl⟩)))
  · rintro ⟨hx, hy, hz⟩ ⟨p, hF⟩ hp
    rcases (mem_moves F _ _).mp hp with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
    · exact hx a ha hF
    · exact hy b hb hF
    · exact hz c hc hF

open Classical in
/-- The number of unlabeled P-positions with every heap strictly below `n`.
Weakly increasing triples keep one representative, including for repeated or empty heaps. -/
noncomputable def losingCount (F : Finset (Sym ℕ 3)) (n : ℕ) : ℕ :=
  (((Finset.range n).product ((Finset.range n).product (Finset.range n))).filter
    (fun p => p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧
      ∃ h : triple p.1 p.2.1 p.2.2 ∉ F, IsP (game F) ⟨p, h⟩)).card

open Classical in
/-- Express the count by filtering heap triples for sorted legal P-positions. -/
theorem losingCount_eq_card (F : Finset (Sym ℕ 3)) (n : ℕ) :
    losingCount F n =
      (((Finset.range n).product ((Finset.range n).product (Finset.range n))).filter
        (fun p => p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧
          ∃ h : triple p.1 p.2.1 p.2.2 ∉ F, IsP (game F) ⟨p, h⟩)).card :=
  rfl

end

-- The total predicate used in the counting proof is canonical IsP restricted to legal positions.
private def IsLosing (F : Finset (Sym ℕ 3)) (x y z : ℕ) : Prop :=
  ∃ h : triple x y z ∉ F, IsP (game F) ⟨(x, y, z), h⟩

private theorem isLosing_iff (F : Finset (Sym ℕ 3)) (x y z : ℕ) :
    IsLosing F x y z ↔ triple x y z ∉ F ∧
      (∀ a, a < x → ¬ IsLosing F a y z) ∧
      (∀ b, b < y → ¬ IsLosing F x b z) ∧
      (∀ c, c < z → ¬ IsLosing F x y c) := by
  by_cases h : triple x y z ∉ F
  · constructor
    · rintro ⟨_, hp⟩
      refine ⟨h, ?_⟩
      simpa only [IsLosing, not_exists] using (isP_iff_forall_reductions F x y z h).mp hp
    · rintro ⟨_, hp⟩
      refine ⟨h, (isP_iff_forall_reductions F x y z h).mpr ?_⟩
      simpa only [IsLosing, not_exists] using hp
  · simp [IsLosing, h]

private theorem isLosing_swap (F : Finset (Sym ℕ 3)) (x y z : ℕ) :
    IsLosing F x y z ↔ IsLosing F y x z := by
  induction h : x + y + z using Nat.strong_induction_on generalizing x y z with
  | ind n ih =>
    rw [isLosing_iff, isLosing_iff]
    have h₁ (a : ℕ) (ha : a < x) : IsLosing F a y z ↔ IsLosing F y a z :=
      ih (a + y + z) (by omega) a y z rfl
    have h₂ (b : ℕ) (hb : b < y) : IsLosing F x b z ↔ IsLosing F b x z :=
      ih (x + b + z) (by omega) x b z rfl
    have h₃ (c : ℕ) (hc : c < z) : IsLosing F x y c ↔ IsLosing F y x c :=
      ih (x + y + c) (by omega) x y c rfl
    rw [triple_swap x y z]
    constructor
    · rintro ⟨hF, hx, hy, hz⟩
      exact ⟨hF, fun b hb hP => hy b hb ((h₂ b hb).mpr hP),
        (fun a ha hP => hx a ha ((h₁ a ha).mpr hP)),
        fun c hc hP => hz c hc ((h₃ c hc).mpr hP)⟩
    · rintro ⟨hF, hy, hx, hz⟩
      exact ⟨hF, fun a ha hP => hx a ha ((h₁ a ha).mp hP),
        (fun b hb hP => hy b hb ((h₂ b hb).mp hP)),
        fun c hc hP => hz c hc ((h₃ c hc).mp hP)⟩

private theorem isLosing_swap_last (F : Finset (Sym ℕ 3)) (x y z : ℕ) :
    IsLosing F x y z ↔ IsLosing F x z y := by
  induction h : x + y + z using Nat.strong_induction_on generalizing x y z with
  | ind n ih =>
    rw [isLosing_iff, isLosing_iff]
    have h₁ (a : ℕ) (ha : a < x) : IsLosing F a y z ↔ IsLosing F a z y :=
      ih (a + y + z) (by omega) a y z rfl
    have h₂ (b : ℕ) (hb : b < y) : IsLosing F x b z ↔ IsLosing F x z b :=
      ih (x + b + z) (by omega) x b z rfl
    have h₃ (c : ℕ) (hc : c < z) : IsLosing F x y c ↔ IsLosing F x c y :=
      ih (x + y + c) (by omega) x y c rfl
    rw [triple_swap_last x y z]
    constructor
    · rintro ⟨hF, hx, hy, hz⟩
      exact ⟨hF, fun a ha hP => hx a ha ((h₁ a ha).mpr hP),
        (fun c hc hP => hz c hc ((h₃ c hc).mpr hP)),
        fun b hb hP => hy b hb ((h₂ b hb).mpr hP)⟩
    · rintro ⟨hF, hx, hz, hy⟩
      exact ⟨hF, fun a ha hP => hx a ha ((h₁ a ha).mp hP),
        (fun b hb hP => hy b hb ((h₂ b hb).mp hP)),
        fun c hc hP => hz c hc ((h₃ c hc).mp hP)⟩

/-! ## Unique completions and finite counting -/

private theorem NimLosing_rotate (F : Finset (Sym ℕ 3)) (x y z : ℕ) :
    IsLosing F x y z ↔ IsLosing F y z x :=
  (isLosing_swap F x y z).trans (isLosing_swap_last F y x z)

private theorem NimLosing_unique (F : Finset (Sym ℕ 3)) {x y z z' : ℕ}
    (hz : IsLosing F x y z) (hz' : IsLosing F x y z') : z = z' := by
  rcases lt_trichotomy z z' with h | h | h
  · exact False.elim (((isLosing_iff F x y z').mp hz').2.2.2 z h hz)
  · exact h
  · exact False.elim (((isLosing_iff F x y z).mp hz).2.2.2 z' h hz')

private theorem NimLosing_unique_first (F : Finset (Sym ℕ 3)) {x x' y z : ℕ}
    (hx : IsLosing F x y z) (hx' : IsLosing F x' y z) : x = x' :=
  NimLosing_unique F ((NimLosing_rotate F x y z).mp hx)
    ((NimLosing_rotate F x' y z).mp hx')

private theorem NimLosing_unique_middle (F : Finset (Sym ℕ 3)) {x y y' z : ℕ}
    (hy : IsLosing F x y z) (hy' : IsLosing F x y' z) : y = y' :=
  NimLosing_unique F ((isLosing_swap_last F x y z).mp hy)
    ((isLosing_swap_last F x y' z).mp hy')

open Classical in
private theorem filter_exists_card_le {α β : Type*} (s : Finset α) (t : Finset β)
    (R : α → β → Prop) (hR : ∀ a, ∀ b ∈ t, ∀ c ∈ t, R a b → R a c → b = c) :
    (t.filter (fun b => ∃ a ∈ s, R a b)).card ≤ s.card := by
  classical
  by_cases hs : s.Nonempty
  · let f (b : β) : α := if h : ∃ a ∈ s, R a b then h.choose else hs.choose
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro b hb
      have hb' := (Finset.mem_filter.mp hb).2
      simpa [f, hb'] using hb'.choose_spec.1
    · intro b hb c hc heq
      have hb' := (Finset.mem_filter.mp hb).2
      have hc' := (Finset.mem_filter.mp hc).2
      have hbR : R (f b) b := by simpa [f, hb'] using hb'.choose_spec.2
      have hcR : R (f c) c := by simpa [f, hc'] using hc'.choose_spec.2
      rw [← heq] at hcR
      exact hR _ _ (Finset.mem_filter.mp hb).1 _ (Finset.mem_filter.mp hc).1 hbR hcR
  · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [hs']

private theorem NimTriple_injective_last (x y : ℕ) : Function.Injective (triple x y) := by
  intro a b h
  simpa [triple, Sym.cons_inj_right, Sym.cons_inj_left] using h

private theorem NimLosing_exists_bounded (F : Finset (Sym ℕ 3)) (x y : ℕ) :
    ∃ z ≤ x + y + F.card, IsLosing F x y z := by
  classical
  by_contra! hn
  let N := x + y + F.card
  let s := Finset.range (N + 1)
  let A := s.filter (fun z => ∃ a < x, IsLosing F a y z)
  let B := s.filter (fun z => ∃ b < y, IsLosing F x b z)
  let C := s.filter (fun z => triple x y z ∈ F)
  have hA : A.card ≤ x := by
    have h := filter_exists_card_le (Finset.range x) s (fun a z => IsLosing F a y z)
      (fun a b hb c hc hb' hc' => NimLosing_unique F hb' hc')
    simpa [A] using h
  have hB : B.card ≤ y := by
    have h := filter_exists_card_le (Finset.range y) s (fun b z => IsLosing F x b z)
      (fun a b hb c hc hb' hc' => NimLosing_unique F hb' hc')
    simpa [B] using h
  have hC : C.card ≤ F.card := by
    exact Finset.card_le_card_of_injOn (triple x y)
      (fun z hz => (Finset.mem_filter.mp hz).2)
      (NimTriple_injective_last x y).injOn
  have hs : s ⊆ (A ∪ B) ∪ C := by
    intro z hz
    have hzN : z ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hz)
    by_cases hF : triple x y z ∈ F
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hF⟩)
    · have hp := hn z hzN
      rw [isLosing_iff] at hp
      have hsmall : ∀ c, c < z → ¬ IsLosing F x y c :=
        fun c hc => hn c (by omega)
      have hblock : (∃ a < x, IsLosing F a y z) ∨
          (∃ b < y, IsLosing F x b z) := by
        by_contra! hab
        exact hp ⟨hF, hab.1, hab.2, hsmall⟩
      rcases hblock with ha | hb
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, ha⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hb⟩))
  have hcard := (Finset.card_le_card hs).trans (Finset.card_union_le (A ∪ B) C)
  have hAB := Finset.card_union_le A B
  have hsize : s.card = N + 1 := Finset.card_range _
  omega

private noncomputable def NimCompletion (F : Finset (Sym ℕ 3)) (x y : ℕ) : ℕ :=
  (NimLosing_exists_bounded F x y).choose

private theorem NimCompletion_spec (F : Finset (Sym ℕ 3)) (x y : ℕ) :
    IsLosing F x y (NimCompletion F x y) :=
  (NimLosing_exists_bounded F x y).choose_spec.2

private theorem NimLosing_bound (F : Finset (Sym ℕ 3)) {x y z : ℕ}
    (h : IsLosing F x y z) : z ≤ x + y + F.card := by
  obtain ⟨w, hw, hP⟩ := NimLosing_exists_bounded F x y
  rwa [NimLosing_unique F h hP]

private theorem NimLosing_iff_completion (F : Finset (Sym ℕ 3)) (x y z : ℕ) :
    IsLosing F x y z ↔ z = NimCompletion F x y :=
  ⟨fun h => NimLosing_unique F h (NimCompletion_spec F x y),
    fun h => h ▸ NimCompletion_spec F x y⟩

private theorem NimCompletion_symm (F : Finset (Sym ℕ 3)) (x y : ℕ) :
    NimCompletion F x y = NimCompletion F y x :=
  NimLosing_unique F ((isLosing_swap F x y _).mp (NimCompletion_spec F x y))
    (NimCompletion_spec F y x)

private def NimForbiddenBound (F : Finset (Sym ℕ 3)) : ℕ :=
  F.sup (fun p => p.val.sum)

private theorem NimTriple_not_forbidden (F : Finset (Sym ℕ 3)) {x y z : ℕ}
    (h : NimForbiddenBound F < x + y + z) : triple x y z ∉ F := by
  intro hF
  have h' := Finset.le_sup (f := fun p : Sym ℕ 3 => p.val.sum) hF
  rw [NimTriple_sum] at h'
  exact (not_lt_of_ge h') h

private theorem NimLosing_child (F : Finset (Sym ℕ 3)) {x y z : ℕ}
    (hF : triple x y z ∉ F) (hp : ¬ IsLosing F x y z) :
    (∃ a < x, IsLosing F a y z) ∨
    (∃ b < y, IsLosing F x b z) ∨ (∃ c < z, IsLosing F x y c) := by
  rw [isLosing_iff] at hp
  by_contra! hn
  exact hp ⟨hF, hn.1, hn.2.1, hn.2.2⟩

private theorem NimLosing_bound_of_large (F : Finset (Sym ℕ 3)) {x y z : ℕ}
    (hP : IsLosing F x y z) (hz : 2 * NimForbiddenBound F + F.card < z) :
    z ≤ x + y := by
  classical
  have hbound := NimLosing_bound F hP
  have hxy : NimForbiddenBound F < x + y := by omega
  let s := Finset.range z
  let A := s.filter (fun c => ∃ a < x, IsLosing F a y c)
  let B := s.filter (fun c => ∃ b < y, IsLosing F x b c)
  have hA : A.card ≤ x := by
    have h := filter_exists_card_le (Finset.range x) s (fun a c => IsLosing F a y c)
      (fun a b hb c hc hb' hc' => NimLosing_unique F hb' hc')
    simpa [A] using h
  have hB : B.card ≤ y := by
    have h := filter_exists_card_le (Finset.range y) s (fun b c => IsLosing F x b c)
      (fun a b hb c hc hb' hc' => NimLosing_unique F hb' hc')
    simpa [B] using h
  have hs : s ⊆ A ∪ B := by
    intro c hc
    have hcz : c < z := Finset.mem_range.mp hc
    have hnc : ¬ IsLosing F x y c := by
      intro hPc
      have := NimLosing_unique F hPc hP
      omega
    have hF : triple x y c ∉ F := NimTriple_not_forbidden F (by omega)
    rcases NimLosing_child F hF hnc with ha | hb | ⟨d, hd, hPd⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hb⟩)
    · have := NimLosing_unique F hPd hP
      omega
  have hcard := (Finset.card_le_card hs).trans (Finset.card_union_le A B)
  have : s.card = z := Finset.card_range z
  omega

private theorem NimLosing_diagonal (F : Finset (Sym ℕ 3)) {n : ℕ}
    (hn : 2 * NimForbiddenBound F + F.card < n) : IsLosing F n n 0 := by
  by_contra hp
  have hF : triple n n 0 ∉ F := NimTriple_not_forbidden F (by omega)
  rcases NimLosing_child F hF hp with ⟨a, ha, hPa⟩ | ⟨b, hb, hPb⟩ | ⟨c, hc, _⟩
  · have h' := NimLosing_bound_of_large F
      ((isLosing_swap_last F a n 0).mp hPa) hn
    omega
  · have h' := NimLosing_bound_of_large F ((NimLosing_rotate F n b 0).mp hPb) hn
    omega
  · omega

private theorem NimCompletion_involutive (F : Finset (Sym ℕ 3)) (x : ℕ) :
    Function.Involutive (NimCompletion F x) := by
  intro y
  exact (NimLosing_unique F ((isLosing_swap_last F x y _).mp
    (NimCompletion_spec F x y)) (NimCompletion_spec F x (NimCompletion F x y))).symm

private def NimCutoff (F : Finset (Sym ℕ 3)) : ℕ :=
  4 * NimForbiddenBound F + 3 * F.card + 4

private theorem NimLosing_repeated_small (F : Finset (Sym ℕ 3)) {x y : ℕ}
    (hP : IsLosing F x y y) (hx : NimCutoff F < x) : False := by
  have hb := NimLosing_bound F ((NimLosing_rotate F x y y).mp hP)
  have hy : 2 * NimForbiddenBound F + F.card < y := by
    unfold NimCutoff at hx
    omega
  have hdiag := NimLosing_diagonal F hy
  have hz := NimLosing_unique_first F hP ((NimLosing_rotate F 0 y y).mpr hdiag)
  unfold NimCutoff at hx
  omega

private def NimS (F : Finset (Sym ℕ 3)) (x y : ℕ) : Prop :=
  y < x ∧ NimCompletion F x y < y

private theorem NimS_iff (F : Finset (Sym ℕ 3)) (x y : ℕ) :
    NimS F x y ↔ y < x ∧ ∃ z < y, IsLosing F x y z := by
  constructor
  · rintro ⟨hy, hz⟩
    exact ⟨hy, NimCompletion F x y, hz, NimCompletion_spec F x y⟩
  · rintro ⟨hy, z, hz, hp⟩
    exact ⟨hy, by rwa [← (NimLosing_iff_completion F x y z).mp hp]⟩

private theorem NimS_support (F : Finset (Sym ℕ 3)) {x y : ℕ}
    (hx : NimCutoff F < x) (hS : NimS F x y) : x < 2 * y := by
  have hP := (NimLosing_rotate F x y _).mp (NimCompletion_spec F x y)
  have h := NimLosing_bound_of_large F hP (by unfold NimCutoff at hx; omega)
  have := hS.2
  omega

open Classical in
private noncomputable def NimB (F : Finset (Sym ℕ 3)) (x y : ℕ) : ℕ :=
  ((Finset.range y).filter (NimS F x)).card

private noncomputable def NimRSet (F : Finset (Sym ℕ 3)) (x y : ℕ) : Finset ℕ :=
  (Finset.range y).filter (fun z => x ≤ NimCompletion F y z ∧ y < NimCompletion F y z)

private noncomputable def NimR (F : Finset (Sym ℕ 3)) (x y : ℕ) : ℕ :=
  (NimRSet F x y).card

private theorem NimB_le (F : Finset (Sym ℕ 3)) (x y : ℕ) : NimB F x y ≤ y := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range y)

open Classical in
private theorem NimB_succ (F : Finset (Sym ℕ 3)) (x y : ℕ) :
    NimB F x (y + 1) = NimB F x y + if NimS F x y then 1 else 0 := by
  classical
  unfold NimB
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

open Classical in
private theorem NimR_succ (F : Finset (Sym ℕ 3)) {x y : ℕ} (hy : y < x) :
    NimR F x y = NimR F (x + 1) y + if NimS F x y then 1 else 0 := by
  classical
  let t := NimCompletion F x y
  have hsplit : NimRSet F x y = NimRSet F (x + 1) y ∪
      ((Finset.range y).filter (fun z => NimCompletion F y z = x)) := by
    ext z
    simp only [NimRSet, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    omega
  have hdisj : Disjoint (NimRSet F (x + 1) y)
      ((Finset.range y).filter (fun z => NimCompletion F y z = x)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    simp only [NimRSet, Finset.mem_filter, Finset.mem_range] at hz hz'
    omega
  have hcard : ((Finset.range y).filter (fun z => NimCompletion F y z = x)).card =
      if NimS F x y then 1 else 0 := by
    by_cases hS : NimS F x y
    · have heq : (Finset.range y).filter (fun z => NimCompletion F y z = x) = {t} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hq⟩
          have hP := NimCompletion_spec F y z
          rw [hq] at hP
          exact NimLosing_unique F ((NimLosing_rotate F x y z).mpr hP)
            (NimCompletion_spec F x y)
        · intro hz
          subst z
          refine ⟨hS.2, ?_⟩
          exact (NimLosing_unique F ((NimLosing_rotate F x y t).mp
            (NimCompletion_spec F x y)) (NimCompletion_spec F y t)).symm
      simp [heq, hS]
    · have heq : (Finset.range y).filter (fun z => NimCompletion F y z = x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hz, hq⟩ := Finset.mem_filter.mp hz
        have hP := NimCompletion_spec F y z
        rw [hq] at hP
        exact hS ((NimS_iff F x y).mpr ⟨hy, z, Finset.mem_range.mp hz,
          (NimLosing_rotate F x y z).mpr hP⟩)
      simp [heq, hS]
  unfold NimR
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard]

private theorem Nim_hole_completion (F : Finset (Sym ℕ 3)) {x y z : ℕ}
    (hx : NimCutoff F < x) (hy : y < x) (hS : ¬ NimS F x y)
    (hz : z ∈ NimRSet F x y) : NimCompletion F x z < y := by
  have hz' := Finset.mem_filter.mp hz
  have hzy : z < y := Finset.mem_range.mp hz'.1
  have hq := hz'.2.1
  have hP := NimCompletion_spec F y z
  have hPx := (NimLosing_rotate F _ y z).mpr hP
  have hne : NimCompletion F y z ≠ x := by
    intro he
    rw [he] at hPx
    exact hS ((NimS_iff F x y).mpr ⟨hy, z, hzy, hPx⟩)
  have hqgt : x < NimCompletion F y z := by omega
  have hF : triple x y z ∉ F := NimTriple_not_forbidden F
    (by unfold NimCutoff at hx; omega)
  have hnot : ¬ IsLosing F x y z := by
    intro h
    have := NimLosing_unique_first F h hPx
    omega
  rcases NimLosing_child F hF hnot with ⟨a, ha, hPa⟩ | ⟨b, hb, hPb⟩ | ⟨c, hc, hPc⟩
  · have := NimLosing_unique_first F hPa hPx
    omega
  · have he := (NimLosing_iff_completion F x z b).mp
      ((isLosing_swap_last F x b z).mp hPb)
    omega
  · exact False.elim (hS ((NimS_iff F x y).mpr ⟨hy, c, by omega, hPc⟩))

private theorem Nim_hole_pair_not_swapped (F : Finset (Sym ℕ 3)) {x y z w : ℕ}
    (hx : NimCutoff F < x) (hy : y < x) (_hS : ¬ NimS F x y)
    (hz : z ∈ NimRSet F x y) (hw : w ∈ NimRSet F x y)
    (he : NimCompletion F x z = w) : False := by
  have hz' := Finset.mem_filter.mp hz
  have hw' := Finset.mem_filter.mp hw
  have hzy : z < y := Finset.mem_range.mp hz'.1
  have hwy : w < y := Finset.mem_range.mp hw'.1
  have hzP := NimCompletion_spec F y z
  have hwP := NimCompletion_spec F y w
  have hxP := NimCompletion_spec F x z
  rw [he] at hxP
  have hzyq : NimS F (NimCompletion F y z) y :=
    (NimS_iff F _ _).mpr ⟨hz'.2.2, z, hzy, (NimLosing_rotate F _ y z).mpr hzP⟩
  have hybig : NimForbiddenBound F < y := by
    have hsupp := NimS_support F (lt_of_lt_of_le hx hz'.2.1) hzyq
    unfold NimCutoff at hx
    omega
  have hF : triple y z w ∉ F := NimTriple_not_forbidden F (by omega)
  have hnot : ¬ IsLosing F y z w := by
    intro h
    have := NimLosing_unique_first F h hxP
    omega
  rcases NimLosing_child F hF hnot with ⟨a, ha, hPa⟩ | ⟨b, hb, hPb⟩ | ⟨c, hc, hPc⟩
  · have := NimLosing_unique_first F hPa hxP
    omega
  · have := NimLosing_unique_middle F hPb ((isLosing_swap_last F y w _).mp hwP)
    omega
  · have := NimLosing_unique F hPc hzP
    omega

private theorem Nim_hole_balance (F : Finset (Sym ℕ 3)) {x y : ℕ}
    (hx : NimCutoff F < x) (hy : y < x) (hS : ¬ NimS F x y) :
    NimR F x y ≤ NimB F x y := by
  classical
  let f (z : ℕ) := max z (NimCompletion F x z)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro z hz
    have hzy := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
    have hq := Nim_hole_completion F hx hy hS hz
    have hP := NimCompletion_spec F x z
    have hne : z ≠ NimCompletion F x z := by
      intro he
      rw [← he] at hP
      exact NimLosing_repeated_small F hP hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (max_lt hzy hq), ?_⟩
    apply (NimS_iff F x (f z)).mpr
    refine ⟨lt_trans (max_lt hzy hq) hy, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [show f z = NimCompletion F x z from max_eq_right hlt.le]
      exact ⟨z, hlt, (isLosing_swap_last F x z _).mp hP⟩
    · rw [show f z = z from max_eq_left hgt.le]
      exact ⟨NimCompletion F x z, hgt, hP⟩
  · intro z hz w hw he
    change max z (NimCompletion F x z) = max w (NimCompletion F x w) at he
    rcases le_total z (NimCompletion F x z) with hzq | hqz <;>
      rcases le_total w (NimCompletion F x w) with hwq | hqw
    · rw [max_eq_right hzq, max_eq_right hwq] at he
      exact (NimCompletion_involutive F x).injective he
    · rw [max_eq_right hzq, max_eq_left hqw] at he
      exact False.elim (Nim_hole_pair_not_swapped F hx hy hS hz hw he)
    · rw [max_eq_left hqz, max_eq_right hwq] at he
      exact False.elim (Nim_hole_pair_not_swapped F hx hy hS hw hz he.symm)
    · rwa [max_eq_left hqz, max_eq_left hqw] at he

private theorem Nim_diagonal_balance (F : Finset (Sym ℕ 3)) {x : ℕ}
    (hx : NimCutoff F < x) : NimR F x x + 2 * NimB F x x + 1 = x := by
  classical
  let q := NimCompletion F x
  let A := (Finset.range x).filter (fun y => x < q y)
  let B := (Finset.range x).filter (fun y => q y < y)
  let C := (Finset.range x).filter (fun y => y < q y ∧ q y < x)
  have hxpos : 0 < x := by unfold NimCutoff at hx; omega
  have hq0 : q 0 = x := by
    exact (NimLosing_unique F ((isLosing_swap_last F x x 0).mp
      (NimLosing_diagonal F (by unfold NimCutoff at hx; omega)))
      (NimCompletion_spec F x 0)).symm
  have hqx : q x = 0 := by
    exact (NimLosing_unique F (NimLosing_diagonal F
      (by unfold NimCutoff at hx; omega)) (NimCompletion_spec F x x)).symm
  have hfix (y : ℕ) : q y ≠ y := by
    intro he
    have hp := NimCompletion_spec F x y
    change IsLosing F x y (q y) at hp
    rw [he] at hp
    exact NimLosing_repeated_small F hp hx
  have hBC : B.card = C.card := by
    apply Finset.card_bij (fun y _ => q y)
    · intro y hy
      obtain ⟨hyx, hqy⟩ := Finset.mem_filter.mp hy
      have hyx' := Finset.mem_range.mp hyx
      have hqq := NimCompletion_involutive F x y
      change q (q y) = y at hqq
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (lt_trans hqy hyx'), by simpa [hqq] using And.intro hqy hyx'⟩
    · intro a ha b hb hab
      exact (NimCompletion_involutive F x).injective hab
    · intro y hy
      obtain ⟨hyx, hyq, hqx'⟩ := Finset.mem_filter.mp hy
      have hqq := NimCompletion_involutive F x y
      change q (q y) = y at hqq
      refine ⟨q y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqx', ?_⟩, hqq⟩
      simpa [hqq] using hyq
  have hpartition : Finset.range x = (A ∪ B) ∪ insert 0 C := by
    ext y
    simp only [A, B, C, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · intro hy
      by_cases he : y = 0
      · exact Or.inr (Or.inl he)
      · have hqx' : q y ≠ x := by
          intro h
          have h' := (NimCompletion_involutive F x).injective (h.trans hq0.symm)
          exact he h'
        have hf := hfix y
        omega
    · intro hy
      rcases hy with ((⟨h, _⟩ | ⟨h, _⟩) | (h | ⟨h, _⟩))
      · exact h
      · exact h
      · simpa [h] using hxpos
      · exact h
  have hdAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro y ha hb
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have := Finset.mem_range.mp ha'.1
    omega
  have hzero : 0 ∉ C := by
    simp [C, hq0]
  have hdisj : Disjoint (A ∪ B) (insert 0 C) := by
    apply Finset.disjoint_left.mpr
    intro y hab hc
    have hab' := Finset.mem_union.mp hab
    have hc' := Finset.mem_insert.mp hc
    rcases hc' with he | hc'
    · subst y
      rcases hab' with ha | hb
      · have := (Finset.mem_filter.mp ha).2
        omega
      · have := (Finset.mem_filter.mp hb).2
        omega
    · obtain ⟨hyx, hyq, hqx'⟩ := Finset.mem_filter.mp hc'
      rcases hab' with ha | hb
      · have := (Finset.mem_filter.mp ha).2
        omega
      · have := (Finset.mem_filter.mp hb).2
        omega
  have hR : NimR F x x = A.card := by
    unfold NimR
    congr 1
    ext y
    simp [NimRSet, A, q, and_iff_right_of_imp Nat.le_of_lt]
  have hB : NimB F x x = B.card := by
    unfold NimB
    congr 1
    ext y
    simp only [B, NimS, Finset.mem_filter, Finset.mem_range, q]
    tauto
  have hcard := congrArg Finset.card hpartition
  rw [Finset.card_range, Finset.card_union_of_disjoint hdisj,
    Finset.card_union_of_disjoint hdAB, Finset.card_insert_of_notMem hzero] at hcard
  omega

/-! ## Packing the dyadic approximations -/

private def PackedSeed (F : Finset (Sym ℕ 3)) (n t a b : ℕ) : Prop :=
  b < a ∧ b < n ∧
    ((a < n ∧ a < b + NimB F a a + 1) ∨
      (a = n ∧ b < t ∧ t ≤ b + NimB F n t) ∨
      (t ≤ b ∧ n ≤ a ∧ a < n + NimR F n b) ∨
      (b < t ∧ n < a ∧ a < n + 1 + NimR F (n + 1) b))

private def ExtendSeed (n : ℕ) (s : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  if b < n then s a b else
    if h : b < a then a < 2 * b ∧ ¬ ExtendSeed n s b (a / 2) else False
termination_by a

private def PackedConfig (F : Finset (Sym ℕ 3)) (n t a b : ℕ) : Prop :=
  ExtendSeed n (PackedSeed F n t) a b

private def PairCone (p : ℕ × ℕ) : Prop := p.2 < p.1 ∧ p.1 < 2 * p.2

private def PairParent (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1 / 2)

private def PairChild (p : ℕ × ℕ) (e : ℕ) : ℕ × ℕ := (2 * p.2 + e, p.1)

open Classical in
private def TreeSwapRel (n : ℕ) (p q a b : ℕ × ℕ) : Prop :=
  if a.2 < n then b = Equiv.swap p q a else
    if _h : PairCone a then
      n ≤ b.2 ∧ PairCone b ∧ a.1 % 2 = b.1 % 2 ∧
        TreeSwapRel n p q (PairParent a) (PairParent b)
    else b = a
termination_by a.1
decreasing_by exact _h.1

private theorem PairChild_parent (a : ℕ × ℕ) : PairChild (PairParent a) (a.1 % 2) = a := by
  ext <;> simp [PairChild, PairParent, Nat.div_add_mod]

private theorem PairParent_child (a : ℕ × ℕ) {e : ℕ} (he : e < 2) :
    PairParent (PairChild a e) = a := by
  apply Prod.ext
  · rfl
  · dsimp [PairChild, PairParent]
    omega

private theorem PairChild_cone {p : ℕ × ℕ} (hp : PairCone p) {e : ℕ} (he : e < 2) :
    PairCone (PairChild p e) := by
  simp only [PairCone, PairChild] at *
  omega

private theorem swap_root_properties (n : ℕ) (p q a : ℕ × ℕ)
    (hp : PairCone p ∧ n ≤ p.1 ∧ p.2 < n)
    (hq : PairCone q ∧ n ≤ q.1 ∧ q.2 < n) :
    (Equiv.swap p q a = a ∨
      (PairCone a ∧ PairCone (Equiv.swap p q a) ∧ n ≤ a.1 ∧ n ≤ (Equiv.swap p q a).1)) ∧
    (a.2 < n ↔ (Equiv.swap p q a).2 < n) := by
  classical
  by_cases ha : a = p
  · subst a
    simpa using And.intro (Or.inr ⟨hp.1, hq.1, hp.2.1, hq.2.1⟩)
      (iff_of_true hp.2.2 hq.2.2)
  · by_cases ha' : a = q
    · subst a
      simpa using And.intro (Or.inr ⟨hq.1, hp.1, hq.2.1, hp.2.1⟩)
        (iff_of_true hq.2.2 hp.2.2)
    · simp [Equiv.swap_apply_of_ne_of_ne ha ha']

private theorem TreeSwapRel_properties (n : ℕ) (p q : ℕ × ℕ)
    (hp : PairCone p ∧ n ≤ p.1 ∧ p.2 < n)
    (hq : PairCone q ∧ n ≤ q.1 ∧ q.2 < n) (a b : ℕ × ℕ)
    (hR : TreeSwapRel n p q a b) :
    (b = a ∨ (PairCone a ∧ PairCone b ∧ n ≤ a.1 ∧ n ≤ b.1)) ∧
    (a.2 < n ↔ b.2 < n) := by
  rw [TreeSwapRel] at hR
  split_ifs at hR with ha hc
  · subst b
    exact swap_root_properties n p q a hp hq
  · refine ⟨Or.inr ⟨hc, hR.2.1, ?_, ?_⟩, ?_⟩
    · exact le_trans (Nat.le_of_not_gt ha) hc.1.le
    · exact le_trans hR.1 hR.2.1.1.le
    · exact iff_of_false ha (not_lt_of_ge hR.1)
  · subst b
    exact ⟨Or.inl rfl, Iff.rfl⟩

private theorem TreeSwapRel_symmetric (n : ℕ) (p q : ℕ × ℕ)
    (hp : PairCone p ∧ n ≤ p.1 ∧ p.2 < n)
    (hq : PairCone q ∧ n ≤ q.1 ∧ q.2 < n) (a b : ℕ × ℕ)
    (hR : TreeSwapRel n p q a b) : TreeSwapRel n p q b a := by
  induction h : a.1 using Nat.strong_induction_on generalizing a b with
  | ind k ih =>
    have props := TreeSwapRel_properties n p q hp hq a b hR
    rw [TreeSwapRel] at hR
    split_ifs at hR with ha hc
    · have hb : b.2 < n := props.2.mp ha
      rw [TreeSwapRel, ite_eq_left hb]
      rw [hR]
      simp
    · rw [TreeSwapRel, ite_eq_right (not_lt_of_ge hR.1), dite_eq_left hR.2.1]
      refine ⟨Nat.le_of_not_gt ha, hc, hR.2.2.1.symm, ?_⟩
      exact ih (PairParent a).1 (by exact h ▸ hc.1) (PairParent a) (PairParent b)
        hR.2.2.2 rfl
    · subst b
      rw [TreeSwapRel, ite_eq_right ha, dite_eq_right hc]

private theorem TreeSwapRel_unique (n : ℕ) (p q a b c : ℕ × ℕ)
    (hb : TreeSwapRel n p q a b) (hc : TreeSwapRel n p q a c) : b = c := by
  induction h : a.1 using Nat.strong_induction_on generalizing a b c with
  | ind k ih =>
    rw [TreeSwapRel] at hb hc
    split_ifs at hb hc with ha hcone
    · exact hb.trans hc.symm
    · have he := ih (PairParent a).1 (by exact h ▸ hcone.1) (PairParent a)
        (PairParent b) (PairParent c) hb.2.2.2 hc.2.2.2 rfl
      have he₁ := congrArg Prod.fst he
      have he₂ := congrArg Prod.snd he
      simp only [PairParent] at he₁ he₂
      have hmod := hb.2.2.1.symm.trans hc.2.2.1
      ext <;> omega
    · exact hb.trans hc.symm

private theorem TreeSwapRel_exists (n : ℕ) (p q : ℕ × ℕ)
    (hp : PairCone p ∧ n ≤ p.1 ∧ p.2 < n)
    (hq : PairCone q ∧ n ≤ q.1 ∧ q.2 < n) (a : ℕ × ℕ) :
    ∃ b, TreeSwapRel n p q a b := by
  induction h : a.1 using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    by_cases ha : a.2 < n
    · exact ⟨Equiv.swap p q a, by rw [TreeSwapRel, ite_eq_left ha]⟩
    · by_cases hc : PairCone a
      · obtain ⟨b, hb⟩ := ih (PairParent a).1 (by exact h ▸ hc.1) (PairParent a) rfl
        have props := TreeSwapRel_properties n p q hp hq (PairParent a) b hb
        let c := PairChild b (a.1 % 2)
        have he : a.1 % 2 < 2 := Nat.mod_lt _ (by omega)
        have hcb : PairParent c = b := PairParent_child b he
        have hcn : n ≤ c.2 := by
          rcases props.1 with hba | hba
          · change n ≤ b.1
            rw [hba]
            exact Nat.le_of_not_gt ha
          · exact hba.2.2.2
        have hcc : PairCone c := by
          rcases props.1 with hba | hba
          · simpa [c, hba, PairChild_parent] using hc
          · exact PairChild_cone hba.2.1 he
        refine ⟨c, ?_⟩
        rw [TreeSwapRel, ite_eq_right ha, dite_eq_left hc]
        refine ⟨hcn, hcc, ?_, ?_⟩
        · simp [c, PairChild, Nat.add_mod, Nat.mod_eq_of_lt he]
        · rwa [hcb]
      · exact ⟨a, by rw [TreeSwapRel, ite_eq_right ha, dite_eq_right hc]⟩

private def PairD (a : ℕ × ℕ) : ℤ := (a.1 : ℤ) - a.2

private def PairE (a : ℕ × ℕ) : ℤ := 2 * (a.2 : ℤ) - a.1

private theorem PairChild_coordinates (a : ℕ × ℕ) (e : ℕ) :
    PairD (PairChild a e) = PairE a + e ∧
    PairE (PairChild a e) = 2 * PairD a - e := by
  simp [PairD, PairE, PairChild]
  constructor <;> ring

private theorem ExtendSeed_congr_rel (n : ℕ) (p q : ℕ × ℕ)
    (hp : PairCone p ∧ n ≤ p.1 ∧ p.2 < n)
    (hq : PairCone q ∧ n ≤ q.1 ∧ q.2 < n)
    (s t : ℕ → ℕ → Prop)
    (hst : ∀ a : ℕ × ℕ, a.2 < n →
      (s a.1 a.2 ↔ t (Equiv.swap p q a).1 (Equiv.swap p q a).2))
    (a b : ℕ × ℕ) (hR : TreeSwapRel n p q a b) :
    ExtendSeed n s a.1 a.2 ↔ ExtendSeed n t b.1 b.2 := by
  induction h : a.1 using Nat.strong_induction_on generalizing a b with
  | ind k ih =>
    rw [← h]
    have props := TreeSwapRel_properties n p q hp hq a b hR
    rw [TreeSwapRel] at hR
    split_ifs at hR with ha hc
    · have hb := props.2.mp ha
      rw [ExtendSeed.eq_1 n s a.1 a.2, ite_eq_left ha, ExtendSeed.eq_1 n t b.1 b.2, ite_eq_left hb, hR]
      exact hst a ha
    · have hb := hR.2.1
      rw [ExtendSeed.eq_1 n s a.1 a.2, ite_eq_right ha, dite_eq_left hc.1,
        ExtendSeed.eq_1 n t b.1 b.2, ite_eq_right (not_lt_of_ge hR.1), dite_eq_left hb.1]
      simp only [hc.2, hb.2, true_and]
      exact not_congr (ih (PairParent a).1 (by exact h ▸ hc.1) (PairParent a)
        (PairParent b) hR.2.2.2 rfl)
    · subst b
      have he (u : ℕ → ℕ → Prop) : ¬ ExtendSeed n u a.1 a.2 := by
        rw [ExtendSeed, ite_eq_right ha]
        split_ifs with hlt
        · intro hh
          exact hc ⟨hlt, hh.1⟩
        · exact not_false
      exact iff_of_false (he s) (he t)

private theorem ExtendSeed_swap_direction (n : ℕ) (p q : ℕ × ℕ)
    (_hp : PairCone p ∧ n ≤ p.1 ∧ p.2 < n)
    (_hq : PairCone q ∧ n ≤ q.1 ∧ q.2 < n)
    (s : ℕ → ℕ → Prop) (hsp : s p.1 p.2) (hsq : ¬ s q.1 q.2)
    (hD : PairD q ≤ PairD p) (hE : PairE p ≤ PairE q)
    (a b : ℕ × ℕ) (hR : TreeSwapRel n p q a b) :
    (ExtendSeed n s a.1 a.2 → PairD b ≤ PairD a ∧ PairE a ≤ PairE b) ∧
    (¬ ExtendSeed n s a.1 a.2 → PairD a ≤ PairD b ∧ PairE b ≤ PairE a) := by
  induction h : a.1 using Nat.strong_induction_on generalizing a b with
  | ind k ih =>
    rw [← h]
    have hRab := hR
    rw [TreeSwapRel] at hR
    split_ifs at hR with ha hc
    · subst b
      rw [ExtendSeed, ite_eq_left ha]
      by_cases hap : a = p
      · subst a
        simp only [Equiv.swap_apply_left]
        exact ⟨fun _ => ⟨hD, hE⟩, fun hn => False.elim (hn hsp)⟩
      · by_cases haq : a = q
        · subst a
          simp only [Equiv.swap_apply_right]
          exact ⟨fun hh => False.elim (hsq hh), fun _ => ⟨hD, hE⟩⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hap haq]
          exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩
    · have hh := ih (PairParent a).1 (by exact h ▸ hc.1) (PairParent a)
        (PairParent b) hR.2.2.2 rfl
      have hcoordA := PairChild_coordinates (PairParent a) (a.1 % 2)
      have hcoordB := PairChild_coordinates (PairParent b) (b.1 % 2)
      rw [PairChild_parent] at hcoordA hcoordB
      rw [ExtendSeed, ite_eq_right ha, dite_eq_left hc.1]
      simp only [hc.2, true_and]
      constructor
      · intro hn
        have hdir := hh.2 hn
        rw [hR.2.2.1] at hcoordA
        constructor <;> omega
      · intro hn
        have hdir := hh.1 (Classical.not_not.mp hn)
        rw [hR.2.2.1] at hcoordA
        constructor <;> omega
    · subst b
      exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩

private noncomputable def TreeSwap (n : ℕ) (p q : ℕ × ℕ)
    (hp : PairCone p ∧ n ≤ p.1 ∧ p.2 < n)
    (hq : PairCone q ∧ n ≤ q.1 ∧ q.2 < n) : (ℕ × ℕ) ≃ (ℕ × ℕ) :=
  Equiv.ofBijective (fun a => (TreeSwapRel_exists n p q hp hq a).choose)
    ⟨fun a b hab => by
      dsimp only at hab
      have ha := (TreeSwapRel_exists n p q hp hq a).choose_spec
      have hb := (TreeSwapRel_exists n p q hp hq b).choose_spec
      rw [← hab] at hb
      exact TreeSwapRel_unique n p q _ a b
        (TreeSwapRel_symmetric n p q hp hq _ _ ha)
        (TreeSwapRel_symmetric n p q hp hq _ _ hb),
      fun b => by
        obtain ⟨a, ha⟩ := TreeSwapRel_exists n p q hp hq b
        refine ⟨a, ?_⟩
        exact TreeSwapRel_unique n p q a _ b
          (TreeSwapRel_exists n p q hp hq a).choose_spec
          (TreeSwapRel_symmetric n p q hp hq b a ha)⟩

private theorem TreeSwap_spec (n : ℕ) (p q : ℕ × ℕ)
    (hp : PairCone p ∧ n ≤ p.1 ∧ p.2 < n)
    (hq : PairCone q ∧ n ≤ q.1 ∧ q.2 < n) (a : ℕ × ℕ) :
    TreeSwapRel n p q a (TreeSwap n p q hp hq a) :=
  (TreeSwapRel_exists n p q hp hq a).choose_spec

private theorem NimB_support_bound (F : Finset (Sym ℕ 3)) {n t : ℕ}
    (hn : NimCutoff F < n) : NimB F n t ≤ t - (n / 2 + 1) := by
  classical
  have hsub : (Finset.range t).filter (NimS F n) ⊆
      Finset.Ico (n / 2 + 1) t := by
    intro b hb
    obtain ⟨hbt, hS⟩ := Finset.mem_filter.mp hb
    have hs := NimS_support F hn hS
    exact Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp hbt⟩
  have h := Finset.card_le_card hsub
  simpa [NimB, Nat.card_Ico] using h

private theorem PackedSeed_fixed_step (F : Finset (Sym ℕ 3)) {n t : ℕ}
    (hn : NimCutoff F < n) (ht : t < n)
    (hfix : NimS F n t ∨ NimB F n t = 0) :
    PackedSeed F n t = PackedSeed F n (t + 1) := by
  funext a b
  apply propext
  have hB := NimB_succ F n t
  have hR := NimR_succ F ht
  have hbound := NimB_le F n t
  by_cases hS : NimS F n t
  · simp only [hS, ite_true] at hB hR
    by_cases hb : b = t
    · subst b
      simp only [PackedSeed]
      omega
    · simp only [PackedSeed]
      omega
  · have hB0 : NimB F n t = 0 := hfix.resolve_left hS
    have hR0 : NimR F n t = 0 := Nat.eq_zero_of_le_zero (by
      simpa [hB0] using Nim_hole_balance F hn ht hS)
    simp only [hS, ite_false, hB0, hR0, Nat.add_zero] at hB hR
    by_cases hb : b = t
    · subst b
      simp only [PackedSeed, hB0, hB, hR0, ← hR]
      omega
    · simp only [PackedSeed, hB0, hB]
      omega

private theorem PackedSeed_moved_step (F : Finset (Sym ℕ 3)) {n t : ℕ}
    (hn : NimCutoff F < n) (ht : t < n)
    (hS : ¬ NimS F n t) (hBpos : 0 < NimB F n t) :
    let p := (n, t - NimB F n t)
    let q := (n + NimR F n t, t)
    (PairCone p ∧ n ≤ p.1 ∧ p.2 < n) ∧
    (PairCone q ∧ n ≤ q.1 ∧ q.2 < n) ∧
    PackedSeed F n t p.1 p.2 ∧ ¬ PackedSeed F n t q.1 q.2 ∧
    PairD q ≤ PairD p ∧ PairE p ≤ PairE q ∧
    ∀ a : ℕ × ℕ, PackedSeed F n t a.1 a.2 ↔
      PackedSeed F n (t + 1) (Equiv.swap p q a).1 (Equiv.swap p q a).2 := by
  dsimp only
  have hB := NimB_succ F n t
  have hR := NimR_succ F ht
  simp only [hS, ite_false, Nat.add_zero] at hB hR
  have hbound := NimB_le F n t
  have hsupp := NimB_support_bound F hn (t := t)
  have hrb := Nim_hole_balance F hn ht hS
  have hsum : t - NimB F n t + NimB F n t = t := Nat.sub_add_cancel hbound
  have hless : t - NimB F n t < t := by omega
  have htbig : n / 2 + 1 ≤ t := by omega
  have hpcone : PairCone (n, t - NimB F n t) := by
    simp only [PairCone]
    omega
  have hqcone : PairCone (n + NimR F n t, t) := by
    simp only [PairCone]
    simp only [PairCone] at hpcone
    omega
  refine ⟨⟨hpcone, le_rfl, by omega⟩, ⟨hqcone, by omega, ht⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PackedSeed]
    refine ⟨lt_trans hless ht, lt_trans hless ht, Or.inr (Or.inl ?_)⟩
    exact ⟨True.intro, hless, hsum.ge⟩
  · simp only [PackedSeed]
    omega
  · simp only [PairD, Nat.cast_add]
    omega
  · simp only [PairE, Nat.cast_add]
    omega
  · intro a
    by_cases hap : a = (n, t - NimB F n t)
    · subst a
      simp only [Equiv.swap_apply_left, PackedSeed, hB, hsum]
      apply iff_of_true
      · exact ⟨lt_trans hless ht, lt_trans hless ht,
          Or.inr (Or.inl ⟨True.intro, hless, le_rfl⟩)⟩
      · refine ⟨by omega, ht, ?_⟩
        by_cases hr0 : NimR F n t = 0
        · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
    · by_cases haq : a = (n + NimR F n t, t)
      · subst a
        simp only [Equiv.swap_apply_right, PackedSeed, hB]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hap haq]
        have hpne : a.1 ≠ n ∨ a.2 ≠ t - NimB F n t := by
          by_contra! he
          exact hap (Prod.ext he.1 he.2)
        have hqne : a.1 ≠ n + NimR F n t ∨ a.2 ≠ t := by
          by_contra! he
          exact haq (Prod.ext he.1 he.2)
        by_cases hb : a.2 = t
        · simp only [PackedSeed, hB, hb, ← hR]
          omega
        · simp only [PackedSeed, hB]
          omega

private def DirectedEquiv (s t : ℕ × ℕ → Prop) : Prop :=
  ∃ e : (ℕ × ℕ) ≃ (ℕ × ℕ),
    (∀ a, s a ↔ t (e a)) ∧
    (∀ a, s a → PairD (e a) ≤ PairD a ∧ PairE a ≤ PairE (e a))

private theorem DirectedEquiv_refl (s : ℕ × ℕ → Prop) : DirectedEquiv s s :=
  ⟨Equiv.refl _, fun _ => Iff.rfl, fun _ _ => ⟨le_rfl, le_rfl⟩⟩

private theorem DirectedEquiv_trans {s t u : ℕ × ℕ → Prop}
    (h₁ : DirectedEquiv s t) (h₂ : DirectedEquiv t u) : DirectedEquiv s u := by
  obtain ⟨e, he, hde⟩ := h₁
  obtain ⟨f, hf, hdf⟩ := h₂
  refine ⟨e.trans f, fun a => (he a).trans (hf (e a)), ?_⟩
  intro a ha
  have h₁ := hde a ha
  have h₂ := hdf (e a) ((he a).mp ha)
  exact ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩

private theorem PackedConfig_directed_step (F : Finset (Sym ℕ 3)) {n t : ℕ}
    (hn : NimCutoff F < n) (ht : t < n) :
    DirectedEquiv (fun a => PackedConfig F n t a.1 a.2)
      (fun a => PackedConfig F n (t + 1) a.1 a.2) := by
  classical
  by_cases hf : NimS F n t ∨ NimB F n t = 0
  · have he := PackedSeed_fixed_step F hn ht hf
    unfold PackedConfig
    rw [he]
    exact DirectedEquiv_refl _
  · have hS : ¬ NimS F n t := fun h => hf (Or.inl h)
    have hB : 0 < NimB F n t := Nat.pos_of_ne_zero (fun h => hf (Or.inr h))
    obtain ⟨hp, hq, hsp, hsq, hD, hE, hst⟩ := PackedSeed_moved_step F hn ht hS hB
    let p := (n, t - NimB F n t)
    let q := (n + NimR F n t, t)
    refine ⟨TreeSwap n p q hp hq, ?_, ?_⟩
    · intro a
      exact ExtendSeed_congr_rel n p q hp hq (PackedSeed F n t)
        (PackedSeed F n (t + 1)) (fun b _ => hst b) a _ (TreeSwap_spec n p q hp hq a)
    · intro a ha
      exact (ExtendSeed_swap_direction n p q hp hq (PackedSeed F n t)
        hsp hsq hD hE a _ (TreeSwap_spec n p q hp hq a)).1 ha

private theorem PackedConfig_directed_row (F : Finset (Sym ℕ 3)) {n : ℕ}
    (hn : NimCutoff F < n) (t : ℕ) (ht : t ≤ n) :
    DirectedEquiv (fun a => PackedConfig F n 0 a.1 a.2)
      (fun a => PackedConfig F n t a.1 a.2) := by
  induction t with
  | zero => exact DirectedEquiv_refl _
  | succ t ih =>
    exact DirectedEquiv_trans (ih (by omega)) (PackedConfig_directed_step F hn (by omega))

private theorem NimR_diag_succ (F : Finset (Sym ℕ 3)) (n : ℕ) :
    NimR F (n + 1) n = NimR F n n := by
  unfold NimR
  congr 1
  ext z
  simp only [NimRSet, Finset.mem_filter, Finset.mem_range]
  omega

private theorem PackedSeed_end_below (F : Finset (Sym ℕ 3)) (n a b : ℕ) (hb : b < n) :
    PackedSeed F n n a b ↔ PackedSeed F (n + 1) 0 a b := by
  by_cases ha : a = n
  · subst a
    simp [PackedSeed]
    omega
  · simp only [PackedSeed]
    omega

private theorem PackedConfig_end (F : Finset (Sym ℕ 3)) {n : ℕ} (hn : NimCutoff F < n) :
    PackedConfig F n n = PackedConfig F (n + 1) 0 := by
  funext a b
  apply propext
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    unfold PackedConfig
    by_cases hb : b < n
    · rw [ExtendSeed.eq_1 n, ite_eq_left hb, ExtendSeed.eq_1 (n + 1), ite_eq_left (by omega)]
      exact PackedSeed_end_below F n a b hb
    · by_cases hbn : b = n
      · subst b
        rw [ExtendSeed.eq_1 n, ite_eq_right (lt_irrefl n), ExtendSeed.eq_1 (n + 1),
          ite_eq_left (Nat.lt_succ_self n)]
        have hbal := Nim_diagonal_balance F hn
        have hr := NimR_diag_succ F n
        by_cases hna : n < a
        · rw [dite_eq_left hna]
          by_cases ha2 : a < 2 * n
          · have hhalf : a / 2 < n := by omega
            rw [ExtendSeed.eq_1 n, ite_eq_left hhalf]
            simp only [PackedSeed, ha2, true_and, hr]
            omega
          · simp only [ha2, false_and, PackedSeed, hr]
            simp only [false_iff, not_and]
            intro hna' hnn hdisj
            rcases hdisj with h | h | h | h <;> omega
        · rw [dite_eq_right hna]
          simp [PackedSeed, hna]
      · have hb' : ¬ b < n + 1 := by omega
        rw [ExtendSeed.eq_1 n, ite_eq_right hb, ExtendSeed.eq_1 (n + 1), ite_eq_right hb']
        by_cases hba : b < a
        · rw [dite_eq_left hba, dite_eq_left hba]
          exact and_congr_right (fun _ => not_congr (ih b hba (a / 2)))
        · rw [dite_eq_right hba, dite_eq_right hba]

private def NimApprox (F : Finset (Sym ℕ 3)) (n : ℕ) (a : ℕ × ℕ) : Prop :=
  PackedConfig F n 0 a.1 a.2

private theorem NimApprox_directed (F : Finset (Sym ℕ 3)) {n m : ℕ}
    (hn : NimCutoff F < n) (hnm : n ≤ m) :
    DirectedEquiv (NimApprox F n) (NimApprox F m) := by
  induction m, hnm using Nat.le_induction with
  | base => exact DirectedEquiv_refl _
  | succ m hnm ih =>
    have hrow := PackedConfig_directed_row F (lt_of_lt_of_le hn hnm) m le_rfl
    rw [PackedConfig_end F (lt_of_lt_of_le hn hnm)] at hrow
    exact DirectedEquiv_trans ih hrow

private theorem ExtendSeed_support (n : ℕ) (s : ℕ → ℕ → Prop)
    (hs : ∀ a b, s a b → b < a) {a b : ℕ} (h : ExtendSeed n s a b) : b < a := by
  rw [ExtendSeed] at h
  split_ifs at h with hb hba
  · exact hs a b h
  · exact hba

private theorem NimApprox_order (F : Finset (Sym ℕ 3)) (n : ℕ) {a : ℕ × ℕ}
    (ha : NimApprox F n a) : a.2 < a.1 :=
  ExtendSeed_support n (PackedSeed F n 0) (fun _ _ h => h.1) ha

private theorem NimR_support_bound (F : Finset (Sym ℕ 3)) {n b : ℕ}
    (hn : NimCutoff F < n) (_hb : b < n) : NimR F n b ≤ 2 * b - n := by
  classical
  have hmap : ∀ z ∈ NimRSet F n b, NimCompletion F b z ∈ Finset.Ico n (2 * b) := by
    intro z hz
    obtain ⟨hz, hnz, hbz⟩ := Finset.mem_filter.mp hz
    have hS : NimS F (NimCompletion F b z) b :=
      (NimS_iff F _ _).mpr ⟨hbz, z, Finset.mem_range.mp hz,
        (NimLosing_rotate F _ b z).mpr (NimCompletion_spec F b z)⟩
    exact Finset.mem_Ico.mpr ⟨hnz, NimS_support F (lt_of_lt_of_le hn hnz) hS⟩
  have hc := Finset.card_le_card_of_injOn (NimCompletion F b) hmap
    (NimCompletion_involutive F b).injective.injOn
  simpa [NimR, Nat.card_Ico] using hc

private theorem NimApprox_cone_large (F : Finset (Sym ℕ 3)) {n : ℕ}
    (hn : NimCutoff F < n) {a : ℕ × ℕ} (ha : NimApprox F n a)
    (hna : n ≤ a.1) : PairCone a := by
  have hlt := NimApprox_order F n ha
  unfold NimApprox PackedConfig at ha
  rw [ExtendSeed] at ha
  split_ifs at ha with hb
  · have hr := NimR_support_bound F hn hb
    have hs : a.1 < n + NimR F n a.2 := by
      simp only [PackedSeed] at ha
      omega
    have hrpos : 0 < NimR F n a.2 := by omega
    exact ⟨hlt, by omega⟩
  · exact ⟨hlt, ha.1⟩

private theorem NimApprox_base (F : Finset (Sym ℕ 3)) (n : ℕ) {a b : ℕ} (hb : b < n) :
    NimApprox F n (a, b) ↔ b < a ∧
      ((a < n ∧ a ≤ b + NimB F a a) ∨
        (n ≤ a ∧ a < n + NimR F n b)) := by
  unfold NimApprox PackedConfig
  rw [ExtendSeed, ite_eq_left hb]
  simp only [PackedSeed]
  omega

private theorem NimR_edge_forces_zero (F : Finset (Sym ℕ 3)) {n b : ℕ}
    (hb : NimCutoff F < b) (hbn : b < n) (hn : n < 2 * b)
    (hr : 2 * b - n ≤ NimR F n b) : NimB F b b = 0 := by
  have hstep : ∀ j ≤ n, b < j → 2 * b - j ≤ NimR F j b := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact fun _ => hr
    | of_succ j hj ih =>
      intro hbj
      have hnext := ih (by omega)
      have hR := NimR_succ F hbj
      by_cases hS : NimS F j b
      · simp only [hS, ite_true] at hR
        omega
      · have hhole := Nim_hole_balance F (lt_trans hb hbj) hbj hS
        have hbound := NimB_support_bound F (lt_trans hb hbj) (t := b)
        simp only [hS, ite_false, Nat.add_zero] at hR
        omega
  have hlast := hstep (b + 1) (by omega) (by omega)
  have hdiag := Nim_diagonal_balance F hb
  rw [NimR_diag_succ] at hlast
  omega

private theorem NimApprox_base_no_edge (F : Finset (Sym ℕ 3)) {c n : ℕ}
    (hc : NimCutoff F ≤ c) (hn : 2 * c + 2 ≤ n)
    (hwell : ∀ b, c < b → 0 < NimB F b b)
    {a b : ℕ} (hna : n ≤ a) (hab : NimApprox F n (a, b)) (hb : b < n) :
    a + 1 < 2 * b := by
  have hn' : NimCutoff F < n := by omega
  have hcone := NimApprox_cone_large F hn' hab hna
  have hbase := (NimApprox_base F n hb).mp hab
  have hr : a < n + NimR F n b := by omega
  by_contra! hbad
  have haeq : a + 1 = 2 * b := by simp only [PairCone] at hcone; omega
  have hcb : c < b := by omega
  have hb' : NimCutoff F < b := by omega
  have he := NimR_edge_forces_zero F hb' hb (by omega) (by omega)
  have hp := hwell b hcb
  omega

private theorem NimApprox_tail (F : Finset (Sym ℕ 3)) (n : ℕ) {a b : ℕ} (hb : n ≤ b) :
    NimApprox F n (a, b) ↔ b < a ∧ a < 2 * b ∧ ¬ NimApprox F n (b, a / 2) := by
  unfold NimApprox PackedConfig
  rw [ExtendSeed.eq_1, ite_eq_right (not_lt_of_ge hb)]
  by_cases hba : b < a
  · rw [dite_eq_left hba]
    simp [hba]
  · rw [dite_eq_right hba]
    simp [hba]

private theorem NimApprox_half (F : Finset (Sym ℕ 3)) {n a b : ℕ}
    (hn : NimCutoff F < n) (hna : 2 * n ≤ a) (hbhalf : b < 2 * (a / 2)) :
    NimApprox F n (a, b) ↔
      b < a ∧ a < 2 * b ∧ NimApprox F n (a / 2, b / 2) := by
  have hnpos : 0 < n := by unfold NimCutoff at hn; omega
  constructor
  · intro hab
    have hc := NimApprox_cone_large F hn hab (by omega)
    have hb : n ≤ b := by simp only [PairCone] at hc; omega
    have h₁ := (NimApprox_tail F n hb).mp hab
    have hnot := h₁.2.2
    have hpcone : a / 2 < b := by omega
    have h₂ := NimApprox_tail F n (a := b) (b := a / 2) (by omega)
    have hhalf : NimApprox F n (a / 2, b / 2) := by
      by_contra hh
      exact hnot (h₂.mpr ⟨hpcone, hbhalf, hh⟩)
    exact ⟨h₁.1, h₁.2.1, hhalf⟩
  · rintro ⟨hba, hab, hhalf⟩
    have hb : n ≤ b := by omega
    rw [NimApprox_tail F n hb]
    refine ⟨hba, hab, ?_⟩
    intro hparent
    have h₂ := (NimApprox_tail F n (a := b) (b := a / 2) (by omega)).mp hparent
    exact h₂.2.2 hhalf

private theorem NimApprox_cross_double (F : Finset (Sym ℕ 3)) {n N a b : ℕ}
    (hn : NimCutoff F < n) (hN : n ≤ N) (ha : 2 * N ≤ a) (hb : b < 2 * N) :
    NimApprox F n (a, b) ↔ NimApprox F n (a / 2, b / 2) := by
  have hna : 2 * n ≤ a := by omega
  have hbhalf : b < 2 * (a / 2) := by omega
  rw [NimApprox_half F hn hna hbhalf]
  constructor
  · exact fun h => h.2.2
  · intro h
    have hc := NimApprox_cone_large F hn h (by omega)
    simp only [PairCone] at hc
    exact ⟨by omega, by omega, h⟩

private def CrossBox (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico N (2 * N)).product (Finset.range N)

open Classical in
private noncomputable def CrossCount (s : ℕ × ℕ → Prop) (N : ℕ) : ℕ :=
  ((CrossBox N).filter s).card

private theorem mem_CrossBox (N : ℕ) (a : ℕ × ℕ) :
    a ∈ CrossBox N ↔ N ≤ a.1 ∧ a.1 < 2 * N ∧ a.2 < N := by
  simp only [CrossBox, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_Ico, Finset.mem_range, and_assoc]

private def DoublePair (a e : ℕ × ℕ) : ℕ × ℕ := (2 * a.1 + e.1, 2 * a.2 + e.2)

private theorem CrossCount_double (F : Finset (Sym ℕ 3)) {n N : ℕ}
    (hn : NimCutoff F < n) (hN : n ≤ N) :
    CrossCount (NimApprox F n) (2 * N) = 4 * CrossCount (NimApprox F n) N := by
  classical
  let A := (CrossBox (2 * N)).filter (NimApprox F n)
  let B := ((CrossBox N).filter (NimApprox F n)).product
    ((Finset.range 2).product (Finset.range 2))
  have heq : A.card = B.card := by
    apply Finset.card_bij (fun a _ => ((a.1 / 2, a.2 / 2), (a.1 % 2, a.2 % 2)))
    · intro a ha
      obtain ⟨hac, has⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha₁, ha₂, hb⟩ := (mem_CrossBox _ _).mp hac
      change ((a.1 / 2, a.2 / 2), (a.1 % 2, a.2 % 2)) ∈
        ((CrossBox N).filter (NimApprox F n)).product
          ((Finset.range 2).product (Finset.range 2))
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_filter.mpr ⟨(mem_CrossBox _ _).mpr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
        (NimApprox_cross_double F hn hN ha₁ hb).mp has⟩, ?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
        Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    · intro a ha b hb he
      have h₁ := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) he
      have h₂ := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) he
      have h₃ := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) he
      have h₄ := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) he
      simp only at h₁ h₂ h₃ h₄
      ext <;> omega
    · intro b hb
      obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb
      obtain ⟨hbc, hbs⟩ := Finset.mem_filter.mp hb₁
      obtain ⟨h₁, h₂, h₃⟩ := (mem_CrossBox _ _).mp hbc
      obtain ⟨he₁, he₂⟩ := Finset.mem_product.mp hb₂
      have he₁' := Finset.mem_range.mp he₁
      have he₂' := Finset.mem_range.mp he₂
      refine ⟨DoublePair b.1 b.2, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        have hd₁ : 2 * N ≤ (DoublePair b.1 b.2).1 := by dsimp [DoublePair]; omega
        have hd₂ : (DoublePair b.1 b.2).1 < 2 * (2 * N) := by dsimp [DoublePair]; omega
        have hd₃ : (DoublePair b.1 b.2).2 < 2 * N := by dsimp [DoublePair]; omega
        refine ⟨(mem_CrossBox _ _).mpr ⟨hd₁, hd₂, hd₃⟩, ?_⟩
        rw [NimApprox_cross_double F hn hN hd₁ hd₃]
        have h₁' : (DoublePair b.1 b.2).1 / 2 = b.1.1 := by dsimp [DoublePair]; omega
        have h₂' : (DoublePair b.1 b.2).2 / 2 = b.1.2 := by dsimp [DoublePair]; omega
        simpa [h₁', h₂'] using hbs
      · ext <;> simp only [DoublePair] <;> omega
  dsimp [A, B] at heq
  simpa [CrossCount, Finset.card_product, Finset.card_range, Nat.mul_comm] using heq

private theorem CrossCount_scale (F : Finset (Sym ℕ 3)) {n N : ℕ}
    (hn : NimCutoff F < n) (hN : n ≤ N) (k : ℕ) :
    CrossCount (NimApprox F n) (N * 2 ^ k) = 4 ^ k * CrossCount (NimApprox F n) N := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hNk : n ≤ N * 2 ^ k := hN.trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [pow_succ, show N * (2 ^ k * 2) = 2 * (N * 2 ^ k) by ring,
      CrossCount_double F hn hNk, ih, pow_succ]
    ring

private theorem NimApprox_edge_free (F : Finset (Sym ℕ 3)) {c n : ℕ}
    (hc : NimCutoff F ≤ c) (hn : 2 * c + 2 ≤ n) (hodd : n % 2 = 1)
    (hwell : ∀ b, c < b → 0 < NimB F b b)
    {a b : ℕ} (hna : n ≤ a) (hab : NimApprox F n (a, b)) :
    a + 1 < 2 * b := by
  have hn' : NimCutoff F < n := by omega
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    have hcone := NimApprox_cone_large F hn' hab hna
    simp only [PairCone] at hcone
    by_contra! hbad
    have haeq : a + 1 = 2 * b := by omega
    by_cases hb : b < n
    · have h := NimApprox_base_no_edge F hc hn hwell hna hab hb
      omega
    · have hnb : n ≤ b := by omega
      have ht := (NimApprox_tail F n hnb).mp hab
      have hhalf : a / 2 = b - 1 := by omega
      rw [hhalf] at ht
      have hnear : NimApprox F n (b, b - 1) := by
        by_cases he : b = n
        · subst b
          have hnbig : NimCutoff F < n - 1 := by omega
          have hbal := Nim_diagonal_balance F hnbig
          have hR := NimR_diag_succ F (n - 1)
          have hn1 : n - 1 + 1 = n := by omega
          rw [hn1] at hR
          have hrpos : 0 < NimR F n (n - 1) := by omega
          rw [NimApprox_base F n (by omega)]
          exact ⟨by omega, Or.inr ⟨le_rfl, by omega⟩⟩
        · have hbn : n ≤ b - 1 := by omega
          rw [NimApprox_tail F n hbn]
          refine ⟨by omega, by omega, ?_⟩
          intro hinner
          have hin : n ≤ b - 1 := hbn
          have hbound := ih (b - 1) (by omega) hin hinner
          omega
      exact ht.2.2 hnear

private theorem NimApprox_wedge (F : Finset (Sym ℕ 3)) {c n : ℕ}
    (hc : NimCutoff F ≤ c) (hn : 2 * c + 2 ≤ n) (hodd : n % 2 = 1)
    (hwell : ∀ b, c < b → 0 < NimB F b b)
    {a b : ℕ} (hab : NimApprox F n (a, b)) :
    (a : ℤ) ≤ (2 * n + 2 : ℤ) * (max 0 (PairE (a, b)) + 1) := by
  have hn' : NimCutoff F < n := by omega
  have hnpos : 0 < n := by omega
  have hstrong : ∀ a b, n ≤ a → NimApprox F n (a, b) →
      (a + 1 : ℤ) ≤ (2 * n + 2 : ℤ) * (PairE (a, b) - 1) := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro b hna hab
      have hedge := NimApprox_edge_free F hc hn hodd hwell hna hab
      have hcone := NimApprox_cone_large F hn' hab hna
      simp only [PairCone] at hcone
      have hE : 2 ≤ PairE (a, b) := by simp only [PairE]; omega
      by_cases ha : a < 2 * n
      · have hK : (0 : ℤ) ≤ 2 * n + 2 := by omega
        have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ PairE (a, b) - 1 by omega) hK
        omega
      · by_cases hb : b < 2 * (a / 2)
        · have hhalf := (NimApprox_half F hn' (by omega) hb).mp hab |>.2.2
          have hi := ih (a / 2) (by omega) (b / 2) (by omega) hhalf
          have he : 2 * (PairE (a / 2, b / 2) - 1) ≤ PairE (a, b) - 1 := by
            simp only [PairE]
            omega
          have hK : (0 : ℤ) ≤ 2 * n + 2 := by omega
          have hm := mul_le_mul_of_nonneg_left he hK
          have ha' : (a : ℤ) + 1 ≤ 2 * ((a / 2 : ℕ) : ℤ) + 2 := by omega
          nlinarith
        · have hEbig : (a : ℤ) - 2 ≤ PairE (a, b) := by simp only [PairE]; omega
          have hncast : (4 : ℤ) ≤ n := by unfold NimCutoff at hc; omega
          nlinarith
  by_cases ha : n ≤ a
  · have hh := hstrong a b ha hab
    have hmax : PairE (a, b) ≤ max 0 (PairE (a, b)) := le_max_right _ _
    have hm := mul_le_mul_of_nonneg_left hmax (show (0 : ℤ) ≤ 2 * n + 2 by omega)
    nlinarith
  · have hm := mul_nonneg (show (0 : ℤ) ≤ 2 * n + 2 by omega)
      (le_max_left 0 (PairE (a, b)))
    nlinarith

/-! ## The potential bound and convergence -/

private noncomputable def PairWeight (N : ℕ) (a : ℕ × ℕ) : ℝ :=
  if PairE a ≤ N then (N : ℝ) + (PairD a : ℝ) - (PairE a : ℝ) + 2 else 0

open Classical in
private noncomputable def WeightedConfig (s : ℕ × ℕ → Prop) (N : ℕ) (a : ℕ × ℕ) : ℝ :=
  if s a then PairWeight N a else 0

private noncomputable def ConfigPotential (s : ℕ × ℕ → Prop) (N : ℕ) : ℝ :=
  ∑' a, WeightedConfig s N a

private theorem PairWeight_nonneg {N : ℕ} {a : ℕ × ℕ} (ha : a.2 < a.1) :
    0 ≤ PairWeight N a := by
  unfold PairWeight
  split_ifs with h
  · have h' : (PairE a : ℝ) ≤ N := by exact_mod_cast h
    have hD : (0 : ℝ) < PairD a := by
      have : (0 : ℤ) < PairD a := by simp only [PairD]; omega
      exact_mod_cast this
    linarith
  · exact le_rfl

private theorem WeightedConfig_nonneg (s : ℕ × ℕ → Prop) (N : ℕ)
    (hs : ∀ a, s a → a.2 < a.1) (a : ℕ × ℕ) : 0 ≤ WeightedConfig s N a := by
  unfold WeightedConfig
  split_ifs with h
  · exact PairWeight_nonneg (hs a h)
  · exact le_rfl

private theorem PairWeight_mono {N : ℕ} {a b : ℕ × ℕ}
    (ha : a.2 < a.1) (_hb : b.2 < b.1)
    (hD : PairD b ≤ PairD a) (hE : PairE a ≤ PairE b) :
    PairWeight N b ≤ PairWeight N a := by
  have hD' : (PairD b : ℝ) ≤ PairD a := by exact_mod_cast hD
  have hE' : (PairE a : ℝ) ≤ PairE b := by exact_mod_cast hE
  unfold PairWeight
  split_ifs with h₁ h₂ h₂
  · linarith
  · exact False.elim (h₂ (hE.trans h₁))
  · have hh := PairWeight_nonneg (N := N) ha
    simpa [PairWeight, h₂] using hh
  · exact le_rfl

private theorem WeightedConfig_transport {s t : ℕ × ℕ → Prop} {N : ℕ}
    (hs : ∀ a, s a → a.2 < a.1) (ht : ∀ a, t a → a.2 < a.1)
    (e : (ℕ × ℕ) ≃ (ℕ × ℕ))
    (he : ∀ a, s a ↔ t (e a))
    (hdir : ∀ a, s a → PairD (e a) ≤ PairD a ∧ PairE a ≤ PairE (e a)) (a : ℕ × ℕ) :
    WeightedConfig t N (e a) ≤ WeightedConfig s N a := by
  by_cases ha : s a
  · have hb := (he a).mp ha
    simpa [WeightedConfig, ha, hb] using
      PairWeight_mono (N := N) (hs a ha) (ht (e a) hb) (hdir a ha).1 (hdir a ha).2
  · have hb : ¬ t (e a) := fun h => ha ((he a).mpr h)
    simp [WeightedConfig, ha, hb]

private theorem potential_transport {s t : ℕ × ℕ → Prop} {N : ℕ}
    (hs : ∀ a, s a → a.2 < a.1) (ht : ∀ a, t a → a.2 < a.1)
    (he : DirectedEquiv s t) (hsum : Summable (WeightedConfig s N)) :
    Summable (WeightedConfig t N) ∧ ConfigPotential t N ≤ ConfigPotential s N := by
  obtain ⟨e, he, hd⟩ := he
  have hmono := WeightedConfig_transport hs ht e he hd (N := N)
  have hsum' : Summable (fun a => WeightedConfig t N (e a)) :=
    Summable.of_nonneg_of_le (fun a => WeightedConfig_nonneg t N ht (e a)) hmono hsum
  have hsumt : Summable (WeightedConfig t N) := (e.summable_iff).mp hsum'
  refine ⟨hsumt, ?_⟩
  have h : (∑' a, WeightedConfig t N (e a)) ≤ ∑' a, WeightedConfig s N a :=
    Summable.tsum_le_tsum hmono hsum' hsum
  rw [e.tsum_eq (WeightedConfig t N)] at h
  exact h

private theorem potential_nonneg (s : ℕ × ℕ → Prop) (N : ℕ)
    (hs : ∀ a, s a → a.2 < a.1) : 0 ≤ ConfigPotential s N :=
  tsum_nonneg (WeightedConfig_nonneg s N hs)

private theorem NimApprox_potential_bounded (F : Finset (Sym ℕ 3)) {c n : ℕ}
    (hc : NimCutoff F ≤ c) (hn : 2 * c + 2 ≤ n) (hodd : n % 2 = 1)
    (hwell : ∀ b, c < b → 0 < NimB F b b) (N : ℕ) :
    Summable (WeightedConfig (NimApprox F n) N) ∧
    ConfigPotential (NimApprox F n) N ≤ (8 * (2 * n + 3) ^ 3 : ℝ) * (N + 1) ^ 3 := by
  let L := (2 * n + 3) * (N + 1)
  let box := (Finset.range L).product (Finset.range L)
  have hout : ∀ a, a ∉ box → WeightedConfig (NimApprox F n) N a = 0 := by
    intro a ha
    by_cases hs : NimApprox F n a
    · by_cases hE : PairE a ≤ N
      · have hw := NimApprox_wedge F hc hn hodd hwell hs
        change (a.1 : ℤ) ≤ (2 * n + 2 : ℤ) * (max 0 (PairE a) + 1) at hw
        have hmax : max 0 (PairE a) ≤ (N : ℤ) := max_le (by positivity) hE
        have hm := mul_le_mul_of_nonneg_left (add_le_add_right hmax 1)
          (show (0 : ℤ) ≤ 2 * n + 2 by omega)
        have hlt : a.1 < L := by
          have hcast : (L : ℤ) = (2 * n + 3) * (N + 1) := by norm_cast
          have hlt' : (a.1 : ℤ) < L := by nlinarith
          exact_mod_cast hlt'
        have horder := NimApprox_order F n hs
        exact False.elim (ha (Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hlt, Finset.mem_range.mpr (lt_trans horder hlt)⟩))
      · simp [WeightedConfig, hs, PairWeight, hE]
    · simp [WeightedConfig, hs]
  have hfin : Function.HasFiniteSupport (WeightedConfig (NimApprox F n) N) := by
    apply (box.finite_toSet).subset
    intro a ha
    by_contra hnot
    exact ha (hout a hnot)
  refine ⟨summable_of_hasFiniteSupport hfin, ?_⟩
  unfold ConfigPotential
  rw [tsum_eq_sum hout]
  have hweight : ∀ a ∈ box, WeightedConfig (NimApprox F n) N a ≤ (4 * L : ℝ) := by
    intro a ha
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    have ha₁' := Finset.mem_range.mp ha₁
    have ha₂' := Finset.mem_range.mp ha₂
    have hNL : N + 1 ≤ L := by dsimp [L]; nlinarith
    unfold WeightedConfig PairWeight
    split_ifs with hs hE
    · simp only [PairD, PairE, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat]
      have hx : (a.1 : ℝ) < L := by exact_mod_cast ha₁'
      have hy : (0 : ℝ) ≤ a.2 := by positivity
      have hN : (N : ℝ) + 1 ≤ L := by exact_mod_cast hNL
      linarith
    · positivity
    · positivity
  have hsum := Finset.sum_le_sum hweight
  have hcard : box.card = L ^ 2 := by simp [box, Finset.card_product, pow_two]
  have hsum' : (∑ a ∈ box, (4 * L : ℝ)) = 4 * (L : ℝ) ^ 3 := by
    simp [hcard]
    ring
  rw [hsum'] at hsum
  have hL : (L : ℝ) = (2 * n + 3) * (N + 1) := by simp [L]
  rw [hL] at hsum
  nlinarith [sq_nonneg ((2 * n + 3 : ℝ) * (N + 1))]

private theorem NimB_zero_iff (F : Finset (Sym ℕ 3)) (x y : ℕ) :
    NimB F x y = 0 ↔ ∀ b < y, ¬ NimS F x b := by
  simp only [NimB, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_range]

private theorem NimR_zero_iff (F : Finset (Sym ℕ 3)) {n y : ℕ} (_hy : y < n) :
    NimR F n y = 0 ↔ ∀ a, n ≤ a → ¬ NimS F a y := by
  classical
  rw [NimR, NimRSet, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h a hna hS
    obtain ⟨hay, z, hzy, hp⟩ := (NimS_iff F a y).mp hS
    have hq : NimCompletion F y z = a :=
      (NimLosing_unique F ((NimLosing_rotate F a y z).mp hp)
        (NimCompletion_spec F y z)).symm
    have hh := h (Finset.mem_range.mpr hzy)
    exact hh ⟨by simpa [hq] using hna, by simpa [hq] using hay⟩
  · intro h z hz ⟨hnz, hyz⟩
    exact h (NimCompletion F y z) hnz ((NimS_iff F _ _).mpr
      ⟨hyz, z, Finset.mem_range.mp hz,
        (NimLosing_rotate F _ y z).mpr (NimCompletion_spec F y z)⟩)

private theorem Nim_zero_barrier (F : Finset (Sym ℕ 3)) {n : ℕ}
    (hn : NimCutoff F < n) (hB : NimB F n n = 0) {a b : ℕ}
    (hna : n ≤ a) (hbn : b < n) : ¬ NimS F a b := by
  have hS := (NimB_zero_iff F n n).mp hB b hbn
  have hB' : NimB F n b = 0 := (NimB_zero_iff F n b).mpr
    (fun y hy => (NimB_zero_iff F n n).mp hB y (lt_trans hy hbn))
  have hR : NimR F n b = 0 := by
    have h := Nim_hole_balance F hn hbn hS
    omega
  exact (NimR_zero_iff F hbn).mp hR a hna

private theorem Nim_zero_halving (F : Finset (Sym ℕ 3)) {M : ℕ}
    (hM : 2 * NimCutoff F + 6 < M) (hzero : NimB F M M = 0) :
    M % 2 = 0 ∧ NimB F (M / 2) (M / 2) = 0 := by
  classical
  have hMm : NimCutoff F < M - 1 := by omega
  have hM' : NimCutoff F < M := by omega
  have hR0 : NimR F M (M - 1) = 0 := (NimR_zero_iff F (by omega)).mpr
    (fun a ha => Nim_zero_barrier F hM' hzero ha (by omega))
  have hR' := NimR_diag_succ F (M - 1)
  have hMs : M - 1 + 1 = M := by omega
  rw [hMs, hR0] at hR'
  have hbal := Nim_diagonal_balance F hMm
  have heven : M % 2 = 0 := by omega
  have hBcard : NimB F (M - 1) (M - 1) = M / 2 - 1 := by omega
  let A := (Finset.range (M - 1)).filter (NimS F (M - 1))
  let B := Finset.Ico (M / 2) (M - 1)
  have hAB : A ⊆ B := by
    intro b hb
    obtain ⟨hb, hs⟩ := Finset.mem_filter.mp hb
    have hsupp := NimS_support F hMm hs
    exact Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp hb⟩
  have hcard : B.card ≤ A.card := by
    change B.card ≤ NimB F (M - 1) (M - 1)
    rw [hBcard]
    simp only [B, Nat.card_Ico]
    omega
  have heq := Finset.eq_of_subset_of_card_le hAB hcard
  have hmem : M / 2 ∈ A := by
    rw [heq]
    exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hs := (Finset.mem_filter.mp hmem).2
  obtain ⟨_, z, hz, hp⟩ := (NimS_iff F _ _).mp hs
  have hq : NimCompletion F (M / 2) z = M - 1 :=
    (NimLosing_unique F ((NimLosing_rotate F _ _ _).mp hp)
      (NimCompletion_spec F _ _)).symm
  have hmemR : z ∈ NimRSet F (M - 1) (M / 2) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr hz, by rw [hq]; constructor <;> omega⟩
  have hrpos : 0 < NimR F (M - 1) (M / 2) := Finset.card_pos.mpr ⟨z, hmemR⟩
  refine ⟨heven, NimR_edge_forces_zero F (by omega) (by omega) (by omega) ?_⟩
  omega

private theorem NimR_barrier_bound (F : Finset (Sym ℕ 3)) {M x : ℕ}
    (hM : NimCutoff F < M) (hzero : NimB F M M = 0) (hx : x < M) :
    NimR F x x ≤ M - x - 1 := by
  classical
  have hmap : ∀ z ∈ NimRSet F x x, NimCompletion F x z ∈ Finset.Ico (x + 1) M := by
    intro z hz
    obtain ⟨hz, _, hxz⟩ := Finset.mem_filter.mp hz
    have hS : NimS F (NimCompletion F x z) x :=
      (NimS_iff F _ _).mpr ⟨hxz, z, Finset.mem_range.mp hz,
        (NimLosing_rotate F _ x z).mpr (NimCompletion_spec F x z)⟩
    have hq : NimCompletion F x z < M := by
      by_contra! h
      exact Nim_zero_barrier F hM hzero h hx hS
    exact Finset.mem_Ico.mpr ⟨by omega, hq⟩
  have h := Finset.card_le_card_of_injOn (NimCompletion F x) hmap
    (NimCompletion_involutive F x).injective.injOn
  simpa [NimR, Nat.card_Ico, Nat.sub_sub] using h

private theorem NimB_barrier_bound (F : Finset (Sym ℕ 3)) {m x : ℕ}
    (hm : NimCutoff F < m) (hzero : NimB F m m = 0) (hx : m ≤ x) :
    NimB F x x ≤ x - m := by
  classical
  have hsub : (Finset.range x).filter (NimS F x) ⊆ Finset.Ico m x := by
    intro b hb
    obtain ⟨hbx, hS⟩ := Finset.mem_filter.mp hb
    have hmb : m ≤ b := by
      by_contra! h
      exact Nim_zero_barrier F hm hzero hx h hS
    exact Finset.mem_Ico.mpr ⟨hmb, Finset.mem_range.mp hbx⟩
  have h := Finset.card_le_card hsub
  simpa [NimB, Nat.card_Ico] using h

private theorem Nim_block_saturated (F : Finset (Sym ℕ 3)) {m x : ℕ}
    (hm : NimCutoff F < m) (hzero : NimB F m m = 0)
    (hzero2 : NimB F (2 * m) (2 * m) = 0) (hmx : m ≤ x) (hxm : x < 2 * m) :
    ∀ y < x, NimS F x y ↔ m ≤ y := by
  classical
  have hB := NimB_barrier_bound F hm hzero hmx
  have hR := NimR_barrier_bound F (by omega) hzero2 hxm
  have hbal := Nim_diagonal_balance F (lt_of_lt_of_le hm hmx)
  have hBeq : NimB F x x = x - m := by omega
  let A := (Finset.range x).filter (NimS F x)
  have hsub : A ⊆ Finset.Ico m x := by
    intro y hy
    obtain ⟨hyx, hS⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_Ico.mpr ⟨by
      by_contra! h
      exact Nim_zero_barrier F hm hzero hmx h hS, Finset.mem_range.mp hyx⟩
  have heq : A = Finset.Ico m x := Finset.eq_of_subset_of_card_le hsub (by
    change (Finset.Ico m x).card ≤ NimB F x x
    rw [hBeq, Nat.card_Ico])
  intro y hy
  have hmem : y ∈ A ↔ y ∈ Finset.Ico m x := by rw [heq]
  simpa [A, hy] using hmem

private theorem Nim_nonwell_no_holes (F : Finset (Sym ℕ 3))
    (hzero : ∀ c, ∃ M, c < M ∧ NimB F M M = 0) {x y : ℕ}
    (hx : 2 * NimCutoff F + 6 < x) (hy : y < x) :
    NimS F x y ∨ NimB F x y = 0 := by
  classical
  have hex : ∃ M, x < M ∧ NimB F M M = 0 := hzero x
  let M := Nat.find hex
  have hM := Nat.find_spec hex
  change x < M ∧ NimB F M M = 0 at hM
  have hhalf := Nim_zero_halving F (lt_trans hx hM.1) hM.2
  have hm : NimCutoff F < M / 2 := by omega
  have hmx : M / 2 ≤ x := by
    by_contra! h
    have hmin := Nat.find_min' hex ⟨h, hhalf.2⟩
    change M ≤ M / 2 at hmin
    omega
  have heq : 2 * (M / 2) = M := by omega
  have hblock := Nim_block_saturated F hm hhalf.2 (by simpa [heq] using hM.2) hmx
    (by omega)
  by_cases hmy : M / 2 ≤ y
  · exact Or.inl ((hblock y hy).mpr hmy)
  · right
    apply (NimB_zero_iff F x y).mpr
    intro b hb hs
    have hmb := (hblock b (lt_trans hb hy)).mp hs
    omega

private theorem Nim_nonwell_approx_stable (F : Finset (Sym ℕ 3))
    (hzero : ∀ c, ∃ M, c < M ∧ NimB F M M = 0) {n m : ℕ}
    (hn : 2 * NimCutoff F + 6 < n) (hnm : n ≤ m) : NimApprox F n = NimApprox F m := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have hm : NimCutoff F < m := by omega
    have hrow : PackedConfig F m 0 = PackedConfig F m m := by
      have hall : ∀ t ≤ m, PackedConfig F m 0 = PackedConfig F m t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t iht =>
          have he := PackedSeed_fixed_step F (t := t) hm (by omega)
            (Nim_nonwell_no_holes F (x := m) (y := t) hzero (by omega) (by omega))
          calc
            PackedConfig F m 0 = PackedConfig F m t := iht (by omega)
            _ = PackedConfig F m (t + 1) := by unfold PackedConfig; rw [he]
      exact hall m le_rfl
    rw [PackedConfig_end F hm] at hrow
    calc
      NimApprox F n = NimApprox F m := ih
      _ = NimApprox F (m + 1) := by unfold NimApprox; rw [hrow]

private theorem PairWeight_exit_loss {N d : ℕ} {a b : ℕ × ℕ}
    (ha : a ∈ CrossBox N) (hac : PairCone a) (_hb : b.2 < b.1)
    (hD : PairD b ≤ PairD a) (hE : PairE a ≤ PairE b)
    (hx : N + d ≤ a.1) (hy : a.2 + d < N) (hout : b ∉ CrossBox N) :
    (d : ℝ) / 2 ≤ PairWeight N a - PairWeight N b := by
  obtain ⟨ha₁, ha₂, ha₃⟩ := (mem_CrossBox N a).mp ha
  have heA : PairE a ≤ N := by simp only [PairE]; omega
  have hEpos : 0 < PairE a := by simp only [PairE, PairCone] at *; omega
  have heBpos : 0 < PairE b := lt_of_lt_of_le hEpos hE
  have hmove : b.1 < N ∨ N ≤ b.2 := by
    by_contra! hn
    apply hout
    apply (mem_CrossBox N b).mpr
    refine ⟨hn.1, ?_, hn.2⟩
    simp only [PairE] at heBpos
    omega
  have hD' : (PairD b : ℝ) ≤ PairD a := by exact_mod_cast hD
  have hE' : (PairE a : ℝ) ≤ PairE b := by exact_mod_cast hE
  have hx' : (N : ℝ) + d ≤ a.1 := by exact_mod_cast hx
  have hy' : (a.2 : ℝ) + d < N := by exact_mod_cast hy
  simp only [PairD, PairE, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at hD' hE'
  unfold PairWeight
  rw [ite_eq_left heA]
  split_ifs with heB
  · simp only [PairD, PairE, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    rcases hmove with hmove | hmove
    · have hmove' : (b.1 : ℝ) < N := by exact_mod_cast hmove
      linarith
    · have hmove' : (N : ℝ) ≤ b.2 := by exact_mod_cast hmove
      linarith
  · simp only [PairD, PairE, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    linarith [show (0 : ℝ) ≤ d by positivity]

open Classical in
private theorem CrossCount_exit_card {s t : ℕ × ℕ → Prop} (N d : ℕ)
    (e : (ℕ × ℕ) ≃ (ℕ × ℕ)) (he : ∀ a, s a ↔ t (e a)) :
    let G := ((CrossBox N).filter s).filter
      (fun a => e a ∉ CrossBox N ∧ N + d ≤ a.1 ∧ a.2 + d < N)
    (CrossCount s N : ℝ) - CrossCount t N - 2 * d * N ≤ (G.card : ℝ) := by
  classical
  dsimp only
  let A := (CrossBox N).filter s
  let G := A.filter (fun a => e a ∉ CrossBox N ∧ N + d ≤ a.1 ∧ a.2 + d < N)
  let H := A.filter (fun a => e a ∈ CrossBox N)
  let V := (Finset.Ico N (N + d)).product (Finset.range N)
  let W := (Finset.Ico N (2 * N)).product (Finset.Ico (N - d) N)
  have hH : H.card ≤ CrossCount t N := by
    refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
    intro a ha
    obtain ⟨ha, hec⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hec, (he a).mp (Finset.mem_filter.mp ha).2⟩
  have hV : V.card = d * N := by simp [V, Finset.card_product]
  have hW : W.card ≤ d * N := by
    simp only [W, Finset.product_eq_sprod, Finset.card_product, Nat.card_Ico]
    have h₁ : 2 * N - N = N := by omega
    rw [h₁, Nat.mul_comm]
    exact Nat.mul_le_mul_right N (by omega)
  have hcover : A ⊆ ((G ∪ H) ∪ V) ∪ W := by
    intro a ha
    have hac := (Finset.mem_filter.mp ha).1
    obtain ⟨h₁, h₂, h₃⟩ := (mem_CrossBox N a).mp hac
    by_cases hE : e a ∈ CrossBox N
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hE⟩)))
    · by_cases hx : N + d ≤ a.1
      · by_cases hy : a.2 + d < N
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hE, hx, hy⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_Ico.mpr ⟨h₁, h₂⟩, Finset.mem_Ico.mpr ⟨by omega, h₃⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h₁, by omega⟩,
            Finset.mem_range.mpr h₃⟩))
  have hcard := Finset.card_le_card hcover
  have h₁ := Finset.card_union_le ((G ∪ H) ∪ V) W
  have h₂ := Finset.card_union_le (G ∪ H) V
  have h₃ := Finset.card_union_le G H
  have hnat : CrossCount s N ≤ G.card + CrossCount t N + 2 * d * N := by
    change A.card ≤ _
    have heq : 2 * d * N = d * N + d * N := by ring
    omega
  have hr : (CrossCount s N : ℝ) ≤ G.card + CrossCount t N + 2 * d * N := by
    exact_mod_cast hnat
  linarith

private theorem potential_drop {s t : ℕ × ℕ → Prop} (N d : ℕ)
    (hs : ∀ a, s a → a.2 < a.1) (ht : ∀ a, t a → a.2 < a.1)
    (hcone : ∀ a, a ∈ CrossBox N → s a → PairCone a)
    (htrans : DirectedEquiv s t) (hsum : Summable (WeightedConfig s N)) :
    (d : ℝ) / 2 * ((CrossCount s N : ℝ) - CrossCount t N - 2 * d * N) ≤
      ConfigPotential s N - ConfigPotential t N := by
  classical
  obtain ⟨e, he, hd⟩ := htrans
  have hm := WeightedConfig_transport hs ht e he hd (N := N)
  have hsum' : Summable (fun a => WeightedConfig t N (e a)) :=
    Summable.of_nonneg_of_le (fun a => WeightedConfig_nonneg t N ht (e a)) hm hsum
  let G := ((CrossBox N).filter s).filter
    (fun a => e a ∉ CrossBox N ∧ N + d ≤ a.1 ∧ a.2 + d < N)
  have hloss : ∀ a ∈ G, (d : ℝ) / 2 ≤ WeightedConfig s N a - WeightedConfig t N (e a) := by
    intro a ha
    obtain ⟨ha, hout, hx, hy⟩ := Finset.mem_filter.mp ha
    obtain ⟨hac, has⟩ := Finset.mem_filter.mp ha
    have hbt := (he a).mp has
    have h := PairWeight_exit_loss hac (hcone a hac has) (ht (e a) hbt)
      (hd a has).1 (hd a has).2 hx hy hout
    simpa [WeightedConfig, has, hbt] using h
  have hsumloss := Finset.sum_le_sum hloss
  have htsum := (hsum.sub hsum').sum_le_tsum G (fun a _ => sub_nonneg.mpr (hm a))
  have hcard := CrossCount_exit_card N d e he
  change (CrossCount s N : ℝ) - CrossCount t N - 2 * d * N ≤ G.card at hcard
  have hmul := mul_le_mul_of_nonneg_left hcard (show (0 : ℝ) ≤ d / 2 by positivity)
  rw [hsum.tsum_sub hsum', e.tsum_eq (WeightedConfig t N)] at htsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsumloss
  change _ ≤ ConfigPotential s N - ConfigPotential t N at htsum
  nlinarith

private theorem convergence_from_decreasing_budgets (u : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (B C : ℝ) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ B)
    (hgn : ∀ i k, i ≤ k → 0 ≤ g i k)
    (hgC : ∀ k, g 0 k ≤ C)
    (hgmono : ∀ i j k, i ≤ j → j ≤ k → g j k ≤ g i k)
    (hdrop : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ,
      ∀ i j k, i ≤ j → j ≤ k → K ≤ k → ε ≤ u i - u j → g j k + δ ≤ g i k) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
  refine tendsto_of_no_upcrossings (s := Set.univ) dense_univ ?_ ?_ ?_
  · intro q _ r _ hqr hf
    obtain ⟨δ, hδ, K, hdrop'⟩ := hdrop (r - q) (sub_pos.mpr hqr)
    have hchain : ∀ J : ℕ, ∃ m : ℕ,
        ∀ k, m ≤ k → K ≤ k → g m k + J * δ ≤ g 0 k := by
      intro J
      induction J with
      | zero => exact ⟨0, fun _ _ _ => by simp⟩
      | succ J ih =>
        obtain ⟨m, hm⟩ := ih
        obtain ⟨i, hmi, hui⟩ := frequently_atTop.mp hf.2 m
        obtain ⟨j, hij, huj⟩ := frequently_atTop.mp hf.1 i
        refine ⟨j, ?_⟩
        intro k hjk hK
        have hm' := hm k (hmi.trans (hij.trans hjk)) hK
        have him := hgmono m i k hmi (hij.trans hjk)
        have hd := hdrop' i j k hij hjk hK (by linarith)
        push_cast
        linarith
    obtain ⟨J, hJ⟩ := exists_nat_gt (C / δ)
    obtain ⟨m, hm⟩ := hchain J
    have hbud := hm (max m K) (le_max_left _ _) (le_max_right _ _)
    have hnon := hgn m (max m K) (le_max_left _ _)
    have hC' := hgC (max m K)
    have hlarge : C < J * δ := (div_lt_iff₀ hδ).mp hJ
    linarith
  · exact isBoundedUnder_of_eventually_le (Eventually.of_forall (fun k => (hu k).2))
  · exact isBoundedUnder_of_eventually_le (α := OrderDual ℝ)
      (Eventually.of_forall (fun k => (hu k).1))

private theorem CrossCount_le_square (s : ℕ × ℕ → Prop) (N : ℕ) : CrossCount s N ≤ N ^ 2 := by
  classical
  have h := Finset.card_filter_le (CrossBox N) s
  have hc : (CrossBox N).card = N ^ 2 := by
    simp only [CrossBox, Finset.product_eq_sprod, Finset.card_product,
      Finset.card_range, Nat.card_Ico]
    rw [show 2 * N - N = N by omega, pow_two]
  exact h.trans_eq hc

private theorem dyadic_mono (b : ℕ) : Monotone (fun k : ℕ => b * 2 ^ k) := by
  intro i j hij
  exact Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega) hij)

private theorem dyadic_pos {b : ℕ} (hb : 0 < b) (k : ℕ) : 0 < b * 2 ^ k := by positivity

private theorem dyadic_factor (b i k : ℕ) (hik : i ≤ k) :
    b * 2 ^ k = (b * 2 ^ i) * 2 ^ (k - i) := by
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hik]

private theorem CrossCount_ratio_scale (F : Finset (Sym ℕ 3)) {n : ℕ}
    (hn : NimCutoff F < n) (k : ℕ) :
    (CrossCount (NimApprox F n) (n * 2 ^ k) : ℝ) /
      ((n * 2 ^ k : ℕ) : ℝ) ^ 2 = (CrossCount (NimApprox F n) n : ℝ) / (n : ℝ) ^ 2 := by
  rw [CrossCount_scale F hn le_rfl]
  push_cast
  have hpow : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hpow]
  have hnpos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h20 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

private theorem drop_with_density_gap {s t : ℕ × ℕ → Prop} (N : ℕ) (hN : 0 < N)
    (hs : ∀ a, s a → a.2 < a.1) (ht : ∀ a, t a → a.2 < a.1)
    (hcone : ∀ a, a ∈ CrossBox N → s a → PairCone a)
    (htrans : DirectedEquiv s t) (hsum : Summable (WeightedConfig s N))
    (ε : ℝ) (hε : 0 < ε) (hlarge : 16 / ε ≤ (N : ℝ))
    (hgap : ε ≤ (CrossCount s N : ℝ) / (N : ℝ) ^ 2 -
      (CrossCount t N : ℝ) / (N : ℝ) ^ 2) :
    ConfigPotential t N / (N : ℝ)^3 + ε^2 / 128 ≤ ConfigPotential s N / (N : ℝ)^3 := by
  let d := Nat.floor (ε * N / 8)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd₁ : (d : ℝ) ≤ ε * N / 8 := Nat.floor_le (by positivity)
  have hd₂ : ε * N / 8 < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlarge' : 16 ≤ ε * N := by
    have := (div_le_iff₀ hε).mp hlarge
    nlinarith
  have hdlo : ε * N / 16 ≤ (d : ℝ) := by linarith
  have hgap' : ε * (N : ℝ) ^ 2 ≤ (CrossCount s N : ℝ) - CrossCount t N := by
    rw [← sub_div] at hgap
    exact (le_div_iff₀ (sq_pos_of_pos hN')).mp hgap
  have hboundary : 2 * (d : ℝ) * N ≤ ε * (N : ℝ) ^ 2 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hd₁ hN'.le]
  have hcount : ε * (N : ℝ) ^ 2 / 2 ≤
      (CrossCount s N : ℝ) - CrossCount t N - 2 * d * N := by nlinarith
  have hpos : 0 ≤ (CrossCount s N : ℝ) - CrossCount t N - 2 * d * N :=
    le_trans (by positivity) hcount
  have hmul₁ := mul_le_mul_of_nonneg_right (show ε * N / 32 ≤ (d : ℝ) / 2 by linarith) hpos
  have hmul₂ := mul_le_mul_of_nonneg_left hcount (show (0 : ℝ) ≤ ε * N / 32 by positivity)
  have hdrop := potential_drop N d hs ht hcone htrans hsum
  have htotal : ε^2 / 128 * (N : ℝ)^3 ≤ ConfigPotential s N - ConfigPotential t N := by
    have hnn : (0 : ℝ) ≤ ε^2 * (N : ℝ)^3 := by positivity
    nlinarith
  have hquot := (le_div_iff₀ (pow_pos hN' 3)).mpr htotal
  rw [sub_div] at hquot
  linarith

private theorem NimApprox_well_converges_from (F : Finset (Sym ℕ 3)) {c b : ℕ}
    (hc : NimCutoff F ≤ c) (hb : 2 * c + 3 ≤ b)
    (hwell : ∀ y, c < y → 0 < NimB F y y) :
    ∃ L : ℝ, Tendsto (fun k : ℕ =>
      (CrossCount (NimApprox F (b * 2 ^ k)) (b * 2 ^ k) : ℝ) /
        ((b * 2 ^ k : ℕ) : ℝ) ^ 2) atTop (𝓝 L) := by
  let t (k : ℕ) := b * 2 ^ k
  let u (k : ℕ) : ℝ := (CrossCount (NimApprox F (t k)) (t k) : ℝ) / (t k : ℝ) ^ 2
  let g (i k : ℕ) : ℝ := ConfigPotential (NimApprox F (t i)) (t k) / (t k : ℝ)^3
  let n := 2 * c + 3
  have hn : NimCutoff F < n := by dsimp [n]; omega
  have hbn : n ≤ b := hb
  have hbase (N : ℕ) := NimApprox_potential_bounded F hc (n := n) (by dsimp [n]; omega)
    (by dsimp [n]; omega) hwell N
  have htpos (k : ℕ) : 0 < t k := dyadic_pos (by omega) k
  have htmono : Monotone t := dyadic_mono b
  have hnt (k : ℕ) : n ≤ t k := hbn.trans (by simpa [t] using htmono (Nat.zero_le k))
  have hcut (k : ℕ) : NimCutoff F < t k := lt_of_lt_of_le hn (hnt k)
  have hsum (i N : ℕ) : Summable (WeightedConfig (NimApprox F (t i)) N) :=
    (potential_transport (fun a ha => NimApprox_order F n ha)
      (fun a ha => NimApprox_order F (t i) ha)
      (NimApprox_directed F hn (hnt i)) (hbase N).1).1
  have hbudget (N : ℕ) : ConfigPotential (NimApprox F b) N ≤
      (8 * (2 * n + 3)^3 : ℝ) * (N + 1)^3 :=
    (potential_transport (fun a ha => NimApprox_order F n ha)
      (fun a ha => NimApprox_order F b ha) (NimApprox_directed F hn hbn) (hbase N).1).2.trans
      (hbase N).2
  refine convergence_from_decreasing_budgets u g 1 (64 * (2 * n + 3)^3) ?_ ?_ ?_ ?_ ?_
  · intro k
    have htk := htpos k
    have hcount := CrossCount_le_square (NimApprox F (t k)) (t k)
    have hcount' : (CrossCount (NimApprox F (t k)) (t k) : ℝ) ≤ (t k : ℝ) ^ 2 := by
      exact_mod_cast hcount
    exact ⟨by dsimp [u]; positivity, (div_le_one (by positivity)).mpr hcount'⟩
  · intro i k hik
    exact div_nonneg (potential_nonneg _ _ (fun a ha => NimApprox_order F (t i) ha))
      (by positivity)
  · intro k
    have hb' := hbudget (t k)
    have ht1 : (1 : ℝ) ≤ t k := by exact_mod_cast htpos k
    have hp : ((t k : ℝ) + 1)^3 ≤ 8 * (t k : ℝ)^3 := by nlinarith [sq_nonneg ((t k : ℝ) - 1)]
    have hmul := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 8 * (2 * n + 3)^3 by positivity)
    dsimp [g, t] at *
    simp only [mul_one]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  · intro i j k hij hjk
    have hpot := (potential_transport (fun a ha => NimApprox_order F (t i) ha)
      (fun a ha => NimApprox_order F (t j) ha)
      (NimApprox_directed F (hcut i) (htmono hij)) (hsum i (t k))).2
    exact div_le_div_of_nonneg_right hpot (by positivity)
  · intro ε hε
    refine ⟨ε^2 / 128, by positivity, ?_⟩
    have htlim : Tendsto (fun k => (t k : ℝ)) atTop atTop := by
      have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
      simpa [t] using hpow.const_mul_atTop (show (0 : ℝ) < b by exact_mod_cast (show 0 < b by omega))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htlim.eventually (eventually_ge_atTop (16 / ε)))
    refine ⟨K, ?_⟩
    intro i j k hij hjk hk hgap
    have hi : i ≤ k := hij.trans hjk
    have hratio (i : ℕ) (hi : i ≤ k) :
        (CrossCount (NimApprox F (t i)) (t k) : ℝ) / (t k : ℝ) ^ 2 = u i := by
      have he := dyadic_factor b i k hi
      change t k = t i * 2 ^ (k - i) at he
      rw [he]
      exact CrossCount_ratio_scale F (hcut i) (k - i)
    have hgap' : ε ≤ (CrossCount (NimApprox F (t i)) (t k) : ℝ) / (t k : ℝ) ^ 2 -
        (CrossCount (NimApprox F (t j)) (t k) : ℝ) / (t k : ℝ) ^ 2 := by
      rwa [hratio i hi, hratio j hjk]
    exact drop_with_density_gap (t k) (htpos k)
      (fun a ha => NimApprox_order F (t i) ha) (fun a ha => NimApprox_order F (t j) ha)
      (fun a hac has => NimApprox_cone_large F (hcut i) has
        ((htmono hi).trans ((mem_CrossBox _ _).mp hac).1))
      (NimApprox_directed F (hcut i) (htmono hij)) (hsum i (t k)) ε hε (hK k hk) hgap'

private theorem exists_large_dyadic (b C : ℕ) (hb : 0 < b) : ∃ K, C < b * 2 ^ K := by
  have hg : ∀ k : ℕ, k < 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  exact ⟨C, (hg C).trans_le (Nat.le_mul_of_pos_left _ hb)⟩

private theorem NimApprox_converges (F : Finset (Sym ℕ 3)) (b : ℕ) (hb : 0 < b) :
    ∃ L : ℝ, Tendsto (fun k : ℕ =>
      (CrossCount (NimApprox F (b * 2 ^ k)) (b * 2 ^ k) : ℝ) /
        ((b * 2 ^ k : ℕ) : ℝ) ^ 2) atTop (𝓝 L) := by
  classical
  by_cases hw : ∃ c, ∀ y, c < y → 0 < NimB F y y
  · obtain ⟨c₀, hw⟩ := hw
    let c := max c₀ (NimCutoff F)
    have hc : NimCutoff F ≤ c := le_max_right _ _
    have hwell : ∀ y, c < y → 0 < NimB F y y := fun y hy => hw y (lt_of_le_of_lt (le_max_left _ _) hy)
    obtain ⟨K, hK⟩ := exists_large_dyadic b (2 * c + 3) hb
    obtain ⟨L, hL⟩ := NimApprox_well_converges_from F hc hK.le hwell
    refine ⟨L, (tendsto_add_atTop_iff_nat K).mp ?_⟩
    simpa only [pow_add, mul_assoc, Nat.add_comm] using hL
  · have hz : ∀ c, ∃ M, c < M ∧ NimB F M M = 0 := by
      push Not at hw
      intro c
      obtain ⟨M, hM, hzero⟩ := hw c
      exact ⟨M, hM, Nat.eq_zero_of_le_zero hzero⟩
    obtain ⟨K, hK⟩ := exists_large_dyadic b (2 * NimCutoff F + 6) hb
    let B := b * 2 ^ K
    have hB : 2 * NimCutoff F + 6 < B := hK
    refine ⟨(CrossCount (NimApprox F B) B : ℝ) / (B : ℝ) ^ 2,
      (tendsto_add_atTop_iff_nat K).mp ?_⟩
    have heq : (fun k : ℕ => (CrossCount (NimApprox F (b * 2 ^ (k + K)))
        (b * 2 ^ (k + K)) : ℝ) / ((b * 2 ^ (k + K) : ℕ) : ℝ) ^ 2) =
        (fun _ : ℕ => (CrossCount (NimApprox F B) B : ℝ) / (B : ℝ) ^ 2) := by
      funext k
      have hscale : b * 2 ^ (k + K) = B * 2 ^ k := by dsimp [B]; rw [Nat.add_comm k K, pow_add, mul_assoc]
      rw [hscale]
      have hle : B ≤ B * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
      rw [← Nim_nonwell_approx_stable F hz hB hle]
      exact CrossCount_ratio_scale F (by omega) k
    rw [heq]
    exact tendsto_const_nhds

/-! ## Labeled and unlabeled counts -/

private theorem card_product_filter_sum {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α × β → Prop) [DecidablePred P] :
    ((s.product t).filter P).card = ∑ b ∈ t, (s.filter (fun a => P (a, b))).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.product_eq_sprod,
    Finset.sum_product]
  exact Finset.sum_comm

private def PairBox (n : ℕ) : Finset (ℕ × ℕ) := (Finset.range n).product (Finset.range n)

private noncomputable def OutsidePairs (F : Finset (Sym ℕ 3)) (n : ℕ) : Finset (ℕ × ℕ) :=
  (PairBox n).filter (fun p => p.1 < p.2 ∧ n ≤ NimCompletion F p.2 p.1)

private theorem CrossCount_eq_outside (F : Finset (Sym ℕ 3)) {n : ℕ} (hn : NimCutoff F < n) :
    CrossCount (NimApprox F n) n = (OutsidePairs F n).card := by
  classical
  unfold CrossCount OutsidePairs CrossBox PairBox
  rw [card_product_filter_sum]
  conv_rhs =>
    equals ∑ b ∈ Finset.range n, ((Finset.range n).filter
      (fun a => a < b ∧ n ≤ NimCompletion F b a)).card =>
      exact card_product_filter_sum (Finset.range n) (Finset.range n)
        (fun p => p.1 < p.2 ∧ n ≤ NimCompletion F p.2 p.1)
  apply Finset.sum_congr rfl
  intro b hb
  have hbn := Finset.mem_range.mp hb
  have hr := NimR_support_bound F hn hbn
  have heq₁ : (Finset.Ico n (2 * n)).filter (fun a => NimApprox F n (a, b)) =
      Finset.Ico n (n + NimR F n b) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Ico, NimApprox_base F n hbn]
    omega
  have heq₂ : (Finset.range n).filter (fun a => a < b ∧ n ≤ NimCompletion F b a) =
      NimRSet F n b := by
    ext a
    simp only [NimRSet, Finset.mem_filter, Finset.mem_range]
    omega
  rw [heq₁, heq₂, Nat.card_Ico, Nat.add_sub_cancel_left]
  rfl

private noncomputable def AllOutsidePairs (F : Finset (Sym ℕ 3)) (n : ℕ) : Finset (ℕ × ℕ) :=
  (PairBox n).filter (fun p => n ≤ NimCompletion F p.1 p.2)

private theorem AllOutsidePairs_card (F : Finset (Sym ℕ 3)) {n : ℕ} (hn : NimCutoff F < n) :
    (AllOutsidePairs F n).card = 2 * (OutsidePairs F n).card := by
  classical
  let A := OutsidePairs F n
  let B := (AllOutsidePairs F n).filter (fun p => p.2 < p.1)
  have hnoeq : ∀ p ∈ AllOutsidePairs F n, p.1 ≠ p.2 := by
    intro p hp he
    have hcomp := (Finset.mem_filter.mp hp).2
    have hpP := NimCompletion_spec F p.1 p.2
    have hrep : IsLosing F (NimCompletion F p.1 p.2) p.1 p.1 := by
      have h := (NimLosing_rotate F _ p.1 p.2).mpr hpP
      simpa [← he] using h
    exact NimLosing_repeated_small F hrep (lt_of_lt_of_le hn hcomp)
  have hcover : AllOutsidePairs F n = A ∪ B := by
    ext p
    simp only [A, B, OutsidePairs, AllOutsidePairs, Finset.mem_filter, Finset.mem_union]
    rw [NimCompletion_symm F p.2 p.1]
    constructor
    · intro hp
      have hne := hnoeq p (Finset.mem_filter.mpr hp)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hp.1, h, hp.2⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, hlt, hcomp⟩ | ⟨hp, _⟩)
      · exact ⟨hp, hcomp⟩
      · exact hp
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p ha hb
    have h₁ := (Finset.mem_filter.mp ha).2.1
    have h₂ := (Finset.mem_filter.mp hb).2
    omega
  have hcard : A.card = B.card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp
      obtain ⟨hbox, hlt, hcomp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hbox
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hcomp⟩, hlt⟩
    · intro p hp q hq he
      exact Prod.swap_injective he
    · intro p hp
      obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hbox, hcomp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hbox
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hlt, hcomp⟩,
        Prod.swap_swap p⟩
  rw [hcover, Finset.card_union_of_disjoint hd]
  change A.card + B.card = 2 * A.card
  omega

private def TripleBox (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range n).product ((Finset.range n).product (Finset.range n))

open Classical in
private noncomputable def LabeledSet (F : Finset (Sym ℕ 3)) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (TripleBox n).filter (fun p => IsLosing F p.1 p.2.1 p.2.2)

private theorem mem_TripleBox (n : ℕ) (p : ℕ × ℕ × ℕ) :
    p ∈ TripleBox n ↔ p.1 < n ∧ p.2.1 < n ∧ p.2.2 < n := by
  simp [TripleBox, Finset.mem_product]

private theorem LabeledSet_card_eq_inside (F : Finset (Sym ℕ 3)) (n : ℕ) :
    (LabeledSet F n).card = ((PairBox n).filter (fun p => NimCompletion F p.1 p.2 < n)).card := by
  classical
  apply Finset.card_bij (fun p _ => (p.1, p.2.1))
  · intro p hp
    obtain ⟨hbox, hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy, hz⟩ := (mem_TripleBox n p).mp hbox
    have he := (NimLosing_iff_completion F _ _ _).mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hx, Finset.mem_range.mpr hy⟩, by dsimp only; omega⟩
  · intro p hp q hq he
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    have hpP := (Finset.mem_filter.mp hp).2
    have hqP := (Finset.mem_filter.mp hq).2
    dsimp only at he₁ he₂
    rw [← he₁, ← he₂] at hqP
    have hz := NimLosing_unique F hpP hqP
    exact Prod.ext he₁ (Prod.ext he₂ hz)
  · intro p hp
    obtain ⟨hbox, hcomp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hbox
    refine ⟨(p.1, p.2, NimCompletion F p.1 p.2), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨(mem_TripleBox n _).mpr
      ⟨Finset.mem_range.mp hx, Finset.mem_range.mp hy, hcomp⟩, NimCompletion_spec F _ _⟩

private theorem LabeledSet_counting (F : Finset (Sym ℕ 3)) {n : ℕ} (hn : NimCutoff F < n) :
    (LabeledSet F n).card + 2 * CrossCount (NimApprox F n) n = n ^ 2 := by
  rw [CrossCount_eq_outside F hn, ← AllOutsidePairs_card F hn, LabeledSet_card_eq_inside]
  have h := Finset.card_filter_add_card_filter_not (s := PairBox n)
    (fun p => NimCompletion F p.1 p.2 < n)
  simpa [AllOutsidePairs, PairBox, Finset.card_product, pow_two] using h

private def PermuteTriple (i : Fin 6) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if i = 0 then p else
  if i = 1 then (p.1, p.2.2, p.2.1) else
  if i = 2 then (p.2.1, p.1, p.2.2) else
  if i = 3 then (p.2.1, p.2.2, p.1) else
  if i = 4 then (p.2.2, p.1, p.2.1) else (p.2.2, p.2.1, p.1)

private def SortTriple (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if p.1 ≤ p.2.1 then
    if p.2.1 ≤ p.2.2 then p else
    if p.1 ≤ p.2.2 then (p.1, p.2.2, p.2.1) else (p.2.2, p.1, p.2.1)
  else
    if p.1 ≤ p.2.2 then (p.2.1, p.1, p.2.2) else
    if p.2.1 ≤ p.2.2 then (p.2.1, p.2.2, p.1) else (p.2.2, p.2.1, p.1)

private def SortedTriple (p : ℕ × ℕ × ℕ) : Prop := p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2

private def StrictTriple (p : ℕ × ℕ × ℕ) : Prop := p.1 < p.2.1 ∧ p.2.1 < p.2.2

open Classical in
private noncomputable def SortedLabeledSet (F : Finset (Sym ℕ 3)) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (LabeledSet F n).filter SortedTriple

private theorem SortedLabeledSet_card (F : Finset (Sym ℕ 3)) (n : ℕ) :
    (SortedLabeledSet F n).card = losingCount F n := by
  unfold SortedLabeledSet LabeledSet losingCount TripleBox SortedTriple
  congr 1
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter]
  change (_ ∧ IsLosing F x y z) ∧ (_ ∧ _) ↔ _ ∧ _ ∧ _ ∧ IsLosing F x y z
  tauto

private theorem PermuteTriple_losing (F : Finset (Sym ℕ 3)) (i : Fin 6) (p : ℕ × ℕ × ℕ) :
    IsLosing F (PermuteTriple i p).1 (PermuteTriple i p).2.1 (PermuteTriple i p).2.2 ↔
      IsLosing F p.1 p.2.1 p.2.2 := by
  fin_cases i <;> simp only [PermuteTriple] <;> norm_num
  · exact (isLosing_swap_last F _ _ _).symm
  · exact (isLosing_swap F _ _ _).symm
  · exact (NimLosing_rotate F _ _ _).symm
  · exact NimLosing_rotate F _ _ _
  · exact (isLosing_swap F _ _ _).trans (NimLosing_rotate F _ _ _).symm

private theorem PermuteTriple_mem (F : Finset (Sym ℕ 3)) (n : ℕ) (i : Fin 6) (p : ℕ × ℕ × ℕ) :
    PermuteTriple i p ∈ LabeledSet F n ↔ p ∈ LabeledSet F n := by
  simp only [LabeledSet, Finset.mem_filter, PermuteTriple_losing]
  have hbox : PermuteTriple i p ∈ TripleBox n ↔ p ∈ TripleBox n := by
    simp only [mem_TripleBox]
    fin_cases i <;> simp [PermuteTriple] <;> tauto
  rw [hbox]

private theorem SortTriple_sorted (p : ℕ × ℕ × ℕ) : SortedTriple (SortTriple p) := by
  unfold SortTriple
  split_ifs <;> simp only [SortedTriple] <;> omega

private theorem SortTriple_perm (p : ℕ × ℕ × ℕ) :
    ∃ i : Fin 6, SortTriple p = PermuteTriple i p ∧ p = PermuteTriple i (SortTriple p) ∨
      ∃ j : Fin 6, SortTriple p = PermuteTriple i p ∧ p = PermuteTriple j (SortTriple p) := by
  unfold SortTriple
  split_ifs
  · exact ⟨0, Or.inl ⟨by simp [PermuteTriple], by simp [PermuteTriple]⟩⟩
  · exact ⟨1, Or.inl ⟨by simp [PermuteTriple], by simp [PermuteTriple]⟩⟩
  · exact ⟨4, Or.inr ⟨3, by simp [PermuteTriple], by simp [PermuteTriple]⟩⟩
  · exact ⟨2, Or.inl ⟨by simp [PermuteTriple], by simp [PermuteTriple]⟩⟩
  · exact ⟨3, Or.inr ⟨4, by simp [PermuteTriple], by simp [PermuteTriple]⟩⟩
  · exact ⟨5, Or.inl ⟨by simp [PermuteTriple], by simp [PermuteTriple]⟩⟩

private theorem SortTriple_mem (F : Finset (Sym ℕ 3)) (n : ℕ) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ LabeledSet F n) : SortTriple p ∈ SortedLabeledSet F n := by
  classical
  obtain ⟨i, hi | ⟨j, hi⟩⟩ := SortTriple_perm p
  · exact Finset.mem_filter.mpr ⟨by rw [hi.1]; exact (PermuteTriple_mem F n i p).mpr hp,
      SortTriple_sorted p⟩
  · exact Finset.mem_filter.mpr ⟨by rw [hi.1]; exact (PermuteTriple_mem F n i p).mpr hp,
      SortTriple_sorted p⟩

private theorem SortTriple_permutation (i : Fin 6) (p : ℕ × ℕ × ℕ) (hp : SortedTriple p) :
    SortTriple (PermuteTriple i p) = p := by
  have hx := hp.1
  have hy := hp.2
  fin_cases i <;> simp only [PermuteTriple] <;> norm_num <;>
    unfold SortTriple <;> (try dsimp only) <;> split_ifs <;> ext <;> dsimp only at * <;> omega

private theorem PermuteTriple_injective_index {p : ℕ × ℕ × ℕ} (hp : StrictTriple p) :
    Function.Injective (fun i : Fin 6 => PermuteTriple i p) := by
  have hx := hp.1
  have hy := hp.2
  intro i j he
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg (fun a : ℕ × ℕ × ℕ => a.2.1) he
  have he₃ := congrArg (fun a : ℕ × ℕ × ℕ => a.2.2) he
  fin_cases i <;> fin_cases j <;> simp only [PermuteTriple] at he ⊢ <;> norm_num at he ⊢ <;>
    norm_num [PermuteTriple] at he₁ he₂ he₃ <;> omega

private theorem LabeledSet_le_six_count (F : Finset (Sym ℕ 3)) (n : ℕ) :
    (LabeledSet F n).card ≤ 6 * losingCount F n := by
  classical
  let A := (SortedLabeledSet F n).product (Finset.univ : Finset (Fin 6))
  have hsurj : Set.SurjOn (fun p : (ℕ × ℕ × ℕ) × Fin 6 => PermuteTriple p.2 p.1)
      (A : Set _) (LabeledSet F n : Set _) := by
    intro p hp
    obtain ⟨i, hi | ⟨j, hi⟩⟩ := SortTriple_perm p
    · exact ⟨(SortTriple p, i), Finset.mem_product.mpr
        ⟨SortTriple_mem F n hp, Finset.mem_univ _⟩, hi.2.symm⟩
    · exact ⟨(SortTriple p, j), Finset.mem_product.mpr
        ⟨SortTriple_mem F n hp, Finset.mem_univ _⟩, hi.2.symm⟩
  have h := Finset.card_le_card_of_surjOn _ hsurj
  simpa [A, Finset.card_product, SortedLabeledSet_card, Nat.mul_comm] using h

open Classical in
private theorem six_strict_le_labeled (F : Finset (Sym ℕ 3)) (n : ℕ) :
    6 * ((SortedLabeledSet F n).filter StrictTriple).card ≤ (LabeledSet F n).card := by
  classical
  let A := ((SortedLabeledSet F n).filter StrictTriple).product (Finset.univ : Finset (Fin 6))
  have hmap : Set.MapsTo (fun p : (ℕ × ℕ × ℕ) × Fin 6 => PermuteTriple p.2 p.1)
      (A : Set _) (LabeledSet F n : Set _) := by
    intro p hp
    have h₁ := (Finset.mem_product.mp hp).1
    have h₂ := (Finset.mem_filter.mp h₁).1
    exact (PermuteTriple_mem F n p.2 p.1).mpr (Finset.mem_filter.mp h₂).1
  have hinj : Set.InjOn (fun p : (ℕ × ℕ × ℕ) × Fin 6 => PermuteTriple p.2 p.1) A := by
    intro p hp q hq he
    dsimp only at he
    have hp' := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
    have hq' := Finset.mem_filter.mp (Finset.mem_product.mp hq).1
    have hsP := (Finset.mem_filter.mp hp'.1).2
    have hsQ := (Finset.mem_filter.mp hq'.1).2
    have he₁ := congrArg SortTriple he
    rw [SortTriple_permutation p.2 p.1 hsP, SortTriple_permutation q.2 q.1 hsQ] at he₁
    have he₂ : p.2 = q.2 := by
      rw [← he₁] at he
      exact PermuteTriple_injective_index hp'.2 he
    exact Prod.ext he₁ he₂
  have h := Finset.card_le_card_of_injOn _ hmap hinj
  simpa [A, Finset.card_product, Nat.mul_comm] using h

open Classical in
private theorem sorted_repeated_le (F : Finset (Sym ℕ 3)) (n : ℕ) :
    ((SortedLabeledSet F n).filter (fun p => ¬ StrictTriple p)).card ≤ 2 * n := by
  classical
  let A := (SortedLabeledSet F n).filter (fun p => p.1 = p.2.1)
  let B := (SortedLabeledSet F n).filter (fun p => p.2.1 = p.2.2)
  have hA : A.card ≤ n := by
    have hc : A.card ≤ (Finset.range n).card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ × ℕ => p.1)
      · intro p hp
        have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        exact Finset.mem_range.mpr ((mem_TripleBox n p).mp (Finset.mem_filter.mp hp').1).1
      · intro p hp q hq he
        dsimp only at he
        obtain ⟨hp, hep⟩ := Finset.mem_filter.mp hp
        obtain ⟨hq, heq⟩ := Finset.mem_filter.mp hq
        have hpP := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hqP := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        have he₂ : p.2.1 = q.2.1 := hep.symm.trans (he.trans heq)
        rw [← he, ← he₂] at hqP
        exact Prod.ext he (Prod.ext he₂ (NimLosing_unique F hpP hqP))
    simpa using hc
  have hB : B.card ≤ n := by
    have hc : B.card ≤ (Finset.range n).card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ × ℕ => p.2.1)
      · intro p hp
        have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        exact Finset.mem_range.mpr ((mem_TripleBox n p).mp (Finset.mem_filter.mp hp').1).2.1
      · intro p hp q hq he
        dsimp only at he
        obtain ⟨hp, hep⟩ := Finset.mem_filter.mp hp
        obtain ⟨hq, heq⟩ := Finset.mem_filter.mp hq
        have hpP := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hqP := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        have he₂ : p.2.2 = q.2.2 := hep.symm.trans (he.trans heq)
        rw [← he, ← he₂] at hqP
        exact Prod.ext (NimLosing_unique_first F hpP hqP) (Prod.ext he he₂)
    simpa using hc
  have hsub : (SortedLabeledSet F n).filter (fun p => ¬ StrictTriple p) ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hp, hnot⟩ := Finset.mem_filter.mp hp
    have hsort := (Finset.mem_filter.mp hp).2
    have heq : p.1 = p.2.1 ∨ p.2.1 = p.2.2 := by
      simp only [StrictTriple, SortedTriple] at hnot hsort
      omega
    rcases heq with he | he
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, he⟩)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  omega

private theorem labeled_unlabeled_error (F : Finset (Sym ℕ 3)) (n : ℕ) :
    (LabeledSet F n).card ≤ 6 * losingCount F n ∧
    6 * losingCount F n ≤ (LabeledSet F n).card + 12 * n := by
  classical
  refine ⟨LabeledSet_le_six_count F n, ?_⟩
  have hstrict := six_strict_le_labeled F n
  have hrepeated := sorted_repeated_le F n
  have hsplit := Finset.card_filter_add_card_filter_not (s := SortedLabeledSet F n) StrictTriple
  rw [SortedLabeledSet_card] at hsplit
  omega

private theorem labeled_lower_bound (F : Finset (Sym ℕ 3)) {n : ℕ}
    (hn : 4 * F.card + 8 ≤ n) :
    ((n : ℝ) ^ 2 / 64) ≤ (LabeledSet F n).card := by
  classical
  let m := n / 4
  have hm : m^2 ≤ (LabeledSet F n).card := by
    have hc : (PairBox m).card = m^2 := by simp [PairBox, Finset.card_product, pow_two]
    rw [← hc]
    apply Finset.card_le_card_of_injOn
      (fun p : ℕ × ℕ => (p.1, p.2, NimCompletion F p.1 p.2))
    · intro p hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      have hx' := Finset.mem_range.mp hx
      have hy' := Finset.mem_range.mp hy
      have hb := NimLosing_bound F (NimCompletion_spec F p.1 p.2)
      exact Finset.mem_filter.mpr ⟨(mem_TripleBox n _).mpr ⟨by dsimp only; dsimp [m] at hx'; omega,
        by dsimp only; dsimp [m] at hy'; omega, by dsimp only; dsimp [m] at hx' hy'; omega⟩,
        NimCompletion_spec F p.1 p.2⟩
    · intro p hp q hq he
      have hx := congrArg Prod.fst he
      have hy := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) he
      exact Prod.ext hx hy
  have hm' : (m : ℝ) ^ 2 ≤ (LabeledSet F n).card := by exact_mod_cast hm
  have hn8 : (n : ℝ) / 8 ≤ m := by
    have hnat : n ≤ 8 * m := by dsimp [m]; omega
    have hreal : (n : ℝ) ≤ 8 * m := by exact_mod_cast hnat
    linarith
  have hsq := mul_self_le_mul_self (show (0 : ℝ) ≤ n / 8 by positivity) hn8
  nlinarith

private theorem NimCount_density_lower (F : Finset (Sym ℕ 3)) {n : ℕ}
    (hn : 4 * F.card + 8 ≤ n) :
    (1 : ℝ) / 384 ≤ (losingCount F n : ℝ) / (n : ℝ) ^ 2 := by
  have h₁ := labeled_lower_bound F hn
  have h₂ : ((LabeledSet F n).card : ℝ) ≤ 6 * (losingCount F n : ℝ) := by
    exact_mod_cast LabeledSet_le_six_count F n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ (sq_pos_of_pos hn0)).mpr
  linarith

private theorem dyadic_tendsto (b : ℕ) (hb : 0 < b) :
    Tendsto (fun k : ℕ => b * 2 ^ k) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro C
  obtain ⟨K, hK⟩ := exists_large_dyadic b C hb
  exact ⟨K, fun k hk => hK.le.trans (dyadic_mono b hk)⟩

private theorem NimCount_converges (F : Finset (Sym ℕ 3)) (n : ℕ) (hn : 0 < n) :
    ∃ L : ℝ, Tendsto (fun k : ℕ => (losingCount F (n * 2 ^ k) : ℝ) /
      ((n * 2 ^ k : ℕ) : ℝ) ^ 2) atTop (𝓝 L) := by
  obtain ⟨H, hH⟩ := NimApprox_converges F n hn
  let t (k : ℕ) := n * 2 ^ k
  let a (k : ℕ) : ℝ := (CrossCount (NimApprox F (t k)) (t k) : ℝ) / (t k : ℝ) ^ 2
  let v (k : ℕ) : ℝ := ((LabeledSet F (t k)).card : ℝ) / (t k : ℝ) ^ 2
  have hv : Tendsto v atTop (𝓝 (1 - 2 * H)) := by
    have hlim : Tendsto (fun k => (1 : ℝ) - 2 * a k) atTop (𝓝 (1 - 2 * H)) :=
      tendsto_const_nhds.sub (hH.const_mul 2)
    apply hlim.congr'
    have hevent := (dyadic_tendsto n hn).eventually (eventually_gt_atTop (NimCutoff F))
    filter_upwards [hevent] with k hk
    have hc := LabeledSet_counting F hk
    have hcr : ((LabeledSet F (t k)).card : ℝ) +
        2 * (CrossCount (NimApprox F (t k)) (t k) : ℝ) = (t k : ℝ) ^ 2 := by
      exact_mod_cast hc
    have ht : (t k : ℝ) ≠ 0 := by have hp := dyadic_pos hn k; exact_mod_cast hp.ne'
    dsimp [v, a]
    field_simp
    nlinarith
  have htlim : Tendsto (fun k => (t k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (dyadic_tendsto n hn)
  have hinv : Tendsto (fun k => (2 : ℝ) / (t k : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp htlim).const_mul 2
  have hlow : Tendsto (fun k => v k / 6) atTop (𝓝 ((1 - 2 * H) / 6)) := hv.div_const 6
  have hupp : Tendsto (fun k => v k / 6 + 2 / (t k : ℝ)) atTop (𝓝 ((1 - 2 * H) / 6)) := by
    simpa only [add_zero] using hlow.add hinv
  refine ⟨(1 - 2 * H) / 6, tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp ?_ ?_⟩
  · intro k
    have he := (labeled_unlabeled_error F (t k)).1
    have her : ((LabeledSet F (t k)).card : ℝ) ≤ 6 * (losingCount F (t k) : ℝ) := by
      exact_mod_cast he
    have hpos : (0 : ℝ) < t k := by exact_mod_cast dyadic_pos hn k
    dsimp [v]
    apply (div_le_iff₀ (show (0 : ℝ) < 6 by norm_num)).mpr
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
    calc
      ((LabeledSet F (t k)).card : ℝ) ≤ 6 * (losingCount F (t k) : ℝ) := her
      _ = (losingCount F (t k) : ℝ) / (t k : ℝ) ^ 2 * 6 * (t k : ℝ) ^ 2 := by field_simp
  · intro k
    have he := (labeled_unlabeled_error F (t k)).2
    have her : 6 * (losingCount F (t k) : ℝ) ≤ ((LabeledSet F (t k)).card : ℝ) + 12 * t k := by
      exact_mod_cast he
    have hpos : (0 : ℝ) < t k := by exact_mod_cast dyadic_pos hn k
    have heq : v k / 6 + 2 / (t k : ℝ) =
        (((LabeledSet F (t k)).card : ℝ) + 12 * t k) / 6 / (t k : ℝ) ^ 2 := by
      dsimp [v]
      field_simp
      ring
    dsimp only
    rw [heq]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (le_div_iff₀ (show (0 : ℝ) < 6 by norm_num)).mpr (by linarith)

private theorem isLosing_iff_isP (F : Finset (Sym ℕ 3)) (x y z : ℕ)
    (h : triple x y z ∉ F) :
    IsLosing F x y z ↔ IsP (game F) ⟨(x, y, z), h⟩ :=
  ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨h, hp⟩⟩

/-- Exchanging the first two heaps preserves the normal-play outcome. -/
public theorem isP_swap (F : Finset (Sym ℕ 3)) (x y z : ℕ) (h : triple x y z ∉ F) :
    IsP (game F) ⟨(x, y, z), h⟩ ↔
      IsP (game F) ⟨(y, x, z), by rwa [← triple_swap x y z]⟩ :=
  (isLosing_iff_isP F x y z h).symm.trans
    ((isLosing_swap F x y z).trans (isLosing_iff_isP F y x z _))

/-- Exchanging the last two heaps preserves the normal-play outcome. -/
public theorem isP_swap_last (F : Finset (Sym ℕ 3)) (x y z : ℕ) (h : triple x y z ∉ F) :
    IsP (game F) ⟨(x, y, z), h⟩ ↔
      IsP (game F) ⟨(x, z, y), by rwa [← triple_swap_last x y z]⟩ :=
  (isLosing_iff_isP F x y z h).symm.trans
    ((isLosing_swap_last F x y z).trans (isLosing_iff_isP F x z y _))

/-- The limiting quadratic P-position density along a positive dyadic scale is at least 1/384. -/
public theorem exists_tendsto_losingCount_div_sq_ge (F : Finset (Sym ℕ 3)) (n : ℕ) (hn : 0 < n) :
    ∃ L : ℝ, (1 : ℝ) / 384 ≤ L ∧ Tendsto
      (fun k : ℕ => (losingCount F (n * 2 ^ k) : ℝ) / ((n * 2 ^ k : ℕ) : ℝ) ^ 2)
      atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := NimCount_converges F n hn
  have hevent := (dyadic_tendsto n hn).eventually (eventually_ge_atTop (4 * F.card + 8))
  have hlower : (1 : ℝ) / 384 ≤ L := ge_of_tendsto hL (hevent.mono (fun k hk =>
    NimCount_density_lower F hk))
  exact ⟨L, hlower, hL⟩

/-- Theorem 6.1 of Garrabrant, Friedman, and Landsberg. The quadratic P-position density
converges to a nonzero limit along the dyadic multiples of every positive integer scale. -/
public theorem exists_tendsto_losingCount_div_sq_ne_zero
    (F : Finset (Sym ℕ 3)) (n : ℕ) (hn : 0 < n) :
    ∃ L : ℝ, L ≠ 0 ∧ Tendsto
      (fun k : ℕ => (losingCount F (n * 2 ^ k) : ℝ) / ((n * 2 ^ k : ℕ) : ℝ) ^ 2)
      atTop (𝓝 L) := by
  obtain ⟨L, hlower, hL⟩ := exists_tendsto_losingCount_div_sq_ge F n hn
  exact ⟨L, ne_of_gt (lt_of_lt_of_le (by norm_num) hlower), hL⟩

end MetaMathlibExt.CISNim
