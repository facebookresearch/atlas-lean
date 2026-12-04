/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.Arrow
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Extension.Linear

/-! # Arrow's impossibility theorem for an arbitrary type of alternatives

`ArrowWanted.arrow_impossibility_general` assumes finitely many alternatives. This file removes
that assumption: the alternatives may form any type, in any universe, with at least three distinct
elements; the electorate stays finite and nonempty.

The proof reduces to the finite theorem. Every type carries a strict total order (Szpilrajn's
extension of equality). For a finite set `S` of alternatives, a strict profile on `S` extends to
one on all alternatives by ranking `S` above its complement, ordering `S` as given and the
complement by that fixed order. Restricting the social order back to `S` gives a Pareto and IIA
social welfare function on `S`, which has a dictator by the finite theorem, and IIA transfers this
voter's power to every profile over all alternatives, for pairs inside `S`. Dictators on a set
with two distinct alternatives are unique, so the dictator of a fixed triple also dictates on the
triple together with any further pair.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ArrowArbitraryAlternatives

open MathlibExt.GameTheory.SocialChoice.ArrowWanted

universe u v

/-- **Every type carries a strict total order.** For every type $\alpha$ there is a relation $<$
on $\alpha$ that is irreflexive, transitive and total on distinct elements. -/
theorem nonempty_strictTotalOrder (α : Type u) : Nonempty (StrictTotalOrder α) := by
  have : IsPartialOrder α (· = ·) :=
    { refl := fun _ => rfl
      trans := fun _ _ _ => Eq.trans
      antisymm := fun _ _ h _ => h }
  obtain ⟨s, hs, -⟩ := extend_partialOrder (α := α) (· = ·)
  refine ⟨StrictTotalOrder.mk (fun a b => s a b ∧ ¬ s b a) (fun _ h => h.2 h.1)
    (fun {a b c} h1 h2 => ⟨IsTrans.trans a b c h1.1 h2.1,
      fun hca => h1.2 (IsTrans.trans b c a h2.1 hca)⟩) ?_⟩
  intro a b hab
  rcases Std.Total.total (r := s) a b with h | h
  · exact Or.inl ⟨h, fun h' => hab (Std.Antisymm.antisymm a b h h')⟩
  · exact Or.inr ⟨h, fun h' => hab (Std.Antisymm.antisymm a b h' h)⟩

section Glue

variable {Alt : Type u} {Voter : Type v}

/-- The strict total order ranking `S` above its complement, `S` by `T` and the complement
by `B`. -/
private def extend (B : StrictTotalOrder Alt) (S : Set Alt) (T : StrictTotalOrder S) :
    StrictTotalOrder Alt where
  lt x y := (∃ (hx : x ∈ S) (hy : y ∈ S), T.lt ⟨x, hx⟩ ⟨y, hy⟩) ∨ (x ∈ S ∧ y ∉ S) ∨
    (x ∉ S ∧ y ∉ S ∧ B.lt x y)
  irrefl x := by
    rintro (⟨_, _, h⟩ | ⟨hx, hnx⟩ | ⟨-, -, h⟩)
    · exact T.irrefl _ h
    · exact hnx hx
    · exact B.irrefl _ h
  trans {x y z} h1 h2 := by
    rcases h1 with ⟨hx, hy, h1⟩ | ⟨hx, hny⟩ | ⟨hnx, hny, h1⟩ <;>
      rcases h2 with ⟨hy', hz, h2⟩ | ⟨hy', hnz⟩ | ⟨hny', hnz, h2⟩
    · exact Or.inl ⟨hx, hz, T.trans h1 h2⟩
    · exact Or.inr (Or.inl ⟨hx, hnz⟩)
    · exact absurd hy hny'
    · exact absurd hy' hny
    · exact absurd hy' hny
    · exact Or.inr (Or.inl ⟨hx, hnz⟩)
    · exact absurd hy' hny
    · exact absurd hy' hny
    · exact Or.inr (Or.inr ⟨hnx, hnz, B.trans h1 h2⟩)
  total {x y} hxy := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · rcases T.total (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (fun h => hxy (congrArg Subtype.val h))
        with h | h
      · exact Or.inl (Or.inl ⟨hx, hy, h⟩)
      · exact Or.inr (Or.inl ⟨hy, hx, h⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨hx, hy⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hy, hx⟩))
    · rcases B.total hxy with h | h
      · exact Or.inl (Or.inr (Or.inr ⟨hx, hy, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hy, hx, h⟩))

/-- On `S`, the extension compares as `T` does. -/
private theorem extend_lt {B : StrictTotalOrder Alt} {S : Set Alt} {T : StrictTotalOrder S}
    {x y : Alt} (hx : x ∈ S) (hy : y ∈ S) :
    (extend B S T).lt x y ↔ T.lt ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, -, -⟩)
    · exact h
    · exact absurd hy h
    · exact absurd hx h
  · exact fun h => Or.inl ⟨hx, hy, h⟩

/-- The restriction of a strict total order to a set. -/
private def restrict (S : Set Alt) (R : StrictTotalOrder Alt) : StrictTotalOrder S :=
  StrictTotalOrder.mk (fun x y => R.lt x y) (fun x => R.irrefl x)
    (fun h1 h2 => R.trans h1 h2) (fun {_ _} h => R.total (fun h' => h (Subtype.ext h')))

/-- The social welfare function on `S` induced by `F`: extend each ballot, aggregate, restrict. -/
private def restrictSWF (B : StrictTotalOrder Alt) (F : SocialWelfareFunction Alt Voter)
    (S : Set Alt) : SocialWelfareFunction S Voter :=
  fun q => restrict S (F (fun i => extend B S (q i)))

private theorem isPareto_restrictSWF (B : StrictTotalOrder Alt)
    {F : SocialWelfareFunction Alt Voter} (hP : IsPareto F) (S : Set Alt) :
    IsPareto (restrictSWF B F S) :=
  fun _ a b h => hP _ a.1 b.1 (fun i => (extend_lt a.2 b.2).mpr (h i))

private theorem isIIA_restrictSWF (B : StrictTotalOrder Alt)
    {F : SocialWelfareFunction Alt Voter} (hI : IsIIA F) (S : Set Alt) :
    IsIIA (restrictSWF B F S) :=
  fun _ _ a b h => hI _ _ a.1 b.1
    (fun i => (extend_lt a.2 b.2).trans ((h i).trans (extend_lt a.2 b.2).symm))

/-- Voter `d` imposes its strict preference between any two alternatives of `S`. -/
private def DictatesOn (F : SocialWelfareFunction Alt Voter) (S : Set Alt) (d : Voter) : Prop :=
  ∀ (p : Profile Alt Voter) (x y : Alt), x ∈ S → y ∈ S → (p d).lt x y → (F p).lt x y

private theorem exists_dictatesOn [Finite Voter] [Nonempty Voter]
    {F : SocialWelfareFunction Alt Voter} (hP : IsPareto F) (hI : IsIIA F)
    (S : Set Alt) [Finite S] {a b c : Alt} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ∃ d, DictatesOn F S d := by
  obtain ⟨B⟩ := nonempty_strictTotalOrder Alt
  obtain ⟨d, hd⟩ := arrow_impossibility_general (Alt := S)
    ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, fun h => hab (congrArg Subtype.val h),
      fun h => hac (congrArg Subtype.val h), fun h => hbc (congrArg Subtype.val h)⟩
    (restrictSWF B F S) (isPareto_restrictSWF B hP S) (isIIA_restrictSWF B hI S)
  refine ⟨d, fun p x y hx hy hxy => ?_⟩
  have h1 : (restrictSWF B F S (fun i => restrict S (p i))).lt ⟨x, hx⟩ ⟨y, hy⟩ :=
    hd _ _ _ hxy
  exact (hI _ _ x y (fun _ => extend_lt hx hy)).mp h1

private theorem dictatesOn_unique {F : SocialWelfareFunction Alt Voter} {S : Set Alt}
    {x y : Alt} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) {d d' : Voter}
    (hd : DictatesOn F S d) (hd' : DictatesOn F S d') : d = d' := by
  classical
  by_contra hne
  obtain ⟨B⟩ := nonempty_strictTotalOrder Alt
  let R : StrictTotalOrder Alt := StrictTotalOrder.mk (fun a b => B.lt b a)
    (fun a => B.irrefl a) (fun h1 h2 => B.trans h2 h1) (fun h => (B.total h).symm)
  let p : Profile Alt Voter := fun i => if i = d then B else R
  have e1 : p d = B := by simp [p]
  have e2 : p d' = R := by simp [p, Ne.symm hne]
  rcases B.total hxy with h | h
  · have h1 := hd p x y hx hy (by rw [e1]; exact h)
    have h2 := hd' p y x hy hx (by rw [e2]; exact h)
    exact (F p).irrefl x ((F p).trans h1 h2)
  · have h1 := hd p y x hy hx (by rw [e1]; exact h)
    have h2 := hd' p x y hx hy (by rw [e2]; exact h)
    exact (F p).irrefl y ((F p).trans h1 h2)

end Glue

/--
**Arrow's impossibility theorem for an arbitrary type of alternatives.** Let $A$ be any type
of alternatives (not necessarily finite) containing three distinct elements, and let $V$ be a
finite nonempty type of voters. A profile assigns to every voter a strict total order on $A$, and
a social welfare function $F$ assigns a strict total order $F(p)$ on $A$ to every such profile
$p$. If $F$ satisfies the Pareto condition (whenever every voter strictly prefers $a$ to $b$, so
does $F(p)$) and independence of irrelevant alternatives (the social comparison of $a$ and $b$
depends only on the voters' comparisons of $a$ and $b$), then $F$ is dictatorial: some voter $d$
has $F(p)$ strictly prefer $a$ to $b$ whenever $d$ does, for every profile $p$ and all
$a, b \in A$.

Source: N. Nisan, "Introduction to mechanism design (for computer scientists)", in
*Algorithmic Game Theory* (N. Nisan, T. Roughgarden, É. Tardos, V. V. Vazirani, eds.), Cambridge
University Press, 2007, Chapter 9, §9.2.3, Theorem 9.3. The source states the theorem for a set of
alternatives with at least three elements and does not assume that it is finite; it phrases
unanimity and dictatorship as equalities of orders.
-/
theorem arrow_impossibility_arbitrary_alternatives
    {Alt : Type u} {Voter : Type v} [Finite Voter] [Nonempty Voter]
    (hAlt : ∃ a b c : Alt, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (F : SocialWelfareFunction Alt Voter)
    (hPareto : IsPareto F) (hIIA : IsIIA F) :
    IsDictatorial F := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hAlt
  obtain ⟨d, hd⟩ := exists_dictatesOn hPareto hIIA ({a, b, c} : Set Alt)
    (by simp) (by simp) (by simp) hab hac hbc
  refine ⟨d, fun p x y hxy => ?_⟩
  obtain ⟨d', hd'⟩ := exists_dictatesOn hPareto hIIA ({a, b, c, x, y} : Set Alt)
    (by simp) (by simp) (by simp) hab hac hbc
  have hsub : ({a, b, c} : Set Alt) ⊆ {a, b, c, x, y} := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    tauto
  have hdd : d' = d := dictatesOn_unique (S := {a, b, c}) (by simp) (by simp) hab
    (fun p u w hu hw => hd' p u w (hsub hu) (hsub hw)) hd
  subst hdd
  exact hd' p x y (by simp) (by simp) hxy

end MathlibExt.GameTheory.SocialChoice.ArrowArbitraryAlternatives
