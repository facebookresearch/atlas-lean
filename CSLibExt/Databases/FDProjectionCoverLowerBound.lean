/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

/-!
# Lower bounds for covers of projected functional dependencies

Keep one goal attribute and two choice attributes per index, and hide one marker per index.
Either choice at an index determines its marker. All markers together determine the goal.
After projection, each selection of one choice per index requires its own dependency.
-/

@[expose] public section

namespace Cslib.Databases.FDProjectionCover

/-- The goal and hidden markers are on the left; the retained choice attributes are on the right. -/
abbrev Attr (n : ℕ) := Option (Fin n) ⊕ (Fin n × Bool)

/-- The single retained goal attribute. -/
abbrev goal (n : ℕ) : Attr n := Sum.inl none

/-- The hidden marker for an index. -/
abbrev marker {n : ℕ} (i : Fin n) : Attr n := Sum.inl (some i)

/-- The retained attribute for one of the two choices at an index. -/
abbrev visible {n : ℕ} (i : Fin n) (b : Bool) : Attr n := Sum.inr (i, b)

/-- The set of all hidden markers. -/
def markers (n : ℕ) : Finset (Attr n) := Finset.univ.image marker

/-- A choice attribute determines its own hidden marker. -/
def link {n : ℕ} (i : Fin n) (b : Bool) : FD (Attr n) := ⟨{visible i b}, {marker i}⟩

/-- All the hidden markers together determine the goal. -/
def finish (n : ℕ) : FD (Attr n) := ⟨markers n, {goal n}⟩

/-- All the dependencies from choice attributes to markers. -/
def links (n : ℕ) : Finset (FD (Attr n)) :=
  Finset.univ.image fun p : Fin n × Bool => link p.1 p.2

/-- Two dependencies per index leading to a marker, and one from all markers to the goal. -/
def premises (n : ℕ) : Finset (FD (Attr n)) := insert (finish n) (links n)

/-- Both choice attributes at each index, without the goal. -/
def visibleAttrs (n : ℕ) : Finset (Attr n) :=
  Finset.univ.image fun p : Fin n × Bool => visible p.1 p.2

/-- The retained schema includes the goal and both choices at every index, but no markers. -/
def retained (n : ℕ) : Finset (Attr n) := insert (goal n) (visibleAttrs n)

/-- A finite FD cover uses only retained attributes on both sides of its rules and agrees
with the original FD set on derivability of every FD over those attributes. -/
def IsCover {A : Type*} [DecidableEq A] (F : Finset (FD A)) (S : Finset A)
    (G : Finset (FD A)) : Prop :=
  (∀ g ∈ G, g.lhs ⊆ S ∧ g.rhs ⊆ S) ∧
    ∀ g : FD A, g.lhs ⊆ S → g.rhs ⊆ S → (Derives G g ↔ Derives F g)

private def choice {n : ℕ} (c : Fin n → Bool) : Finset (Attr n) :=
  Finset.univ.image fun i => visible i (c i)

private theorem mem_markers {n : ℕ} (i : Fin n) : marker i ∈ markers n :=
  Finset.mem_image_of_mem marker (Finset.mem_univ i)

private theorem mem_choice {n : ℕ} (c : Fin n → Bool) (i : Fin n) : visible i (c i) ∈ choice c :=
  Finset.mem_image_of_mem (fun i => visible i (c i)) (Finset.mem_univ i)

private theorem goal_not_mem_choice {n : ℕ} (c : Fin n → Bool) : goal n ∉ choice c := by
  intro h
  obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
  change (Sum.inr (i, c i) : Attr n) = Sum.inl none at he
  cases he

private theorem choice_subset_retained {n : ℕ} (c : Fin n → Bool) : choice c ⊆ retained n := by
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  have hv : visible i (c i) ∈ visibleAttrs n :=
    Finset.mem_image_of_mem (fun p : Fin n × Bool => visible p.1 p.2) (Finset.mem_univ (i, c i))
  exact Finset.mem_insert_of_mem hv

private theorem choice_injective (n : ℕ) : Function.Injective (choice (n := n)) := by
  intro c d h
  funext i
  have hi : visible i (c i) ∈ choice d := by
    rw [← h]
    exact mem_choice c i
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp hi
  have hp : (j, d j) = (i, c i) := Sum.inr.inj he
  have hij : j = i := congrArg Prod.fst hp
  subst j
  exact (congrArg Prod.snd hp).symm

private theorem derives_goal {n : ℕ} (c : Fin n → Bool) :
    Derives (premises n) ⟨choice c, {goal n}⟩ := by
  have hf : Derives (premises n) (finish n) :=
    Derives.mem (Finset.mem_insert_self (finish n) (links n))
  refine Derives.trans ?_ hf
  apply derives_iff_subset_attrClosure.mpr
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  have hi : link i (c i) ∈ links n :=
    Finset.mem_image_of_mem (fun p : Fin n × Bool => link p.1 p.2) (Finset.mem_univ (i, c i))
  have hlink : link i (c i) ∈ premises n := Finset.mem_insert_of_mem hi
  have hlhs : (link i (c i)).lhs ⊆ attrClosure (premises n) (choice c) :=
    Finset.singleton_subset_iff.mpr (subset_attrClosure _ _ (mem_choice c i))
  exact rhs_subset_attrClosure hlink hlhs (Finset.mem_singleton_self _)

/-- A predicate is stable under a dependency if containing its left side forces its right side. -/
private def Respects {A : Type*} (P : A → Prop) (f : FD A) : Prop :=
  (∀ ⦃a⦄, a ∈ f.lhs → P a) → ∀ ⦃a⦄, a ∈ f.rhs → P a

private theorem derives_respects {A : Type*} [DecidableEq A] {P : A → Prop}
    {F : Finset (FD A)} {f : FD A} (hF : ∀ g ∈ F, Respects P g)
    (h : Derives F f) : Respects P f := by
  induction h with
  | mem hg => exact hF _ hg
  | refl hsub =>
    intro hp a ha
    exact hp (hsub ha)
  | augment Z _ ih =>
    intro hp a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact ih (fun _ hb => hp (Finset.mem_union_left Z hb)) ha
    · exact hp (Finset.mem_union_right _ ha)
  | trans _ _ ih₁ ih₂ =>
    intro hp a ha
    exact ih₂ (fun _ hb => ih₁ hp hb) ha

private theorem premises_respect {n : ℕ} {P : Attr n → Prop}
    (hlink : ∀ i b, P (visible i b) → P (marker i))
    (hfinish : (∀ i, P (marker i)) → P (goal n)) : ∀ f ∈ premises n, Respects P f := by
  intro f hf
  change f ∈ insert (finish n) (links n) at hf
  rcases Finset.mem_insert.mp hf with rfl | hf
  · intro hp a ha
    have he : a = goal n := Finset.mem_singleton.mp ha
    rw [he]
    exact hfinish (fun i => hp (mem_markers i))
  · obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hf
    intro hp a ha
    have he : a = marker i := Finset.mem_singleton.mp ha
    rw [he]
    exact hlink i b (hp (Finset.mem_singleton_self _))

private def agreesWith {n : ℕ} (c : Fin n → Bool) : Attr n → Prop
  | .inl _ => True
  | .inr (i, b) => b = c i

private theorem agreesWith_of_mem_choice {n : ℕ} {c : Fin n → Bool} {a : Attr n}
    (ha : a ∈ choice c) : agreesWith c a := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  change c i = c i
  rfl

private theorem right_side_choice_or_goal {n : ℕ} {c : Fin n → Bool} {f : FD (Attr n)}
    (h : Derives (premises n) f) (hl : f.lhs ⊆ choice c) (hr : f.rhs ⊆ retained n)
    {a : Attr n} (ha : a ∈ f.rhs) : a ∈ choice c ∨ a = goal n := by
  have hres := derives_respects (P := agreesWith c)
    (premises_respect (fun _ _ _ => True.intro) (fun _ => True.intro)) h
  have hagree := hres (fun _ hb => agreesWith_of_mem_choice (hl hb)) ha
  have hm : a ∈ insert (goal n) (visibleAttrs n) := hr ha
  rcases Finset.mem_insert.mp hm with he | hv
  · exact Or.inr he
  · obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hv
    change b = c i at hagree
    rw [hagree]
    exact Or.inl (mem_choice c i)

private def avoids {n : ℕ} (k : Fin n) : Attr n → Prop
  | .inl none => False
  | .inl (some i) => i ≠ k
  | .inr (i, _) => i ≠ k

private theorem choice_eq_of_derives_goal {n : ℕ} {c : Fin n → Bool} {L : Finset (Attr n)}
    (hsub : L ⊆ choice c) (h : Derives (premises n) ⟨L, {goal n}⟩) : L = choice c := by
  refine Finset.Subset.antisymm hsub ?_
  intro a ha
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  by_contra hk
  have hav : ∀ ⦃a⦄, a ∈ L → avoids k a := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hsub ha)
    change i ≠ k
    intro he
    subst i
    exact hk ha
  have hP : ∀ f ∈ premises n, Respects (avoids k) f :=
    premises_respect (fun _ _ hi => hi) (fun hmarkers => hmarkers k rfl)
  exact derives_respects hP h hav (Finset.mem_singleton_self (goal n))

private theorem exists_cover_rule {n : ℕ} {G : Finset (FD (Attr n))}
    (hG : IsCover (premises n) (retained n) G) (c : Fin n → Bool) :
    ∃ f ∈ G, f.lhs = choice c ∧ goal n ∈ f.rhs := by
  by_contra hn
  have hs : {goal n} ⊆ retained n :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self (goal n) (visibleAttrs n))
  have hg : Derives G ⟨choice c, {goal n}⟩ :=
    (hG.2 ⟨choice c, {goal n}⟩ (choice_subset_retained c) hs).mpr (derives_goal c)
  have hstable : ∀ f ∈ G, Respects (fun a => a ∈ choice c) f := by
    intro f hf hl a ha
    obtain ⟨hlS, hrS⟩ := hG.1 f hf
    have hd : Derives (premises n) f := (hG.2 f hlS hrS).mp (Derives.mem hf)
    rcases right_side_choice_or_goal hd hl hrS ha with hc | he
    · exact hc
    · subst a
      have hgoal := hd.decompose (Finset.singleton_subset_iff.mpr ha)
      exact (hn ⟨f, hf, choice_eq_of_derives_goal hl hgoal, ha⟩).elim
  exact goal_not_mem_choice c
    (derives_respects hstable hg (fun _ ha => ha) (Finset.mem_singleton_self (goal n)))

/-- The original FD set uses at most two rules per index plus one final rule. -/
theorem premises_card_le (n : ℕ) : (premises n).card ≤ 2 * n + 1 := by
  calc
    (premises n).card ≤ (links n).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin n × Bool)).card + 1 :=
      Nat.add_le_add_right Finset.card_image_le 1
    _ = 2 * n + 1 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        Nat.mul_comm n 2]

/-- Every FD set over the retained attributes that agrees with `premises n` on derivability
of every FD over those attributes has at least `2 ^ n` elements.
Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 11.11, p. 267;
the explicit witness is derived here. -/
theorem card_cover_ge {n : ℕ} {G : Finset (FD (Attr n))}
    (hG : IsCover (premises n) (retained n) G) : 2 ^ n ≤ G.card := by
  classical
  let pick (c : Fin n → Bool) := Classical.choose (exists_cover_rule hG c)
  have hPick (c : Fin n → Bool) : pick c ∈ G ∧ (pick c).lhs = choice c := by
    obtain ⟨hm, he, _⟩ := Classical.choose_spec (exists_cover_rule hG c)
    exact ⟨hm, he⟩
  have hi : Function.Injective pick := by
    intro c d he
    apply choice_injective n
    calc
      choice c = (pick c).lhs := (hPick c).2.symm
      _ = (pick d).lhs := congrArg FD.lhs he
      _ = choice d := (hPick d).2
  have hn : (Finset.univ : Finset (Fin n → Bool)).card ≤ G.card :=
    Finset.card_le_card_of_injOn pick (fun c _ => (hPick c).1) (fun _ _ _ _ h => hi h)
  rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_bool] at hn
  exact hn

end Cslib.Databases.FDProjectionCover
