/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.NormalForms
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

/-!
# Lower bounds for covers of projected functional dependencies

Keep one goal attribute and two choice attributes per index, and hide one marker per index.
Either choice at an index determines its marker. All markers together determine the goal.
After projection, each selection of one choice per index requires its own dependency.
Covers of the projection are stated with `projectFDs` and `Equivalent` from
`CSLibExt.Databases.NormalForms`.

## References

* [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
  (Exercise 11.11)][abiteboul1995foundations].
-/

@[expose] public section

namespace Cslib.Databases.FDProjectionCover

/-- **Attributes of the projection construction.** For $n \ge 0$, the attributes are a goal
attribute $g$, a marker attribute $m_i$ for each index $i \in \{0, \dots, n-1\}$, and two choice
attributes $v_{i,0}$ and $v_{i,1}$ for each index $i$.

Source: derived here. -/
abbrev Attr (n : ℕ) := Option (Fin n) ⊕ (Fin n × Bool)

/-- **Goal attribute.** For $n \ge 0$, the goal attribute $g$ of the projection construction on
$n$ indices, whose attributes are $g$, the markers $m_i$ and the choice attributes $v_{i,0}$ and
$v_{i,1}$ for $i \in \{0, \dots, n-1\}$.

Source: derived here. -/
abbrev goal (n : ℕ) : Attr n := Sum.inl none

/-- **Marker attributes.** For an index $i \in \{0, \dots, n-1\}$, the marker attribute $m_i$ of
the projection construction on $n$ indices. The markers are the attributes that the projection
hides.

Source: derived here. -/
abbrev marker {n : ℕ} (i : Fin n) : Attr n := Sum.inl (some i)

/-- **Choice attributes.** For an index $i \in \{0, \dots, n-1\}$ and $b \in \{0, 1\}$, the choice
attribute $v_{i,b}$ of the projection construction on $n$ indices. Both choice attributes at every
index are kept by the projection.

Source: derived here. -/
abbrev visible {n : ℕ} (i : Fin n) (b : Bool) : Attr n := Sum.inr (i, b)

/-- **The set of markers.** For $n \ge 0$, the set $\{m_0, \dots, m_{n-1}\}$ of all marker
attributes of the projection construction on $n$ indices.

Source: derived here. -/
def markers (n : ℕ) : Finset (Attr n) := Finset.univ.image marker

/-- **A choice determines its marker.** For an index $i \in \{0, \dots, n-1\}$ and
$b \in \{0, 1\}$, the functional dependency $\{v_{i,b}\} \to \{m_i\}$ from the choice attribute
$v_{i,b}$ to the marker $m_i$.

Source: derived here. -/
def link {n : ℕ} (i : Fin n) (b : Bool) : FD (Attr n) := ⟨{visible i b}, {marker i}⟩

/-- **The markers determine the goal.** For $n \ge 0$, the functional dependency
$\{m_0, \dots, m_{n-1}\} \to \{g\}$ from the set of all markers to the goal attribute; for $n = 0$
its left side is empty.

Source: derived here. -/
def finish (n : ℕ) : FD (Attr n) := ⟨markers n, {goal n}⟩

/-- **The choice-to-marker dependencies.** For $n \ge 0$, the set of the $2n$ functional
dependencies $\{v_{i,b}\} \to \{m_i\}$ for $i \in \{0, \dots, n-1\}$ and $b \in \{0, 1\}$.

Source: derived here. -/
def links (n : ℕ) : Finset (FD (Attr n)) :=
  Finset.univ.image fun p : Fin n × Bool => link p.1 p.2

/-- **Dependencies of the projection construction.** For $n \ge 0$, the set $F_n$ of functional
dependencies made of $\{v_{i,b}\} \to \{m_i\}$ for $i \in \{0, \dots, n-1\}$ and $b \in \{0, 1\}$,
together with $\{m_0, \dots, m_{n-1}\} \to \{g\}$.

Source: derived here, for [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*,
Addison-Wesley, 1995 (Exercise 11.11, p. 267)][abiteboul1995foundations]. -/
def premises (n : ℕ) : Finset (FD (Attr n)) := insert (finish n) (links n)

/-- **The set of choice attributes.** For $n \ge 0$, the set of the $2n$ choice attributes
$v_{i,b}$, for $i \in \{0, \dots, n-1\}$ and $b \in \{0, 1\}$, without the goal.

Source: derived here. -/
def visibleAttrs (n : ℕ) : Finset (Attr n) :=
  Finset.univ.image fun p : Fin n × Bool => visible p.1 p.2

/-- **Retained attributes.** For $n \ge 0$, the set $S_n$ of the attributes onto which the
dependencies of the projection construction are projected: the goal $g$ and the $2n$ choice
attributes $v_{i,b}$, without the markers $m_i$.

Source: derived here. -/
def retained (n : ℕ) : Finset (Attr n) := insert (goal n) (visibleAttrs n)

private theorem derives_of_forall {A : Type*} [DecidableEq A] {F H : Finset (FD A)}
    (hH : ∀ g ∈ F, Derives H g) : ∀ {f : FD A}, Derives F f → Derives H f
  | _, .mem h => hH _ h
  | _, .refl h => .refl h
  | _, .augment Z h => .augment Z (derives_of_forall hH h)
  | _, .trans h₁ h₂ => .trans (derives_of_forall hH h₁) (derives_of_forall hH h₂)

/-- A set of dependencies over `S` equivalent to the projection of `F` onto `S` derives exactly
the dependencies over `S` that `F` derives. -/
private theorem derives_iff_of_equivalent {A : Type*} [Fintype A] [DecidableEq A]
    {F G : Finset (FD A)} {S : Finset A} (hE : Equivalent G (projectFDs F S)) {g : FD A}
    (hl : g.lhs ⊆ S) (hr : g.rhs ⊆ S) : Derives G g ↔ Derives F g := by
  constructor
  · refine derives_of_forall fun g' hg' => derives_of_forall (fun p hp => ?_) (hE.2 g' hg')
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hq).2
  · intro h
    refine hE.1 g (Finset.mem_image.mpr ⟨(g.lhs, g.rhs), Finset.mem_filter.mpr ⟨?_, h⟩, rfl⟩)
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hl, Finset.mem_powerset.mpr hr⟩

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
    (hS : ∀ g ∈ G, g.lhs ⊆ retained n ∧ g.rhs ⊆ retained n)
    (hE : Equivalent G (projectFDs (premises n) (retained n))) (c : Fin n → Bool) :
    ∃ f ∈ G, f.lhs = choice c ∧ goal n ∈ f.rhs := by
  by_contra hn
  have hs : {goal n} ⊆ retained n :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self (goal n) (visibleAttrs n))
  have hg : Derives G ⟨choice c, {goal n}⟩ :=
    (derives_iff_of_equivalent hE (g := ⟨choice c, {goal n}⟩) (choice_subset_retained c)
      hs).mpr (derives_goal c)
  have hstable : ∀ f ∈ G, Respects (fun a => a ∈ choice c) f := by
    intro f hf hl a ha
    obtain ⟨hlS, hrS⟩ := hS f hf
    have hd : Derives (premises n) f := (derives_iff_of_equivalent hE hlS hrS).mp (Derives.mem hf)
    rcases right_side_choice_or_goal hd hl hrS ha with hc | he
    · exact hc
    · subst a
      have hgoal := hd.decompose (Finset.singleton_subset_iff.mpr ha)
      exact (hn ⟨f, hf, choice_eq_of_derives_goal hl hgoal, ha⟩).elim
  exact goal_not_mem_choice c
    (derives_respects hstable hg (fun _ ha => ha) (Finset.mem_singleton_self (goal n)))

/-- **At most $2n + 1$ dependencies.** For $n \ge 0$, the set $F_n$ of functional dependencies of
the projection construction, made of $\{v_{i,b}\} \to \{m_i\}$ for $i \in \{0, \dots, n-1\}$ and
$b \in \{0, 1\}$ together with $\{m_0, \dots, m_{n-1}\} \to \{g\}$, has at most $2n + 1$ elements.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Exercise 11.11, p. 267)][abiteboul1995foundations]; the construction is derived here. -/
theorem premises_card_le (n : ℕ) : (premises n).card ≤ 2 * n + 1 := by
  calc
    (premises n).card ≤ (links n).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin n × Bool)).card + 1 :=
      Nat.add_le_add_right Finset.card_image_le 1
    _ = 2 * n + 1 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        Nat.mul_comm n 2]

/-- **Covers of a projection of dependencies can be exponentially large.** For $n \ge 0$, take the
attributes $g$, $m_i$, $v_{i,0}$ and $v_{i,1}$ for $i \in \{0, \dots, n-1\}$, the set $F_n$ of the
functional dependencies $\{v_{i,b}\} \to \{m_i\}$ ($b \in \{0, 1\}$) and
$\{m_0, \dots, m_{n-1}\} \to \{g\}$, and the set $S_n$ of the attributes $g$ and $v_{i,b}$. Let $G$
be a finite set of functional dependencies $X \to Y$ with $X, Y \subseteq S_n$ that is equivalent to
the projection of $F_n$ onto $S_n$, the set of all dependencies $X \to Y$ with $X, Y \subseteq S_n$
derivable from $F_n$ by Armstrong's axioms: each of the two sets derives every dependency of the
other. Then $G$ has at least $2^n$ elements.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Exercise 11.11, p. 267)][abiteboul1995foundations]; the construction is derived here. -/
theorem card_cover_ge {n : ℕ} {G : Finset (FD (Attr n))}
    (hS : ∀ g ∈ G, g.lhs ⊆ retained n ∧ g.rhs ⊆ retained n)
    (hE : Equivalent G (projectFDs (premises n) (retained n))) : 2 ^ n ≤ G.card := by
  classical
  let pick (c : Fin n → Bool) := Classical.choose (exists_cover_rule hS hE c)
  have hPick (c : Fin n → Bool) : pick c ∈ G ∧ (pick c).lhs = choice c := by
    obtain ⟨hm, he, _⟩ := Classical.choose_spec (exists_cover_rule hS hE c)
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
