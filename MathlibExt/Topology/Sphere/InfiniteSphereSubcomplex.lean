/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sphere.HemisphericalLimit
public import MathlibExt.Topology.CWComplex.SubcomplexLattice
public import Mathlib.Tactic

/-! # Classifying subcomplexes in the equatorial filtration -/

public noncomputable section

open Topology Set Function

namespace EquatorialSphere
attribute [local instance] decomposition
local notation "SphereSet" => (univ : Set limit)
local notation "Sub" => Topology.CWComplex.Subcomplex SphereSet
local notation "cell" => Topology.CWComplex.openCell (C:=SphereSet)
/-- Normal forms of the subcomplexes of the hemispherical structure: empty, the whole space, or a
last occupied dimension $n$ together with both $n$-cells (`none`) or one of them (`some b`). -/
inductive Profile
  | empty
  | whole
  | last (dimension : ℕ) (side : Option Bool)
  deriving DecidableEq

/-- The set described by a profile: empty, all of `limit`, the sphere $S^n$, or the closed
hemisphere `hemisphere n b`. -/
@[expose]
def Profile.carrier : Profile → Set limit
  | .empty => ∅
  | .whole => univ
  | .last n none => range (stage n)
  | .last n (some b) => hemisphere n b

private def selected (d : Option Bool) (b : Bool) : Prop :=
  d = none ∨ d = some b

private def allows : Profile → ℕ → Bool → Prop
  | .empty, _, _ => False
  | .whole, _, _ => True
  | .last n d, m, b => m < n ∨ m = n ∧ selected d b

private lemma some_side (d : Option Bool) : ∃ b, selected d b := by
  cases d with
  | none => exact ⟨false, .inl rfl⟩
  | some b => exact ⟨b, .inr rfl⟩

private lemma all_points (p : limit) : ∃ n b, p ∈ cell n (index n b) := by
  have h : p ∈ ⋃ n, ⋃ j : Topology.CWComplex.cell SphereSet n, cell n j :=
    (Topology.CWComplex.iUnion_openCell_eq_complex (C := SphereSet)).symm ▸ mem_univ _
  obtain ⟨n, hn⟩ := mem_iUnion.mp h; obtain ⟨j, hj⟩ := mem_iUnion.mp hn
  obtain ⟨b, rfl⟩ := (index n).surjective j; exact ⟨n, b, hj⟩

private lemma occurs_iff (A : Sub) {m : ℕ} {b : Bool} {p : limit}
    (h : p ∈ cell m (index m b)) : index m b ∈ A.I m ↔ p ∈ A := by
  constructor
  · exact fun k ↦ A.openCell_subset_of_mem k h
  · intro hp; by_contra k
    exact (A.disjoint_openCell_subcomplex_of_notMem k).notMem_of_mem_left h hp

private lemma stage_level {m n : ℕ} {b : Bool} {p : limit} (h : p ∈ cell m (index m b)) :
    p ∈ range (stage n) ↔ m ≤ n := by
  have hs := (open_cell_member ..).mp h; constructor
  · intro hn; by_contra bad
    have eq : coordinates p m = 0 := (range_stage ..).mp hn m (lt_of_not_ge bad)
    cases b <;> have e := hs.2 <;> simp [eq] at e
  · intro le; apply (range_stage ..).mpr; intro i hi
    exact (range_stage ..).mp hs.1 i (lt_of_le_of_lt le hi)

private lemma hemi_level {m n : ℕ} {b : Bool} (c : Bool) {p : limit}
    (h : p ∈ cell m (index m b)) : p ∈ hemisphere n c ↔ m < n ∨ m = n ∧ b = c := by
  have hs := (open_cell_member ..).mp h; rw [← closed_cell, closed_cell_member]
  constructor
  · rintro ⟨hn, sg⟩; rcases lt_or_eq_of_le ((stage_level h).mp hn) with l | r
    · exact .inl l
    · subst n; right; refine ⟨rfl, ?_⟩
      cases b <;> cases c <;>
        first
        | rfl
        |
          exact
            (not_lt_of_ge (show 0 ≤ coordinates p m from sg)
                (show coordinates p m < 0 from hs.2)).elim
        |
          exact
            (not_lt_of_ge (show coordinates p m ≤ 0 from sg)
                (show 0 < coordinates p m from hs.2)).elim
  · rintro (l | ⟨rfl, rfl⟩)
    · exact
        (closed_cell_member ..).mp ((closed_cell ..).symm ▸ lower_hemisphere l c hs.1)
    · exact ⟨hs.1, by cases b <;> exact le_of_lt hs.2⟩

private lemma on_cell (u : Profile) {n : ℕ} {b : Bool} {p : limit}
    (hp : p ∈ cell n (index n b)) : p ∈ u.carrier ↔ allows u n b := by
  cases u with
  | empty => rfl
  | whole => exact iff_of_true (mem_univ _) trivial
  | last m d =>
    cases d with
    | none =>
      change p ∈ range (stage m) ↔ _; rw [stage_level hp]
      simp [allows, selected, le_iff_lt_or_eq]
    | some c =>
      change p ∈ hemisphere m c ↔ _; rw [hemi_level c hp]
      simp [allows, selected, eq_comm]

private lemma carrier_closed (u : Profile) : IsClosed u.carrier := by
  cases u with
  | empty => exact isClosed_empty
  | whole => exact isClosed_univ
  | last m d =>
    cases d with
    | none => exact (stage_embedding m).isClosed_range
    | some c =>
      change IsClosed (hemisphere m c); rw [← closed_cell]
      exact Topology.RelCWComplex.isClosed_closedCell

private lemma realization (u : Profile) : ∃! A : Sub, (A : Set limit) = u.carrier := by
  apply (Topology.CWComplex.existsUnique_subcomplex_iff _).mpr
  refine ⟨carrier_closed u, ?_⟩; intro n j ⟨p, hu, hj⟩ q hq
  obtain ⟨b, rfl⟩ := (index n).surjective j
  exact (on_cell u hq).mpr ((on_cell u hj).mp hu)

private def realize (u : Profile) : Sub :=
  (realization u).choose

private lemma realize_carrier (u : Profile) : (realize u : Set limit) = u.carrier :=
  (realization u).choose_spec.1

private lemma labels (u : Profile) (m : ℕ) (b : Bool) :
    index m b ∈ (realize u).I m ↔ allows u m b := by
  obtain ⟨p, h⟩ :=
    Topology.RelCWComplex.openCell_nonempty (C := SphereSet) m (index m b)
  rw [occurs_iff _ h]; change p ∈ (realize u : Set limit) ↔ _; rw [realize_carrier]
  exact on_cell u h

-- A subcomplex containing one open hemisphere contains its entire closed hemisphere.
private lemma consequence (A : Sub) {m n : ℕ} {c : Bool} (h : m < n)
    (key : index n c ∈ A.I n) (b : Bool) : index m b ∈ A.I m := by
  obtain ⟨p, hp⟩ :=
    Topology.RelCWComplex.openCell_nonempty (C := SphereSet) m (index m b)
  apply (occurs_iff _ hp).mpr; apply A.closedCell_subset_of_mem key; rw [closed_cell]
  exact lower_hemisphere h c ((open_cell_member ..).mp hp).1

private lemma equal_of_labels {A B : Sub}
    (h : ∀ n b, index n b ∈ A.I n ↔ index n b ∈ B.I n) : A = B := by
  apply SetLike.ext
  intro z; obtain ⟨n, b, hz⟩ := all_points z; rw [← occurs_iff A hz, ← occurs_iff B hz]
  exact h n b

private lemma patterns {d e : Option Bool} (h : ∀ b, selected d b ↔ selected e b) :
    d = e := by
  have t := h true; have f := h false
  cases d <;> cases e <;> simp_all [selected]

private lemma profile_inj {u v : Profile} (h : ∀ n b, allows u n b ↔ allows v n b) :
    u = v := by
  have finite_eq {n m : ℕ} {d e : Option Bool}
    (hh : ∀ a b, allows (.last n d) a b ↔ allows (.last m e) a b) : n = m ∧ d = e := by
    obtain ⟨i, hi⟩ := some_side d; obtain ⟨j, hj⟩ := some_side e
    have x : allows (.last m e) n i := (hh n i).mp (.inr ⟨rfl, hi⟩)
    have y : allows (.last n d) m j := (hh m j).mpr (.inr ⟨rfl, hj⟩)
    change _ ∨ _ at x y
    have eq : n = m := by rcases x with x | ⟨x, _⟩ <;> rcases y with y | ⟨y, _⟩ <;> omega
    subst m; refine ⟨rfl, patterns (fun b ↦ ?_)⟩; simpa [allows] using hh n b
  have has (n : ℕ) (d : Option Bool) : ∃ b, allows (.last n d) n b := by
    obtain ⟨b, h⟩ := some_side d; exact ⟨b, .inr ⟨rfl, h⟩⟩
  cases u <;> cases v
  · rfl
  · exact ((h 0 true).mpr trivial).elim
  · rename_i n d; obtain ⟨b, k⟩ := has n d; exact ((h n b).mpr k).elim
  · exact ((h 0 true).mp trivial).elim
  · rfl
  · rename_i n d; have k := (h (n + 1) true).mp trivial; simp [allows] at k
  · rename_i n d; obtain ⟨b, k⟩ := has n d; exact ((h n b).mp k).elim
  · rename_i n d; have k := (h (n + 1) true).mpr trivial; simp [allows] at k
  · obtain ⟨rfl, rfl⟩ := finite_eq h; rfl

private lemma realizes_inj : Injective realize := by
  intro u v e; apply profile_inj
  intro n b; rw [← labels, ← labels, e]

-- An unbounded family forces every cell. Otherwise choose the largest occupied dimension.
private lemma realizes_onto : Surjective realize := by
  classical
  intro A; let occupied (n : ℕ) : Prop := ∃ b, index n b ∈ A.I n
  by_cases any : ∃ n, occupied n
  · by_cases bounded : ∃ k, ∀ n, occupied n → n ≤ k
    · obtain ⟨k, bound⟩ := bounded; let n := Nat.findGreatest occupied k
      obtain ⟨a, ha⟩ := any
      have hn : occupied n := Nat.findGreatest_spec (bound _ ha) ha
      have maxm {m : ℕ} (hm : occupied m) : m ≤ n := Nat.le_findGreatest (bound _ hm) hm
      obtain ⟨b, hb⟩ := hn
      let d : Option Bool := if index n (!b) ∈ A.I n then none else some b
      have top (c : Bool) : selected d c ↔ index n c ∈ A.I n := by
        by_cases other : index n (!b) ∈ A.I n <;> cases b <;> cases c <;>
          simp_all [d, selected]
      refine ⟨.last n d, equal_of_labels (fun m c ↦ ?_)⟩; rw [labels]; constructor
      · rintro (l | ⟨rfl, sel⟩)
        · exact consequence A l hb c
        · exact (top c).mp sel
      · intro sel; rcases lt_or_eq_of_le (maxm ⟨c, sel⟩) with l | rfl
        · exact .inl l
        · exact .inr ⟨rfl, (top c).mpr sel⟩
    · refine ⟨.whole, equal_of_labels (fun n b ↦ ?_)⟩; rw [labels]; push Not at bounded
      obtain ⟨m, ⟨c, hc⟩, hm⟩ := bounded n
      exact iff_of_true trivial (consequence A hm hc b)
  · refine ⟨.empty, equal_of_labels (fun n b ↦ ?_)⟩; rw [labels]
    exact iff_of_false id (fun e ↦ any ⟨n, b, e⟩)

/-- The bijection from profiles to subcomplexes of the hemispherical structure; the subcomplex of
a profile has carrier `Profile.carrier`. -/
def classification : Profile ≃ Sub :=
  Equiv.ofBijective realize ⟨realizes_inj, realizes_onto⟩

lemma classification_carrier (u : Profile) :
    (classification u : Set limit) = u.carrier :=
  realize_carrier u

lemma unique_profile (A : Sub) : ∃! u : Profile, (A : Set limit) = u.carrier := by
  refine ⟨classification.symm A, ?_, ?_⟩
  · change (A : Set limit) = (classification.symm A).carrier
    rw [← classification_carrier, classification.apply_symm_apply]
  · intro v e; apply classification.injective; rw [classification.apply_symm_apply]
    apply SetLike.coe_injective; exact (classification_carrier v).trans e.symm

/-- **All subcomplexes of the infinite sphere with its hemispherical cells.**

A subset of $S^\infty$ is the underlying set of a subcomplex of the hemispherical CW structure
if and only if it is empty, is the whole infinite sphere, is one of the finite equatorial
spheres $S^n$, or is one of the two closed hemispheres of a finite $S^n$. Here $n$ may be
zero: the two closed zero-dimensional hemispheres are the individual vertices.

Source: Posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, Chapter 0, Exercise 15, printed p. 19, for the
cell structure on printed p. 7. -/
lemma subcomplex_carriers (A : Set limit) :
    (∃ B : Sub, (B : Set limit) = A) ↔
      A = ∅ ∨ A = univ ∨ (∃ n, A = range (stage n)) ∨ ∃ n b, A = hemisphere n b := by
  constructor
  · rintro ⟨B, rfl⟩; obtain ⟨u, e, _⟩ := unique_profile B; rw [e]
    cases u with
    | empty => exact .inl rfl
    | whole => exact .inr (.inl rfl)
    | last n d =>
      cases d with
      | none => exact .inr (.inr (.inl ⟨n, rfl⟩))
      | some b => exact .inr (.inr (.inr ⟨n, b, rfl⟩))
  · rintro (rfl | rfl | ⟨n, rfl⟩ | ⟨n, b, rfl⟩)
    · exact ⟨classification .empty, classification_carrier .empty⟩
    · exact ⟨classification .whole, classification_carrier .whole⟩
    · exact ⟨classification (.last n none), classification_carrier (.last n none)⟩
    · exact
        ⟨classification (.last n (some b)), classification_carrier (.last n (some b))⟩

/-- The containment order on profiles. The empty profile lies below every profile and every profile
lies below the whole space. Otherwise a smaller last dimension lies below a larger one; at
equal last dimension a profile lies below itself and below the full sphere. -/
@[expose]
def Profile.Below : Profile → Profile → Prop
  | .empty, _ => True
  | _, .whole => True
  | .last n d, .last m e => n < m ∨ n = m ∧ (e = none ∨ d = e)
  | _, _ => False

private lemma selection_mono :
    ∀ d e : Option Bool, (∀ b, selected d b → selected e b) ↔ e = none ∨ d = e := by
  unfold selected; decide

private lemma below_test (u v : Profile) :
    u.Below v ↔ ∀ n b, allows u n b → allows v n b := by
  cases u with
  | empty => simp [Profile.Below, allows]
  | whole =>
    cases v with
    | whole => simp [Profile.Below, allows]
    | empty => simp [Profile.Below, allows]
    | last m d =>
      refine iff_of_false id (fun h ↦ ?_); have e := h (m + 1) true trivial
      simp [allows] at e
  | last n d =>
    cases v with
    | empty =>
      obtain ⟨b, sel⟩ := some_side d
      exact iff_of_false id (fun h ↦ h n b (.inr ⟨rfl, sel⟩))
    | whole => simp [Profile.Below, allows]
    | last m e =>
      change (n < m ∨ n = m ∧ (e = none ∨ d = e)) ↔ _; constructor
      · intro cmp j b hj; rcases hj with lt | ⟨rfl, hb⟩ <;> rcases cmp with l | ⟨rfl, hc⟩
        · exact .inl (lt_trans lt l)
        · exact .inl lt
        · exact .inl l
        · exact .inr ⟨rfl, (selection_mono d e).mpr hc _ hb⟩
      · intro h; obtain ⟨b, hb⟩ := some_side d
        rcases h n b (.inr ⟨rfl, hb⟩) with l | ⟨eq, _⟩
        · exact .inl l
        · subst m; right
          refine ⟨rfl, (selection_mono ..).mp ?_⟩; intro i hi
          rcases h n i (.inr ⟨rfl, hi⟩) with l | ⟨_, sel⟩
          · exact (lt_irrefl _ l).elim
          · exact sel

/-- **Inclusion among the subcomplexes of the infinite sphere.**

In the classification by empty set, whole space and nonempty finite profiles, the empty set is
below everything and everything is below the whole space. Between finite profiles, the
lower-dimensional one is contained in the higher-dimensional one. At equal dimension there is
containment exactly when the larger profile is the entire sphere at that stage or the two
profiles agree. There are no other inclusions.

Source: Derived here from the subcomplex enumeration posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, Chapter 0, Exercise 15, printed p. 19, using the
hemispherical cells on printed p. 7. -/
lemma classification_le (u v : Profile) :
    classification u ≤ classification v ↔ u.Below v := by
  rw [below_test]; constructor
  · intro h n b hb
    obtain ⟨p, hp⟩ :=
      Topology.RelCWComplex.openCell_nonempty (C := SphereSet) n (index n b)
    apply (on_cell v hp).mp; rw [← classification_carrier]; apply h
    change p ∈ (classification u : Set limit); rw [classification_carrier]
    exact (on_cell u hp).mpr hb
  · intro h z hz; obtain ⟨n, b, hz'⟩ := all_points z
    change z ∈ (classification u : Set limit) at hz
    change z ∈ (classification v : Set limit); rw [classification_carrier] at hz ⊢
    exact (on_cell v hz').mpr (h n b ((on_cell u hz').mp hz))

lemma sphere_profile (n : ℕ) :
    classification (.last n none) = Topology.CWComplex.skeleton SphereSet n := by
  apply SetLike.coe_injective; rw [classification_carrier, skeleton_stage]; rfl

private def finiteProfile (n : ℕ) : Option (Fin (n + 1) × Option Bool) → Profile
  | none => .empty
  | some (j, d) => .last j.val d

private lemma finiteProfile_inj (n : ℕ) : Injective (finiteProfile n) := by
  rintro (_ | ⟨i, d⟩) (_ | ⟨j, e⟩) h <;> simp_all [finiteProfile, Fin.ext_iff]

private lemma bounded_profile (n : ℕ) (u : Profile) :
    u.Below (.last n none) ↔ u ∈ range (finiteProfile n) := by
  constructor
  · intro h
    cases u with
    | empty => exact ⟨none, rfl⟩
    | whole => exact h.elim
    | last m d =>
      have le : m ≤ n := h.elim (fun l ↦ l.le) (fun e ↦ e.1.le)
      exact ⟨some (⟨m, Nat.lt_succ_of_le le⟩, d), rfl⟩
  · rintro ⟨_ | ⟨i, d⟩, rfl⟩
    · exact trivial
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with h | h
      · exact .inl h
      · exact .inr ⟨h, .inl rfl⟩

private def bounded_map (n : ℕ) (u : Option (Fin (n + 1) × Option Bool)) :
    { B : Sub // B ≤ Topology.CWComplex.skeleton SphereSet n } :=
  ⟨classification (finiteProfile n u), by
    rw [← sphere_profile, classification_le]
    exact (bounded_profile ..).mpr ⟨u, rfl⟩⟩

/-- The bijection from `Option (Fin (n + 1) × Option Bool)` to the subcomplexes contained in the
$n$-skeleton: `none` gives the empty subcomplex and `some (j, d)` the subcomplex with profile
`.last j d`. -/
def boundedClassification (n : ℕ) :
    Option (Fin (n + 1) × Option Bool) ≃
      { B : Sub // B ≤ Topology.CWComplex.skeleton SphereSet n } :=
  Equiv.ofBijective (bounded_map n)
    (by
      constructor
      · intro u v e
        exact finiteProfile_inj n (classification.injective (congrArg Subtype.val e))
      · rintro ⟨B, hB⟩; obtain ⟨u, rfl⟩ := classification.surjective B
        rw [← sphere_profile, classification_le] at hB
        obtain ⟨v, rfl⟩ := (bounded_profile ..).mp hB; exact ⟨v, rfl⟩)

/-- **Counting subcomplexes contained in a finite equatorial sphere.**

In the hemispherical CW structure on $S^\infty$, exactly $1+3(n+1)$ subcomplexes are contained
in its $n$-skeleton, for each $n\geq0$. For $n=0$ the count includes the empty subcomplex,
both individual vertices and their union.

Source: Derived here from the subcomplex enumeration posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, Chapter 0, Exercise 15, printed p. 19, using the
hemispherical cells on printed p. 7. -/
lemma finite_stage_count (n : ℕ) :
    Nat.card { B : Sub // B ≤ Topology.CWComplex.skeleton SphereSet n } =
      1 + 3 * (n + 1) := by
  rw [Nat.card_congr (boundedClassification n).symm, Nat.card_eq_fintype_card]; simp
  ring

lemma bounded_empty (n : ℕ) : ((boundedClassification n none).val : Set limit) = ∅ :=
  classification_carrier .empty

lemma bounded_nonempty (n : ℕ) (j : Fin (n + 1)) (d : Option Bool) :
    ((boundedClassification n (some (j, d))).val : Set limit) =
      (Profile.last j.val d).carrier :=
  classification_carrier _

/-- **Unbounded cell dimensions force the entire infinite sphere.**

A subcomplex of the hemispherical CW structure on $S^\infty$ is the whole sphere if and only
if for every natural number $k$ it includes at least one of the two cells in some dimension
strictly greater than $k$.

Source: Derived here from the subcomplex enumeration posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, Chapter 0, Exercise 15, printed p. 19, using the
hemispherical cells on printed p. 7. -/
lemma unbounded_cells (A : Sub) : (A : Set limit) = univ ↔
    ∀ k : ℕ, ∃ n > k, ∃ b : Bool, index n b ∈ A.I n := by
  constructor
  · intro h k
    obtain ⟨p, hp⟩ := Topology.RelCWComplex.openCell_nonempty (C := SphereSet) (k + 1)
      (index (k + 1) true)
    refine ⟨k + 1, Nat.lt_succ_self k, true, (occurs_iff A hp).mpr ?_⟩
    change p ∈ (A : Set limit); rw [h]; exact mem_univ p
  · intro h; apply eq_univ_of_forall; intro p
    obtain ⟨m, b, hp⟩ := all_points p
    obtain ⟨n, hn, c, hc⟩ := h m
    exact (occurs_iff A hp).mp (consequence A hn hc b)

end EquatorialSphere
