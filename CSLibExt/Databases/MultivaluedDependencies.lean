/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.NormalForms

/-!
# Multivalued and join dependencies

Relations are those of `RelationalAlgebra` (finite sets of tuples `A → Option D`), and joins of
projections are `joinProjections` from `NormalForms`.

* `JD`: a join dependency `⋈[X₁, …, Xₙ]`, given by its list of schemes. It holds in a relation `r`
  when `r` is the join of its projections onto the schemes (`JD.HoldsIn`).
* `MVD`: a multivalued dependency `X ↠ Y`. Over a schema `U` it is the binary join dependency
  `⋈[X ∪ Y, X ∪ (U \ Y)]` (`MVD.toJD`, `MVD.HoldsIn`), as in Abiteboul–Hull–Vianu,
  Definition 8.3.2. `MVD.holdsIn_iff_exchange`: in a relation over `U`, `X ↠ Y` holds if and only
  if for any two tuples that agree on `X` some tuple of the relation agrees with the first on
  `X ∪ Y` and with the second on `U \ Y`.
* `join_project_eq_iff_mvd`: a relation is the join of its projections onto `R₁` and `R₂` if and
  only if `R₁ ∩ R₂ ↠ R₁` holds in it over `R₁ ∪ R₂`. `losslessJoin_iff_mvd` is the version for
  the relations satisfying a set of functional dependencies, and, with `losslessJoin_iff`, this
  is Abiteboul–Hull–Vianu, Proposition 8.3.3.
* `MVD.holdsIn_of_holdsIn_fd`: a functional dependency `X → Y` implies `X ↠ Y` (rule FMVD1).
  `MVD.holdsIn_of_rhs_subset` and `MVD.holdsIn_of_union_eq`: the trivial multivalued
  dependencies; `MVD.holdsIn_compl`: complementation (rule MVD0).
* `MVD.holdsIn_augment`: augmentation (rule MVD2), `X ↠ Y` gives `X ∪ Z ↠ Y ∪ Z`.
  `MVD.holdsIn_trans`: transitivity (rule MVD3), `X ↠ Y` and `Y ↠ Z` give `X ↠ Z \ Y`.
  They prove the soundness of these two rules of Abiteboul–Hull–Vianu, Section 8.3.
* `FD.holdsIn_interaction`: interaction (rule FMVD2), `X ↠ Y` and `X ∪ Y → Z` give `X → Z \ Y`.
* `ImpliesFD`, `ImpliesJD`: logical implication by a set of functional and join dependencies,
  relative to the relations over `U` with values in `D`. `IsFourthNF`: fourth normal form
  (Definition 11.2.2, with the nontriviality condition `X ∪ Y ≠ U` for multivalued
  dependencies). `IsPJNF`: project-join normal form (Exercise 11.6).
* `impliesFD_jds_iff_rhs_subset`: covering join dependencies alone imply exactly the trivial
  functional dependencies when two distinct values are available.
* `isFourthNF_of_bcnf_of_simple_key`: a schema in Boyce–Codd normal form for its functional and
  join dependencies, with a single attribute that determines the schema, is in fourth normal form.
* `IsFourthNF.isBCNF`: with no join dependencies and at least two values, fourth normal form
  implies Boyce–Codd normal form (`IsBCNF`, defined by derivability).

## References

* R. Fagin, *Multivalued dependencies and a new normal form for relational databases*, ACM
  Transactions on Database Systems 2(3), 1977.
* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 8.3 and Section 11.2.
* R. Fagin, _Normal forms and relational database operators_, Proc. ACM SIGMOD 1979.
  (Project-join normal form.)
-/

@[expose] public section

namespace Cslib.Databases

/-- **Join dependency.** A join dependency $\bowtie[X_1, \dots, X_n]$ over a type $A$ of
attributes is given by its list of schemes $X_1, \dots, X_n$, finite sets of attributes. -/
structure JD (A : Type*) where
  /-- The schemes $X_1, \dots, X_n$. -/
  schemes : List (Finset A)
deriving DecidableEq

/-- **Multivalued dependency.** A multivalued dependency $X \twoheadrightarrow Y$ over a type $A$
of attributes consists of two finite sets of attributes: its left side $X$ and its right side
$Y$. -/
structure MVD (A : Type*) where
  /-- The left side $X$. -/
  lhs : Finset A
  /-- The right side $Y$. -/
  rhs : Finset A
deriving DecidableEq

variable {A D : Type*} [Fintype A] [DecidableEq A] [DecidableEq D]

/-- **A join dependency holds in a relation.** The join dependency $\bowtie[X_1, \dots, X_n]$
holds in a finite set $r$ of tuples when $r$ is the natural join of its projections
$\pi_{X_1}(r), \dots, \pi_{X_n}(r)$ (`joinProjections`). -/
def JD.HoldsIn (j : JD A) (r : Finset (Tuple A D)) : Prop := joinProjections j.schemes r = r

omit [Fintype A] in
/-- **The join dependency of a multivalued dependency.** Over a schema $U$, the multivalued
dependency $X \twoheadrightarrow Y$ is the binary join dependency
$\bowtie[X \cup Y, X \cup (U \setminus Y)]$. -/
def MVD.toJD (U : Finset A) (m : MVD A) : JD A := ⟨[m.lhs ∪ m.rhs, m.lhs ∪ (U \ m.rhs)]⟩

/-- A join dependency is **over** the schema `U` when the union of its schemes is `U`
(Abiteboul–Hull–Vianu, Definition 8.3.1). The join dependency with no schemes is over `U`
exactly when `U` is empty. -/
def JD.IsOver (j : JD A) (U : Finset A) : Prop :=
  schemaUnion j.schemes = U

omit [Fintype A] in
/-- The join dependency of a multivalued dependency with both sides in `U` is over `U`. -/
theorem MVD.toJD_isOver {U : Finset A} {m : MVD A} (hl : m.lhs ⊆ U) (hr : m.rhs ⊆ U) :
    (m.toJD U).IsOver U := by
  obtain ⟨X, Y⟩ := m
  unfold JD.IsOver MVD.toJD schemaUnion
  ext a
  simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_union,
    Finset.mem_sdiff]
  constructor
  · rintro ((hx | hy) | hx | ⟨haU, -⟩)
    · exact hl hx
    · exact hr hy
    · exact hl hx
    · exact haU
  · intro haU
    by_cases hy : a ∈ Y
    · exact Or.inl (Or.inr hy)
    · exact Or.inr (Or.inr ⟨haU, hy⟩)

/-- **A multivalued dependency holds in a relation.** Over a schema $U$, the multivalued
dependency $X \twoheadrightarrow Y$ holds in a finite set $r$ of tuples when
$r = \pi_{X \cup Y}(r) \bowtie \pi_{X \cup (U \setminus Y)}(r)$, that is, when the join dependency
$\bowtie[X \cup Y, X \cup (U \setminus Y)]$ holds in $r$ (Abiteboul–Hull–Vianu,
Definition 8.3.2). -/
def MVD.HoldsIn (U : Finset A) (m : MVD A) (r : Finset (Tuple A D)) : Prop :=
  (m.toJD U).HoldsIn r

instance (j : JD A) (r : Finset (Tuple A D)) : Decidable (j.HoldsIn r) := by
  unfold JD.HoldsIn
  infer_instance

instance (U : Finset A) (m : MVD A) (r : Finset (Tuple A D)) :
    Decidable (MVD.HoldsIn U m r) := by
  unfold MVD.HoldsIn JD.HoldsIn
  infer_instance

private theorem mem_project {T : Finset A} {r : Finset (Tuple A D)} {t : Tuple A D} :
    t ∈ project T r ↔ ∃ u ∈ r, u.restrict T = t := by
  simp [project]

private theorem joinProjections_pair (S₁ S₂ : Finset A) (r : Finset (Tuple A D)) :
    joinProjections [S₁, S₂] r = join (project S₁ r) (project S₂ r) := by
  have hnil : joinProjections ([] : List (Finset A)) r = joinUnit D := rfl
  rw [joinProjections_cons, joinProjections_cons, hnil, join_joinUnit]

private theorem mvd_holdsIn_eq_join {U X Y : Finset A} {r : Finset (Tuple A D)} :
    MVD.HoldsIn U ⟨X, Y⟩ r ↔
      join (project (X ∪ Y) r) (project (X ∪ (U \ Y)) r) = r := by
  change joinProjections [X ∪ Y, X ∪ (U \ Y)] r = r ↔
    join (project (X ∪ Y) r) (project (X ∪ (U \ Y)) r) = r
  rw [joinProjections_pair]

/-- **Tuple-exchange form of a multivalued dependency.** Let $r$ be a relation over $U$ and
$X, Y \subseteq U$. Then $X \twoheadrightarrow Y$ holds in $r$ over $U$ if and only if, for all
tuples $t, u \in r$ that agree on $X$, some tuple $w \in r$ agrees with $t$ on $X \cup Y$ and
with $u$ on $U \setminus Y$. -/
theorem MVD.holdsIn_iff_exchange {U X Y : Finset A} {r : Finset (Tuple A D)} (hr : IsOver U r)
    (hX : X ⊆ U) (hY : Y ⊆ U) :
    MVD.HoldsIn U ⟨X, Y⟩ r ↔ ∀ t ∈ r, ∀ u ∈ r, (∀ a ∈ X, t a = u a) →
      ∃ w ∈ r, (∀ a ∈ X ∪ Y, w a = t a) ∧ ∀ a ∈ U \ Y, w a = u a := by
  have hS₁U : X ∪ Y ⊆ U := fun a ha => by
    rcases Finset.mem_union.mp ha with hx | hy
    · exact hX hx
    · exact hY hy
  have hS₂U : X ∪ (U \ Y) ⊆ U := fun a ha => by
    rcases Finset.mem_union.mp ha with hx | haD
    · exact hX hx
    · exact (Finset.mem_sdiff.mp haD).1
  have hU12 : (X ∪ Y) ∪ (X ∪ (U \ Y)) = U := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · rcases h with hx | hy
        · exact hX hx
        · exact hY hy
      · rcases h with hx | ⟨hxU, -⟩
        · exact hX hx
        · exact hxU
    · intro hxU
      by_cases hx : x ∈ X
      · exact Or.inl (Or.inl hx)
      · by_cases hy : x ∈ Y
        · exact Or.inl (Or.inr hy)
        · exact Or.inr (Or.inr ⟨hxU, hy⟩)
  have hI12 : (X ∪ Y) ∩ (X ∪ (U \ Y)) = X := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hx | hy, hx' | ⟨-, hy'⟩⟩
      · exact hx
      · exact hx
      · exact hx'
      · exact absurd hy hy'
    · intro hx
      exact ⟨Or.inl hx, Or.inl hx⟩
  rw [mvd_holdsIn_eq_join]
  constructor
  · intro hjoin t ht u hu hagree
    have htS₁ : (t.restrict (X ∪ Y)).IsOver (X ∪ Y) := (hr t ht).restrict hS₁U
    have huS₂ : (u.restrict (X ∪ (U \ Y))).IsOver (X ∪ (U \ Y)) :=
      (hr u hu).restrict hS₂U
    have hcompat : Tuple.Compatible (t.restrict (X ∪ Y))
        (u.restrict (X ∪ (U \ Y))) := by
      intro a
      by_cases ha₁ : a ∈ X ∪ Y
      · by_cases ha₂ : a ∈ X ∪ (U \ Y)
        · have haX : a ∈ X := hI12 ▸ Finset.mem_inter.mpr ⟨ha₁, ha₂⟩
          refine Or.inr (Or.inr ?_)
          simp only [Tuple.restrict_apply, ha₁, ha₂]
          exact hagree a haX
        · exact Or.inr (Or.inl (by simp [Tuple.restrict_apply, ha₂]))
      · exact Or.inl (by simp [Tuple.restrict_apply, ha₁])
    have hwmem : Tuple.merge (t.restrict (X ∪ Y)) (u.restrict (X ∪ (U \ Y))) ∈ r := by
      have hmem : Tuple.merge (t.restrict (X ∪ Y)) (u.restrict (X ∪ (U \ Y))) ∈
          join (project (X ∪ Y) r) (project (X ∪ (U \ Y)) r) :=
        mem_join.mpr ⟨t.restrict (X ∪ Y), mem_project.mpr ⟨t, ht, rfl⟩,
          u.restrict (X ∪ (U \ Y)), mem_project.mpr ⟨u, hu, rfl⟩, hcompat, rfl⟩
      rwa [hjoin] at hmem
    have hwag1 : ∀ a ∈ X ∪ Y,
        Tuple.merge (t.restrict (X ∪ Y)) (u.restrict (X ∪ (U \ Y))) a = t a := by
      intro a ha
      have h := congrFun (Tuple.restrict_merge_left (u := u.restrict (X ∪ (U \ Y))) htS₁) a
      simpa [ha] using h
    have hwag2 : ∀ a ∈ U \ Y,
        Tuple.merge (t.restrict (X ∪ Y)) (u.restrict (X ∪ (U \ Y))) a = u a := by
      intro a ha
      have ha₂ : a ∈ X ∪ (U \ Y) := Finset.mem_union.mpr (Or.inr ha)
      have h := congrFun (Tuple.restrict_merge_right huS₂ hcompat) a
      simpa [ha₂] using h
    exact ⟨_, hwmem, hwag1, hwag2⟩
  · intro hexch
    ext s
    constructor
    · intro hs
      rw [mem_join_iff (isOver_project hr hS₁U) (isOver_project hr hS₂U)] at hs
      obtain ⟨hsU12, htmem, humem⟩ := hs
      obtain ⟨t, ht, htS⟩ := mem_project.mp htmem
      obtain ⟨u, hu, huS⟩ := mem_project.mp humem
      have hts : ∀ a ∈ X ∪ Y, t a = s a := fun a ha => by
        simpa [ha] using congrFun htS a
      have hus : ∀ a ∈ X ∪ (U \ Y), u a = s a := fun a ha => by
        simpa [ha] using congrFun huS a
      have hagree : ∀ a ∈ X, t a = u a := fun a ha =>
        (hts a (Finset.mem_union.mpr (Or.inl ha))).trans
          (hus a (Finset.mem_union.mpr (Or.inl ha))).symm
      obtain ⟨w, hw, hwag1, hwag2⟩ := hexch t ht u hu hagree
      have hsU : s.IsOver U := by simpa [hU12] using hsU12
      have hws : w = s := by
        funext a
        by_cases haU : a ∈ U
        · by_cases haY : a ∈ Y
          · have ha₁ : a ∈ X ∪ Y := Finset.mem_union.mpr (Or.inr haY)
            rw [hwag1 a ha₁, hts a ha₁]
          · have haD : a ∈ U \ Y := Finset.mem_sdiff.mpr ⟨haU, haY⟩
            have ha₂ : a ∈ X ∪ (U \ Y) := Finset.mem_union.mpr (Or.inr haD)
            rw [hwag2 a haD, hus a ha₂]
        · rw [(hr w hw).eq_none haU, hsU.eq_none haU]
      exact hws ▸ hw
    · intro hs
      rw [mem_join_iff (isOver_project hr hS₁U) (isOver_project hr hS₂U)]
      refine ⟨by simpa [hU12] using hr s hs, mem_project.mpr ⟨s, hs, rfl⟩,
        mem_project.mpr ⟨s, hs, rfl⟩⟩

/-- **Binary decompositions and multivalued dependencies.** For every finite set $r$ of tuples
and all sets of attributes $R_1$, $R_2$, the relation $r$ is the natural join of its
projections onto $R_1$ and $R_2$ if and only if the multivalued dependency
$R_1 \cap R_2 \twoheadrightarrow R_1$ holds in $r$ over $R_1 \cup R_2$. -/
theorem join_project_eq_iff_mvd {R₁ R₂ : Finset A} {r : Finset (Tuple A D)} :
    join (project R₁ r) (project R₂ r) = r ↔ MVD.HoldsIn (R₁ ∪ R₂) ⟨R₁ ∩ R₂, R₁⟩ r := by
  have h1 : (R₁ ∩ R₂) ∪ R₁ = R₁ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  have h2 : (R₁ ∩ R₂) ∪ ((R₁ ∪ R₂) \ R₁) = R₂ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [mvd_holdsIn_eq_join, h1, h2]

/-- **Lossless binary decompositions and multivalued dependencies.** Let $F$ be a finite set of
functional dependencies and $R_1$, $R_2$ sets of attributes. The decomposition of
$R_1 \cup R_2$ into $R_1$ and $R_2$ is lossless for $F$ with values in $D$ if and only if
$R_1 \cap R_2 \twoheadrightarrow R_1$ holds over $R_1 \cup R_2$ in every relation over
$R_1 \cup R_2$ with values in $D$ that satisfies $F$ on $R_1 \cup R_2$. Together with
`losslessJoin_iff` this is Abiteboul–Hull–Vianu, Proposition 8.3.3. -/
theorem losslessJoin_iff_mvd {F : Finset (FD A)} {R₁ R₂ : Finset A} :
    LosslessJoin D F R₁ R₂ ↔ ∀ r : Finset (Tuple A D), IsOver (R₁ ∪ R₂) r →
      SatisfiesOn F (R₁ ∪ R₂) r → MVD.HoldsIn (R₁ ∪ R₂) ⟨R₁ ∩ R₂, R₁⟩ r := by
  change (∀ r : Finset (Tuple A D), IsOver (R₁ ∪ R₂) r → SatisfiesOn F (R₁ ∪ R₂) r →
      join (project R₁ r) (project R₂ r) = r) ↔
    (∀ r : Finset (Tuple A D), IsOver (R₁ ∪ R₂) r → SatisfiesOn F (R₁ ∪ R₂) r →
      MVD.HoldsIn (R₁ ∪ R₂) ⟨R₁ ∩ R₂, R₁⟩ r)
  constructor
  · intro h r hr hF
    exact join_project_eq_iff_mvd.mp (h r hr hF)
  · intro h r hr hF
    exact join_project_eq_iff_mvd.mpr (h r hr hF)

/-- **A functional dependency implies the multivalued dependency** (rule FMVD1). Let $r$ be a
relation over $U$ and $X, Y \subseteq U$. If $X \to Y$ holds in $r$, then $X \twoheadrightarrow Y$
holds in $r$ over $U$. -/
theorem MVD.holdsIn_of_holdsIn_fd {U X Y : Finset A} {r : Finset (Tuple A D)} (hr : IsOver U r)
    (hX : X ⊆ U) (hY : Y ⊆ U) (h : FD.HoldsIn ⟨X, Y⟩ (↑r : Set (Tuple A D))) :
    MVD.HoldsIn U ⟨X, Y⟩ r := by
  rw [MVD.holdsIn_iff_exchange hr hX hY]
  intro t ht u hu hagree
  refine ⟨u, hu, fun a ha => ?_, fun a _ => rfl⟩
  rcases Finset.mem_union.mp ha with haX | haY
  · exact (hagree a haX).symm
  · exact (h t ht u hu hagree a haY).symm

/-- **Interaction** (rule FMVD2). Let $r$ be a relation over $U$ and $X, Y \subseteq U$. If
$X \twoheadrightarrow Y$ holds in $r$ over $U$ and the functional dependency $X \cup Y \to Z$
holds in $r$, then so does $X \to Z \setminus Y$. -/
theorem FD.holdsIn_interaction {U X Y Z : Finset A} {r : Finset (Tuple A D)} (hr : IsOver U r)
    (hX : X ⊆ U) (hY : Y ⊆ U) (h₁ : MVD.HoldsIn U ⟨X, Y⟩ r)
    (h₂ : FD.HoldsIn ⟨X ∪ Y, Z⟩ (↑r : Set (Tuple A D))) :
    FD.HoldsIn ⟨X, Z \ Y⟩ (↑r : Set (Tuple A D)) := by
  rw [MVD.holdsIn_iff_exchange hr hX hY] at h₁
  intro t ht u hu hagree a ha
  have ha' : a ∈ Z \ Y := ha
  obtain ⟨haZ, haY⟩ := Finset.mem_sdiff.mp ha'
  -- `w` agrees with `t` on `X ∪ Y` and with `u` on `U \ Y`.
  obtain ⟨w, hw, hwt, hwu⟩ := h₁ t ht u hu hagree
  by_cases haU : a ∈ U
  · rw [← hwu a (Finset.mem_sdiff.mpr ⟨haU, haY⟩)]
    exact (h₂ w hw t ht hwt a haZ).symm
  · rw [(hr t ht).eq_none haU, (hr u hu).eq_none haU]

/-- **Trivial multivalued dependencies, right side in the left side** (rule MVD1). If
$Y \subseteq X \subseteq U$, then $X \twoheadrightarrow Y$ holds over $U$ in every relation over
$U$. -/
theorem MVD.holdsIn_of_rhs_subset {U X Y : Finset A} {r : Finset (Tuple A D)} (hr : IsOver U r)
    (hX : X ⊆ U) (hYX : Y ⊆ X) : MVD.HoldsIn U ⟨X, Y⟩ r := by
  rw [MVD.holdsIn_iff_exchange hr hX (hYX.trans hX)]
  intro t ht u hu hagree
  refine ⟨u, hu, fun a ha => ?_, fun a _ => rfl⟩
  rcases Finset.mem_union.mp ha with haX | haY
  · exact (hagree a haX).symm
  · exact (hagree a (hYX haY)).symm

/-- **Trivial multivalued dependencies, both sides covering the schema.** If $X \cup Y = U$, then
$X \twoheadrightarrow Y$ holds over $U$ in every relation over $U$. -/
theorem MVD.holdsIn_of_union_eq {U X Y : Finset A} {r : Finset (Tuple A D)} (hr : IsOver U r)
    (hXY : X ∪ Y = U) : MVD.HoldsIn U ⟨X, Y⟩ r := by
  have hX : X ⊆ U := hXY ▸ Finset.subset_union_left
  have hY : Y ⊆ U := hXY ▸ Finset.subset_union_right
  rw [MVD.holdsIn_iff_exchange hr hX hY]
  intro t ht u hu hagree
  refine ⟨t, ht, fun a _ => rfl, fun a ha => ?_⟩
  have haU : a ∈ X ∪ Y := hXY.symm ▸ (Finset.mem_sdiff.mp ha).1
  rcases Finset.mem_union.mp haU with haX | haY
  · exact hagree a haX
  · exact absurd haY (Finset.mem_sdiff.mp ha).2

/-- **Complementation** (rule MVD0). If `Y` is contained in `U` (no hypothesis on `r` is
needed), then the multivalued dependency from `X` to `Y` holds in a finite set `r` of tuples if
and only if the one from `X` to `U \ Y` does. -/
theorem MVD.holdsIn_compl {U X Y : Finset A} {r : Finset (Tuple A D)} (hY : Y ⊆ U) :
    MVD.HoldsIn U ⟨X, Y⟩ r ↔ MVD.HoldsIn U ⟨X, U \ Y⟩ r := by
  have hU : U \ (U \ Y) = Y := Finset.sdiff_sdiff_eq_self hY
  rw [mvd_holdsIn_eq_join, mvd_holdsIn_eq_join, hU, join_comm]

/-- **Augmentation** (rule MVD2). Let $r$ be a relation over $U$ and $X, Y, Z \subseteq U$. If
$X \twoheadrightarrow Y$ holds in $r$ over $U$, then so does
$X \cup Z \twoheadrightarrow Y \cup Z$. -/
theorem MVD.holdsIn_augment {U X Y Z : Finset A} {r : Finset (Tuple A D)} (hr : IsOver U r)
    (hX : X ⊆ U) (hY : Y ⊆ U) (hZ : Z ⊆ U) (h : MVD.HoldsIn U ⟨X, Y⟩ r) :
    MVD.HoldsIn U ⟨X ∪ Z, Y ∪ Z⟩ r := by
  rw [MVD.holdsIn_iff_exchange hr hX hY] at h
  rw [MVD.holdsIn_iff_exchange hr (Finset.union_subset hX hZ) (Finset.union_subset hY hZ)]
  intro t ht u hu hagree
  obtain ⟨w, hw, hwt, hwu⟩ := h t ht u hu fun a ha => hagree a (Finset.mem_union_left _ ha)
  refine ⟨w, hw, fun a ha => ?_, fun a ha => ?_⟩
  · by_cases haY : a ∈ Y
    · exact hwt a (Finset.mem_union_right _ haY)
    · have haXZ : a ∈ X ∨ a ∈ Z := by
        simp only [Finset.mem_union] at ha
        tauto
      rcases haXZ with haX | haZ
      · exact hwt a (Finset.mem_union_left _ haX)
      · rw [hwu a (Finset.mem_sdiff.mpr ⟨hZ haZ, haY⟩)]
        exact (hagree a (Finset.mem_union_right _ haZ)).symm
  · obtain ⟨haU, haYZ⟩ := Finset.mem_sdiff.mp ha
    exact hwu a (Finset.mem_sdiff.mpr ⟨haU, fun haY => haYZ (Finset.mem_union_left _ haY)⟩)

/-- **Transitivity** (rule MVD3). Let $r$ be a relation over $U$ and $X, Y, Z \subseteq U$. If
$X \twoheadrightarrow Y$ and $Y \twoheadrightarrow Z$ hold in $r$ over $U$, then so does
$X \twoheadrightarrow Z \setminus Y$. -/
theorem MVD.holdsIn_trans {U X Y Z : Finset A} {r : Finset (Tuple A D)} (hr : IsOver U r)
    (hX : X ⊆ U) (hY : Y ⊆ U) (hZ : Z ⊆ U) (h₁ : MVD.HoldsIn U ⟨X, Y⟩ r)
    (h₂ : MVD.HoldsIn U ⟨Y, Z⟩ r) : MVD.HoldsIn U ⟨X, Z \ Y⟩ r := by
  rw [MVD.holdsIn_iff_exchange hr hX hY] at h₁
  rw [MVD.holdsIn_iff_exchange hr hY hZ] at h₂
  rw [MVD.holdsIn_iff_exchange hr hX (Finset.sdiff_subset.trans hZ)]
  intro t ht u hu hagree
  -- `v` agrees with `u` on `X ∪ Y` and with `t` on `U \ Y`.
  obtain ⟨v, hv, hvu, hvt⟩ := h₁ u hu t ht fun a ha => (hagree a ha).symm
  -- `w` agrees with `v` on `Y ∪ Z` and with `u` on `U \ Z`.
  obtain ⟨w, hw, hwv, hwu⟩ := h₂ v hv u hu fun a ha => hvu a (Finset.mem_union_right _ ha)
  refine ⟨w, hw, fun a ha => ?_, fun a ha => ?_⟩
  · rcases Finset.mem_union.mp ha with haX | haZY
    · by_cases haYZ : a ∈ Y ∪ Z
      · rw [hwv a haYZ, hvu a (Finset.mem_union_left _ haX)]
        exact (hagree a haX).symm
      · have haZ : a ∉ Z := fun h => haYZ (Finset.mem_union_right _ h)
        rw [hwu a (Finset.mem_sdiff.mpr ⟨hX haX, haZ⟩)]
        exact (hagree a haX).symm
    · obtain ⟨haZ, haY⟩ := Finset.mem_sdiff.mp haZY
      rw [hwv a (Finset.mem_union_right _ haZ)]
      exact hvt a (Finset.mem_sdiff.mpr ⟨hZ haZ, haY⟩)
  · obtain ⟨haU, haZY⟩ := Finset.mem_sdiff.mp ha
    by_cases haY : a ∈ Y
    · rw [hwv a (Finset.mem_union_left _ haY)]
      exact hvu a (Finset.mem_union_right _ haY)
    · have haZ : a ∉ Z := fun h => haZY (Finset.mem_sdiff.mpr ⟨h, haY⟩)
      exact hwu a (Finset.mem_sdiff.mpr ⟨haU, haZ⟩)

/-! ### Implication and normal forms -/

variable (D) in
/-- **Implication of a functional dependency.** A finite set `F` of functional dependencies and a
finite set `J` of join dependencies imply the functional dependency `f` over the schema `U`, for
values in `D`, when every join dependency of `J` is over `U`, both sides of `f` lie in `U`, and
`f` holds in every relation over `U` with values in `D` that satisfies `F` on `U` (through
`SatisfiesOn`, as in `LosslessJoin`) and every join dependency of `J`. For `D = ℕ` this is the
implication of Abiteboul–Hull–Vianu over their countably infinite domain (Section 3.1); if `D`
has at most one value, every functional dependency holds everywhere. -/
def ImpliesFD (U : Finset A) (F : Finset (FD A)) (J : Finset (JD A)) (f : FD A) : Prop :=
  (∀ j ∈ J, j.IsOver U) ∧ f.lhs ⊆ U ∧ f.rhs ⊆ U ∧
  ∀ r : Finset (Tuple A D), IsOver U r → SatisfiesOn F U r →
    (∀ j ∈ J, j.HoldsIn r) → f.HoldsIn (↑r : Set (Tuple A D))

variable (D) in
/-- **Implication of a join dependency.** A finite set `F` of functional dependencies and a
finite set `J` of join dependencies imply the join dependency `j` over the schema `U`, for
values in `D`, when every join dependency of `J` is over `U`, `j` is over `U`, and `j` holds in
every relation over `U` with values in `D` that satisfies `F` on `U` (through `SatisfiesOn`)
and every join dependency of `J`. For `D = ℕ` this is the implication of
Abiteboul–Hull–Vianu over their countably infinite domain (Section 3.1). -/
def ImpliesJD (U : Finset A) (F : Finset (FD A)) (J : Finset (JD A)) (j : JD A) : Prop :=
  (∀ j' ∈ J, j'.IsOver U) ∧ j.IsOver U ∧
  ∀ r : Finset (Tuple A D), IsOver U r → SatisfiesOn F U r →
    (∀ j' ∈ J, j'.HoldsIn r) → j.HoldsIn r

omit [Fintype A] in
private theorem jd_mem_of_mem_schemaUnion {l : List (Finset A)} {a : A}
    (ha : a ∈ schemaUnion l) : ∃ S ∈ l, a ∈ S := by
  induction l with
  | nil => simp [schemaUnion] at ha
  | cons S l ih =>
    simp only [schemaUnion, List.foldr_cons, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact ⟨S, List.mem_cons_self, ha⟩
    · obtain ⟨T, hT, haT⟩ := ih ha
      exact ⟨T, List.mem_cons_of_mem _ hT, haT⟩

private theorem jd_holdsIn_pair_agree_off {j : JD A} (hj : j.IsOver Finset.univ)
    (a : A) (t u : Tuple A D) (hr : IsOver Finset.univ ({t, u} : Finset (Tuple A D)))
    (hag : ∀ b, b ≠ a → t b = u b) : j.HoldsIn ({t, u} : Finset (Tuple A D)) := by
  have hU : schemaUnion j.schemes = (Finset.univ : Finset A) := hj
  unfold JD.HoldsIn
  ext v
  rw [mem_joinProjections hr j.schemes (fun S _ => Finset.subset_univ S)]
  constructor
  · rintro ⟨-, hAll⟩
    have hpick (b : A) : ∃ w ∈ ({t, u} : Finset (Tuple A D)), v b = w b := by
      have hb : b ∈ schemaUnion j.schemes := by
        rw [hU]
        exact Finset.mem_univ b
      obtain ⟨S, hS, hbS⟩ := jd_mem_of_mem_schemaUnion hb
      obtain ⟨w, hw, heq⟩ := mem_project.mp (hAll S hS)
      exact ⟨w, hw, by simpa [Tuple.restrict_apply, hbS] using (congrFun heq b).symm⟩
    obtain ⟨w, hw, ha⟩ := hpick a
    have heq : v = w := by
      funext b
      by_cases hb : b = a
      · subst b
        exact ha
      · obtain ⟨w', hw', hb'⟩ := hpick b
        have hsame (z : Tuple A D) (hz : z ∈ ({t, u} : Finset (Tuple A D))) : z b = t b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rfl
          · exact (hag b hb).symm
        exact hb'.trans ((hsame w' hw').trans (hsame w hw).symm)
    simpa only [heq] using hw
  · intro hv
    refine ⟨?_, fun S _ => mem_project.mpr ⟨v, hv, rfl⟩⟩
    rw [hU]
    exact hr v hv

/-- **Covering join dependencies alone imply exactly the trivial functional dependencies.**
Over a finite attribute type, if the value type has two distinct values and every join
dependency in `J` is over the full schema, then `J` alone implies an FD if and only if its
right-hand side is contained in its left-hand side. Compare Abiteboul, Hull and Vianu,
*Foundations of Databases*, Exercise 8.15, p. 188, read for nontrivial singleton-right-side FDs;
the equivalence for finite right-hand sides under the stated hypotheses is derived here. -/
theorem impliesFD_jds_iff_rhs_subset {d₀ d₁ : D} (hne : d₀ ≠ d₁) (J : Finset (JD A)) (f : FD A)
    (hJ : ∀ j ∈ J, j.IsOver Finset.univ) :
    ImpliesFD D Finset.univ (∅ : Finset (FD A)) J f ↔ f.rhs ⊆ f.lhs := by
  constructor
  · rintro ⟨-, -, -, himp⟩ a ha
    by_contra hnot
    let t : Tuple A D := fun _ => some d₀
    let u : Tuple A D := fun b => some (if b = a then d₁ else d₀)
    let r : Finset (Tuple A D) := {t, u}
    have ht : t ∈ r := by simp [r]
    have hu : u ∈ r := by simp [r]
    have hr : IsOver Finset.univ r := by
      intro w hw
      change w ∈ ({t, u} : Finset (Tuple A D)) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · intro b
        simp [t]
      · intro b
        simp [u]
    have hAgree (b : A) (hb : b ≠ a) : t b = u b := by
      simp [t, u, hb]
    have hF : Satisfies (↑r : Set (Tuple A D)) (∅ : Finset (FD A)) := by
      simp [Satisfies]
    have hJr : ∀ j ∈ J, j.HoldsIn r :=
      fun j hj => jd_holdsIn_pair_agree_off (hJ j hj) a t u hr hAgree
    have h := himp r hr (hF.satisfiesOn Finset.univ) hJr
    have hagree : ∀ b ∈ f.lhs, t b = u b := by
      intro b hb
      apply hAgree b
      intro hba
      exact hnot (hba ▸ hb)
    have hab := h t (Finset.mem_coe.mpr ht) u (Finset.mem_coe.mpr hu) hagree a ha
    have hEq : some d₀ = some d₁ := by simpa [t, u] using hab
    exact hne (Option.some.inj hEq)
  · intro hsub
    refine ⟨hJ, Finset.subset_univ _, Finset.subset_univ _, ?_⟩
    intro r _ _ _ t _ u _ hag a ha
    exact hag a (hsub ha)

variable (D) in
/-- **Fourth normal form.** The schema `U` with functional dependencies `F` and join dependencies
`J` (multivalued dependencies enter `J` through `MVD.toJD`) is in fourth normal form, for values
in `D`, when every join dependency of `J` is over `U`, and (a) for all `X, Y` contained in `U`
with `Y` not contained in `X`, if the functional dependency from `X` to `Y` is implied then the
one from `X` to `U` is implied, and (b) for all such `X, Y` with `X ∪ Y ≠ U`, if the multivalued
dependency from `X` to `Y` is implied then the functional dependency from `X` to `U` is implied
(Abiteboul–Hull–Vianu, Definition 11.2.2). The condition `X ∪ Y ≠ U` in (b) is Fagin's
nontriviality condition: without it, the trivial multivalued dependency from the empty set to `U`
would force the empty set to be a key of every nonempty schema, so every instance would have at
most one tuple. -/
def IsFourthNF (U : Finset A) (F : Finset (FD A)) (J : Finset (JD A)) : Prop :=
  (∀ j ∈ J, j.IsOver U) ∧
  (∀ X ⊆ U, ∀ Y ⊆ U, ¬ Y ⊆ X → ImpliesFD D U F J ⟨X, Y⟩ → ImpliesFD D U F J ⟨X, U⟩) ∧
  ∀ X ⊆ U, ∀ Y ⊆ U, ¬ Y ⊆ X → X ∪ Y ≠ U → ImpliesJD D U F J (MVD.toJD U ⟨X, Y⟩) →
  ImpliesFD D U F J ⟨X, U⟩

variable (D) in
/-- **Project-join normal form.** The schema `U` with functional dependencies `F` and join
dependencies `J` is in project-join normal form, for values in `D`, when every join dependency of
`J` is over `U`, and every join dependency over `U` that is implied by `F` and `J` holds in every
relation over `U` with values in `D` that satisfies every key dependency from some `X` contained
in `U` to `U` implied by `F` and `J` (Abiteboul–Hull–Vianu, Exercise 11.6; Fagin 1979). -/
def IsPJNF (U : Finset A) (F : Finset (FD A)) (J : Finset (JD A)) : Prop :=
  (∀ j ∈ J, j.IsOver U) ∧
  ∀ j : JD A, j.IsOver U → ImpliesJD D U F J j → ∀ r : Finset (Tuple A D), IsOver U r →
  (∀ X ⊆ U, ImpliesFD D U F J ⟨X, U⟩ → FD.HoldsIn ⟨X, U⟩ (↑r : Set (Tuple A D))) →
  j.HoldsIn r

variable (D) in
/-- **Boyce–Codd normal form with a simple key gives fourth normal form.** Let $F$ be a finite set
of functional dependencies and $J$ a finite set of join dependencies over the schema $U$. Suppose
that every join dependency of $J$ is over $U$; that whenever $X \to Y$ is implied with
$X, Y \subseteq U$ and $Y \not\subseteq X$, the dependency $X \to U$ is implied (Boyce–Codd normal
form for $F$ and $J$); and that $\{k\} \to U$ is implied for some attribute $k \in U$. Then $U$
with $F$ and $J$ is in fourth normal form for values in $D$. Here implication is relative to the
relations over $U$ with values in $D$. Compare Abiteboul, Hull and Vianu, *Foundations of
Databases*, Exercise 11.6(a), p. 267, stated there for fd's and mvd's; the formulation with
join dependencies and an arbitrary value type $D$ is derived here. -/
theorem isFourthNF_of_bcnf_of_simple_key {U : Finset A} {F : Finset (FD A)} {J : Finset (JD A)}
    (hJ : ∀ j ∈ J, j.IsOver U)
    (hBCNF : ∀ X ⊆ U, ∀ Y ⊆ U, ¬ Y ⊆ X →
      ImpliesFD D U F J ⟨X, Y⟩ → ImpliesFD D U F J ⟨X, U⟩)
    (hkey : ∃ k ∈ U, ImpliesFD D U F J ⟨{k}, U⟩) : IsFourthNF D U F J := by
  obtain ⟨k, hkU, -, -, -, hk⟩ := hkey
  -- In the relations considered, two tuples that agree on `k` agree on `U`.
  have key : ∀ r : Finset (Tuple A D), IsOver U r → SatisfiesOn F U r →
      (∀ j ∈ J, j.HoldsIn r) → ∀ t ∈ r, ∀ u ∈ r, t k = u k → ∀ a ∈ U, t a = u a :=
    fun r hr hF hJr t ht u hu htu =>
      hk r hr hF hJr t ht u hu fun a ha => by rw [Finset.mem_singleton.mp ha]; exact htu
  refine ⟨hJ, hBCNF, ?_⟩
  intro X hXU Y hYU hYX hXYU hmvd
  obtain ⟨-, -, hm⟩ := hmvd
  by_cases hkX : k ∈ X
  · -- `X` contains the key.
    refine ⟨hJ, hXU, Finset.Subset.refl U, fun r hr hF hJr => ?_⟩
    intro t ht u hu hagree
    exact key r hr hF hJr t ht u hu (hagree k hkX)
  by_cases hkY : k ∈ Y
  · -- The key lies in `Y \ X`: then `X → U \ (X ∪ Y)`, which is nontrivial.
    refine hBCNF X hXU (U \ (X ∪ Y)) (fun a ha => (Finset.mem_sdiff.mp ha).1) ?_ ?_
    · intro hsub
      apply hXYU
      refine Finset.Subset.antisymm (Finset.union_subset hXU hYU) fun a ha => ?_
      by_contra hn
      exact hn (Finset.mem_union_left _ (hsub (Finset.mem_sdiff.mpr ⟨ha, hn⟩)))
    · refine ⟨hJ, hXU, fun a ha => (Finset.mem_sdiff.mp ha).1, fun r hr hF hJr => ?_⟩
      intro t ht u hu hagree a ha
      obtain ⟨w, hw, hwt, hwu⟩ := (MVD.holdsIn_iff_exchange hr hXU hYU).mp
        (show MVD.HoldsIn U ⟨X, Y⟩ r from hm r hr hF hJr) t ht u hu hagree
      have hwtU := key r hr hF hJr w hw t ht (hwt k (Finset.mem_union_right _ hkY))
      obtain ⟨haU, haXY⟩ := Finset.mem_sdiff.mp ha
      rw [← hwtU a haU]
      exact hwu a (Finset.mem_sdiff.mpr ⟨haU, fun h => haXY (Finset.mem_union_right _ h)⟩)
  · -- The key lies outside `X ∪ Y`: then `X → Y`, which is nontrivial.
    refine hBCNF X hXU Y hYU hYX ⟨hJ, hXU, hYU, fun r hr hF hJr => ?_⟩
    intro t ht u hu hagree a haY
    obtain ⟨w, hw, hwt, hwu⟩ := (MVD.holdsIn_iff_exchange hr hXU hYU).mp
      (show MVD.HoldsIn U ⟨X, Y⟩ r from hm r hr hF hJr) t ht u hu hagree
    have hwuU := key r hr hF hJr w hw u hu (hwu k (Finset.mem_sdiff.mpr ⟨hkU, hkY⟩))
    rw [← hwt a (Finset.mem_union_right _ haY)]
    exact hwuU a (hYU haY)

/-- **Fourth normal form without join dependencies implies Boyce–Codd normal form.** Let $F$ be a
finite set of functional dependencies over a finite set of attributes, let $U$ be a schema, and
suppose that the value type $D$ has two distinct elements $d_0 \neq d_1$. If $U$ with $F$ and no
join dependencies is in fourth normal form for values in $D$, then $U$ is in Boyce–Codd normal
form for $F$: whenever $X \to Y$ is derivable from $F$ by Armstrong's axioms with
$X, Y \subseteq U$ and $Y \not\subseteq X$, the dependency $X \to U$ is derivable from $F$.
Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, Section 11.2, p. 252, which states
that fourth normal form implies Boyce–Codd normal form; the case without join dependencies, over
a value type with two distinct values and with Boyce–Codd normal form by derivability, is derived
here. -/
theorem IsFourthNF.isBCNF {U : Finset A} {F : Finset (FD A)} {d₀ d₁ : D} (hd : d₀ ≠ d₁)
    (h : IsFourthNF D U F ∅) : IsBCNF F U := by
  intro X hXU Y hYU hXY
  by_cases hYX : Y ⊆ X
  · exact Or.inl hYX
  right
  have himp : ImpliesFD D U F ∅ ⟨X, Y⟩ :=
    ⟨fun j hj => absurd hj (Finset.notMem_empty j), hXU, hYU,
      fun r _ hF _ => hF X hXU Y hYU hXY⟩
  obtain ⟨-, -, -, hU⟩ := h.2.1 X hXU Y hYU hYX himp
  set C := attrClosure F X
  -- two tuples over `U` that agree exactly on `U ∩ C`
  let t₀ : Tuple A D := fun a => if a ∈ U then some d₀ else none
  let t₁ : Tuple A D := fun a => if a ∈ U then (if a ∈ C then some d₀ else some d₁) else none
  have hagree : ∀ a ∈ U, t₀ a = t₁ a ↔ a ∈ C := fun a ha => by
    by_cases hC : a ∈ C <;> simp [t₀, t₁, ha, hC, hd]
  have hr : IsOver U ({t₀, t₁} : Finset (Tuple A D)) := by
    intro t ht a
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · by_cases ha : a ∈ U <;> simp [t₀, ha]
    · by_cases ha : a ∈ U <;> by_cases hC : a ∈ C <;> simp [t₁, ha, hC]
  have hF : SatisfiesOn F U ({t₀, t₁} : Finset (Tuple A D)) := by
    intro V hVU W hWU hVW t ht u hu hlhs a ha
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht hu
    have key : (∀ b ∈ V, t₀ b = t₁ b) → t₀ a = t₁ a := fun hl => by
      have hVC : V ⊆ C := fun b hb => (hagree b (hVU hb)).mp (hl b hb)
      have hWC : W ⊆ C :=
        derives_iff_subset_attrClosure.mp ((derives_iff_subset_attrClosure.mpr hVC).trans hVW)
      exact (hagree a (hWU ha)).mpr (hWC ha)
    rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
    · rfl
    · exact key hlhs
    · exact (key fun b hb => (hlhs b hb).symm).symm
    · rfl
  have hX : ∀ a ∈ X, t₀ a = t₁ a := fun a ha => (hagree a (hXU ha)).mpr (subset_attrClosure F X ha)
  have hall := hU {t₀, t₁} hr hF (fun j hj => absurd hj (Finset.notMem_empty j)) t₀ (by simp) t₁
    (by simp) hX
  exact derives_iff_subset_attrClosure.mpr fun a ha => (hagree a ha).mp (hall a ha)

end Cslib.Databases
