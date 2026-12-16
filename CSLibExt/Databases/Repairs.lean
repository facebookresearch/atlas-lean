/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Minimal
public import Mathlib.Data.Set.Basic

/-!
# Repairs under primary keys

Give each fact its key: its relation name together with its values at the key positions of that
relation. A set of facts is consistent when no two distinct facts have the same key, a block of an
instance is the set of its facts with a given key, and a repair is a maximal consistent subset.
Facts in different blocks never conflict and two facts of one block always do, so the repairs are
exactly the subsets with one fact from each block. Consequently a property of facts holds in some
fact of every repair exactly when it holds in every fact of some block.

Source: [P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering
for conjunctive queries* (arXiv:1501.07864v1, Section 1, p. 1, and Section 3,
p. 3)][koutris2015trichotomy]; the two theorems are derived here.
-/

@[expose] public section

namespace Cslib.Databases.Repairs

variable {F κ : Type*} (key : F → κ)

/-- **Consistent set of facts.** Let each fact $f$ have a key $\kappa(f)$, standing for its relation
name together with its values at the key positions of that relation. A set $X$ of facts is
consistent if no two distinct facts of $X$ have the same key: $\kappa(f) = \kappa(g)$ implies
$f = g$ for all $f, g \in X$.

Source: [P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering
for conjunctive queries* (arXiv:1501.07864v1, Section 3, p. 3)][koutris2015trichotomy]. -/
def IsConsistent (X : Set F) : Prop :=
  ∀ f ∈ X, ∀ g ∈ X, key f = key g → f = g

/-- **Block of a fact in an instance.** Let each fact $f$ have a key $\kappa(f)$, standing for its
relation name together with its values at the key positions of that relation. For a set $db$ of
facts and a fact $f$, the block of $f$ in $db$ is the set $\{g \in db : \kappa(g) = \kappa(f)\}$ of
the facts of $db$ with the key of $f$. The source anchors a block at a fact of $db$; this definition
also accepts a fact $f$ outside $db$.

Source: [P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering
for conjunctive queries* (arXiv:1501.07864v1, Section 3, p. 3)][koutris2015trichotomy]. -/
def block (db : Set F) (f : F) : Set F :=
  {g | g ∈ db ∧ key g = key f}

/-- **Repair.** Let each fact have a key, standing for its relation name together with its values
at the key positions of that relation, and call a set of facts consistent if no two distinct facts
of it have the same key. A repair of a set $db$ of facts is a maximal (under inclusion) consistent
subset of $db$: a consistent $r \subseteq db$ that no consistent subset of $db$ strictly contains.

Source: [P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering
for conjunctive queries* (arXiv:1501.07864v1, Section 3, p. 3)][koutris2015trichotomy]. -/
def IsRepair (db r : Set F) : Prop :=
  Maximal (fun X => X ⊆ db ∧ IsConsistent key X) r

/-- **Repairs are block selections.** Let $F$ be a set of facts, let $\kappa : F \to K$ be an
arbitrary key map, and let $db \subseteq F$. Call a set of facts consistent if no two distinct facts
of it have the same key, and for $f \in db$ let the block of $f$ be the nonempty set
$\{g \in db : \kappa(g) = \kappa(f)\}$. A set $r$ of facts is a repair of $db$, a maximal (under
inclusion) consistent subset of $db$, if and only if $r \subseteq db$ and $r$ contains exactly one
fact of the block of every $f \in db$. Under one primary key per relation, $\kappa(f)$ is the
relation name of $f$ together with its values at the key positions of that relation, and the
blocks are the maximal sets of facts of $db$ of one relation that agree on its key.

Source: [P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering
for conjunctive queries* (arXiv:1501.07864v1, Section 3, p. 3, for blocks, consistency and
repairs, and Section 1, p. 1, for repairs described as choices of one fact per
block)][koutris2015trichotomy]; the equivalence is derived here. -/
theorem isRepair_iff (db r : Set F) :
    IsRepair key db r ↔ r ⊆ db ∧ ∀ f ∈ db, ∃! g, g ∈ r ∧ g ∈ block key db f := by
  constructor
  · rintro ⟨⟨hsub, hcons⟩, hmax⟩
    refine ⟨hsub, fun f hf => ?_⟩
    by_cases hex : ∃ g, g ∈ r ∧ key g = key f
    · obtain ⟨g, hg, hgk⟩ := hex
      refine ⟨g, ⟨hg, hsub hg, hgk⟩, fun g' ⟨hg', _, hg'k⟩ => ?_⟩
      exact hcons g' hg' g hg (hg'k.trans hgk.symm)
    · exfalso
      have hfr : f ∉ r := fun h => hex ⟨f, h, rfl⟩
      have hins : insert f r ⊆ db ∧ IsConsistent key (insert f r) := by
        refine ⟨Set.insert_subset hf hsub, ?_⟩
        rintro a (rfl | ha) b (rfl | hb) hab
        · rfl
        · exact absurd ⟨b, hb, hab.symm⟩ hex
        · exact absurd ⟨a, ha, hab⟩ hex
        · exact hcons a ha b hb hab
      exact hfr (hmax hins (Set.subset_insert f r) (Set.mem_insert f r))
  · rintro ⟨hsub, huniq⟩
    have hcons : IsConsistent key r := by
      intro f hf g hg hfg
      obtain ⟨c, -, hc⟩ := huniq f (hsub hf)
      exact (hc f ⟨hf, hsub hf, rfl⟩).trans (hc g ⟨hg, hsub hg, hfg.symm⟩).symm
    refine ⟨⟨hsub, hcons⟩, fun X ⟨hXdb, hXcons⟩ hrX x hx => ?_⟩
    obtain ⟨g, ⟨hg, -, hgk⟩, -⟩ := huniq x (hXdb hx)
    rw [hXcons x hx g (hrX hg) hgk.symm]
    exact hg

/-- **Consistent answers to single-atom queries.** Let $F$ be a set of facts, let
$\kappa : F \to K$ be an arbitrary key map, and let $db \subseteq F$. Call a set of facts
consistent if no two distinct facts of it have the same key, let a repair of $db$ be a maximal
(under inclusion) consistent subset of $db$, and for $f \in db$ let the block of $f$ be the
nonempty set $\{g \in db : \kappa(g) = \kappa(f)\}$. For every property $P$ of facts, every
repair of $db$ contains a fact with property $P$ if and only if there is an $f \in db$ whose block
consists only of facts with property $P$.

In particular, take a schema with one primary key per relation, and let $\kappa(f)$ be the
relation name of $f$ together with its values at the key positions of that relation. Let $q$ be a
Boolean query consisting of one atom $R(\vec s, \vec t)$, where $\vec s$ fills the key positions
and the terms are variables or constants. A fact is an instance of the atom if some substitution
of its variables maps the atom to the fact, and $q$ holds in a set of facts if the set contains an
instance of the atom. Taking for $P$ the property of being an instance of the atom, $q$ holds in
every repair of $db$ if and only if some block of $db$ consists only of instances of the atom.

Source: derived here, with blocks, consistency and repairs as in [P. Koutris and J. Wijsen,
*A trichotomy in the data complexity of certain query answering for conjunctive queries*
(arXiv:1501.07864v1, Section 3, p. 3)][koutris2015trichotomy]. -/
theorem forall_isRepair_exists_iff (db : Set F) (P : F → Prop) :
    (∀ r, IsRepair key db r → ∃ g ∈ r, P g) ↔ ∃ f ∈ db, ∀ g ∈ block key db f, P g := by
  constructor
  · intro hall
    by_contra hno
    push Not at hno
    rcases Set.eq_empty_or_nonempty db with hdb | ⟨f₀, -⟩
    · -- The empty subset is the repair of the empty instance.
      obtain ⟨g, hg, -⟩ := hall ∅ ((isRepair_iff key db ∅).2
        ⟨Set.empty_subset _, fun f hf => by rw [hdb] at hf; exact absurd hf (Set.notMem_empty f)⟩)
      exact Set.notMem_empty g hg
    have : Nonempty F := ⟨f₀⟩
    -- From each block choose a fact without the property, by key.
    classical
    choose c hc using hno
    let pick : κ → F := fun k => if h : ∃ f ∈ db, key f = k then
      c h.choose h.choose_spec.1 else Classical.arbitrary F
    have hpick : ∀ f (hf : f ∈ db), pick (key f) ∈ block key db f ∧ ¬ P (pick (key f)) := by
      intro f hf
      have h : ∃ f' ∈ db, key f' = key f := ⟨f, hf, rfl⟩
      simp only [pick, h, ↓reduceDIte]
      obtain ⟨⟨hmem, hk⟩, hnp⟩ := hc h.choose h.choose_spec.1
      exact ⟨⟨hmem, hk.trans h.choose_spec.2⟩, hnp⟩
    let r : Set F := {g | ∃ f ∈ db, g = pick (key f)}
    have hr : IsRepair key db r := by
      refine (isRepair_iff key db r).2 ⟨?_, fun f hf => ?_⟩
      · rintro g ⟨f, hf, rfl⟩
        exact (hpick f hf).1.1
      · refine ⟨pick (key f), ⟨⟨f, hf, rfl⟩, (hpick f hf).1⟩, ?_⟩
        rintro g ⟨⟨f', hf', rfl⟩, -, hgk⟩
        have hk : key f' = key f := ((hpick f' hf').1.2).symm.trans hgk
        rw [hk]
    obtain ⟨g, ⟨f, hf, rfl⟩, hg⟩ := hall r hr
    exact (hpick f hf).2 hg
  · rintro ⟨f, hf, hblock⟩ r hr
    obtain ⟨-, huniq⟩ := (isRepair_iff key db r).1 hr
    obtain ⟨g, ⟨hg, hgb⟩, -⟩ := huniq f hf
    exact ⟨g, hg, hblock g hgb⟩

end Cslib.Databases.Repairs
