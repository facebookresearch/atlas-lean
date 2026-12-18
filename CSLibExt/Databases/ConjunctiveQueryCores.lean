/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Minimizations and cores of conjunctive queries, and containment of unions

This file works with the conjunctive queries with constants of
`CSLibExt.Databases.ConjunctiveQueriesConstants` (`WithConstants.Query`), their containment
`WithConstants.Contained` and their homomorphisms `WithConstants.Hom`, and does not change them.
Assignments range over all of `ℕ`.

The source results are stated for *admissible* queries over a schema (`Query.Admissible`): a
nonempty body, a head made of variables (repetitions allowed), every head variable occurring
in the body, and every body atom naming a relation of the schema with its arity. Constants may
occur in body atoms. The native `Query` type is broader (empty bodies, head constants, head
variables missing from the body, arbitrary arities); the results on minimizations and cores
assume `Query.Admissible`.

* `Query.atoms`, `Query.size`: the atom set and its size; a repeated body atom counts once.
* `Query.Admissible.of_equivalent`: a query equivalent to an admissible one is admissible, so
  `isMinimization_iff_native` compares a minimization with all native equivalent queries.
* `IsMinimization`, `IsCore`: minimizations and cores (fewest atoms among admissible equivalent
  queries; a sub-body receiving a head-fixing homomorphism that admits none to a smaller one).
* `exists_isCore`, `IsCore.isMinimization`, `exists_isMinimization_sub`: existence of cores, and
  every core of an admissible query is a minimization of it.
* `Iso`, `IsMinimization.iso`, `IsCore.iso`: minimizations, and cores, are unique up to
  isomorphism (variable renaming, constants fixed). Homomorphisms both ways without the inverse
  conditions give only equivalence (`equivalent_iff_hom`).
* `UContained`, `ucontained_iff`: a union of queries is contained in another exactly when each
  of its disjuncts is contained in some disjunct of the other; nonempty unions of admissible
  queries with one shared head list (`UCQAdmissible`) are a special case.

Algorithms for computing cores, cores of unions and complexity bounds are not treated here.

## References

* M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
  Data*, preliminary version of 19 August 2022: Definitions 12.1, 16.1, 16.2 and 28.1,
  Example 16.3, Proposition 16.4, Lemma 16.5, Proposition 16.7, Lemma 16.8, Corollary 16.9 and
  Proposition 29.1.
* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 6.2 (Theorem 6.2.6, Proposition 6.2.9) and Exercise 6.14.
* A. K. Chandra and P. M. Merlin, *Optimal implementation of conjunctive queries in relational
  data bases*, Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC), 1977,
  77–90, doi:10.1145/800105.803397.
* Y. Sagiv and M. Yannakakis, *Equivalences among relational expressions with the union and
  difference operators*, Journal of the ACM 27(4), 1980, 633–655, doi:10.1145/322217.322221.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- Whether a term is a variable: `true` for `var v` and `false` for `const c`. -/
def Term.isVar : Term → Bool
  | .var _ => true
  | .const _ => false

/-- Substituting by `h` and then by `g` is substituting by the composite map
`v ↦ (h v).subst g`, for every term; constants are fixed throughout. -/
theorem Term.subst_subst (h g : ℕ → Term) (t : Term) :
    (t.subst h).subst g = t.subst fun v => (h v).subst g := by
  cases t <;> rfl

/-- Substituting every variable by itself is the identity on terms. -/
theorem Term.subst_var (t : Term) : t.subst Term.var = t := by
  cases t <;> rfl

/-- Mapping `Term.subst Term.var` over a term list is the identity. -/
private theorem map_subst_var (l : List Term) : l.map (Term.subst Term.var) = l := by
  have h : Term.subst Term.var = id := funext fun t => Term.subst_var t
  rw [h, List.map_id]

/-- **Identity homomorphism.** Every query maps to itself by the map sending each variable to
itself. -/
theorem Hom.refl (Q : Query) : Hom Q Q Term.var := by
  refine ⟨map_subst_var Q.head, ?_⟩
  intro a ha
  have h2 := map_subst_var a.2
  rw [h2]
  exact ha

/-- **Homomorphisms compose.** If `h` maps `Q₁` to `Q₂` and `g` maps `Q₂` to `Q₃` (heads onto
heads, body atoms to body atoms, constants fixed), then `v ↦ (h v).subst g` maps `Q₁` to `Q₃`.
No hypothesis on the queries is needed. -/
theorem Hom.comp {Q₁ Q₂ Q₃ : Query} {h g : ℕ → Term} (hh : Hom Q₁ Q₂ h) (hg : Hom Q₂ Q₃ g) :
    Hom Q₁ Q₃ (fun v => (h v).subst g) := by
  have hc : Term.subst g ∘ Term.subst h = Term.subst fun v => (h v).subst g :=
    funext fun t => Term.subst_subst h g t
  constructor
  · rw [← hg.1, ← hh.1, List.map_map, hc]
  · intro a ha
    have hmem := hg.2 _ (hh.2 a ha)
    simpa [List.map_map, hc] using hmem

/-- A relational schema: a finite set `rels` of relation names, each relation `r ∈ rels` with
the arity `arity r`. The values of `arity` outside `rels` play no role. -/
structure Schema where
  /-- The relation names of the schema. -/
  rels : Finset ℕ
  /-- The arity of each relation name of the schema. -/
  arity : ℕ → ℕ

/-- **Admissible conjunctive queries over a schema.** A query `Q` is admissible over `S` when its
body has at least one atom, every head term is a variable (a variable may repeat), every head
term occurs in some body atom, and every body atom names a relation of `S` and has its arity.
Constants may occur in body atoms; a Boolean query has the empty head. -/
structure Query.Admissible (S : Schema) (Q : Query) : Prop where
  /-- The body has at least one atom. -/
  body_ne_nil : Q.body ≠ []
  /-- Every head term is a variable. -/
  head_isVar : ∀ t ∈ Q.head, t.isVar
  /-- Every head term occurs in some body atom. -/
  head_mem_body : ∀ t ∈ Q.head, ∃ a ∈ Q.body, t ∈ a.2
  /-- Every body atom names a relation of the schema and has its arity. -/
  body_typed : ∀ a ∈ Q.body, a.1 ∈ S.rels ∧ a.2.length = S.arity a.1

/-- The atom set of `Q`: its body atoms as a finite set. A repeated body atom counts once. -/
def Query.atoms (Q : Query) : Finset (ℕ × List Term) :=
  Q.body.toFinset

/-- The size of `Q`: its number of distinct body atoms, `Q.body.toFinset.card`. A repeated body
atom counts once. -/
def Query.size (Q : Query) : ℕ :=
  Q.atoms.card

/-- Equivalence of queries with constants: each is contained in the other, on every database,
with assignments ranging over all of `ℕ`. -/
def Equivalent (Q Q' : Query) : Prop :=
  Contained Q Q' ∧ Contained Q' Q

/-- Equivalence is homomorphisms both ways: `Q` and `Q'` are equivalent exactly when some
homomorphism maps `Q'` to `Q` and some homomorphism maps `Q` to `Q'`. No hypothesis on the
queries is needed. -/
theorem equivalent_iff_hom (Q Q' : Query) :
    Equivalent Q Q' ↔ (∃ h, Hom Q' Q h) ∧ ∃ g, Hom Q Q' g := by
  constructor
  · intro hE
    exact ⟨(contained_iff_hom Q Q').mp hE.1, (contained_iff_hom Q' Q).mp hE.2⟩
  · intro hE
    exact ⟨(contained_iff_hom Q Q').mpr hE.1, (contained_iff_hom Q' Q).mpr hE.2⟩

/-- Equivalence of queries with constants is symmetric. -/
theorem Equivalent.symm {Q Q' : Query} (h : Equivalent Q Q') : Equivalent Q' Q :=
  ⟨h.2, h.1⟩

/-- Equivalence of queries with constants is transitive: satisfying assignments and head
equations compose. -/
theorem Equivalent.trans {Q Q' Q'' : Query} (h1 : Equivalent Q Q')
    (h2 : Equivalent Q' Q'') : Equivalent Q Q'' := by
  constructor
  · intro D σ hσ
    obtain ⟨τ, hτ, hh1⟩ := h1.1 D σ hσ
    obtain ⟨υ, hυ, hh2⟩ := h2.1 D τ hτ
    exact ⟨υ, hυ, hh2.trans hh1⟩
  · intro D σ hσ
    obtain ⟨τ, hτ, hh1⟩ := h2.2 D σ hσ
    obtain ⟨υ, hυ, hh2⟩ := h1.2 D τ hτ
    exact ⟨υ, hυ, hh2.trans hh1⟩

/-- Two queries with homomorphisms both ways are equivalent. -/
private theorem Equivalent.of_hom_hom {Q Q' : Query} {h g : ℕ → Term} (hh : Hom Q Q' h)
    (hg : Hom Q' Q g) : Equivalent Q Q' :=
  ⟨(contained_iff_hom Q Q').mpr ⟨g, hg⟩, (contained_iff_hom Q' Q).mpr ⟨h, hh⟩⟩

/-- **Admissibility is closed under equivalence.** If `Q` is admissible over `S` and `Q'` is
equivalent to `Q`, then `Q'` is admissible over `S`: its body is nonempty, its head is made of
variables that occur in its body, and its body atoms name relations of `S` with their arities. -/
theorem Query.Admissible.of_equivalent {S : Schema} {Q Q' : Query} (hQ : Q.Admissible S)
    (hE : Equivalent Q Q') : Q'.Admissible S := by
  obtain ⟨⟨h, hh⟩, ⟨g, hg⟩⟩ := (equivalent_iff_hom Q Q').mp hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hempty
    cases hQb : Q.body with
    | nil => exact hQ.body_ne_nil hQb
    | cons a _ =>
      have ha : a ∈ Q.body := by simp [hQb]
      have hmem := hg.2 a ha
      rw [hempty] at hmem
      simp at hmem
  · intro t ht
    have hmem : t.subst h ∈ Q.head := by
      have h0 : t.subst h ∈ Q'.head.map (Term.subst h) := List.mem_map.mpr ⟨t, ht, rfl⟩
      rwa [hh.1] at h0
    cases t with
    | var v => rfl
    | const c => exact hQ.head_isVar _ hmem
  · intro t ht
    rw [← hg.1] at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have hsvar := hQ.head_isVar s hs
    cases s with
    | const c =>
      have hfalse : (false : Bool) = true := hsvar
      exact False.elim (Bool.false_ne_true hfalse)
    | var w =>
      obtain ⟨a, ha, hmem⟩ := hQ.head_mem_body _ hs
      exact ⟨(a.1, a.2.map (Term.subst g)), hg.2 a ha, List.mem_map.mpr ⟨_, hmem, rfl⟩⟩
  · intro a ha
    have htyp := hQ.body_typed _ (hh.2 a ha)
    have hrel : a.1 ∈ S.rels := htyp.1
    have hlen : (a.2.map (Term.subst h)).length = S.arity a.1 := htyp.2
    rw [List.length_map] at hlen
    exact ⟨hrel, hlen⟩

/-- **Minimization.** `Q'` is a minimization of `Q` over the schema `S` when `Q'` is admissible
over `S`, is equivalent to `Q`, and has at most as many distinct atoms as every admissible query
over `S` equivalent to `Q'`. -/
def IsMinimization (S : Schema) (Q' Q : Query) : Prop :=
  Q'.Admissible S ∧ Equivalent Q Q' ∧
    ∀ Q'' : Query, Q''.Admissible S → Equivalent Q' Q'' → Q'.size ≤ Q''.size

/-- **The source and native comparison classes agree.** For a query `Q` admissible over `S`,
`Q'` is a minimization of `Q` over `S` exactly when `Q'` is equivalent to `Q` and has at most as
many distinct atoms as every native query equivalent to `Q'`, admissible or not. -/
theorem isMinimization_iff_native {S : Schema} {Q Q' : Query} (hQ : Q.Admissible S) :
    IsMinimization S Q' Q ↔
      Equivalent Q Q' ∧ ∀ Q'' : Query, Equivalent Q' Q'' → Q'.size ≤ Q''.size := by
  constructor
  · rintro ⟨hAdm, hE, hmin⟩
    exact ⟨hE, fun Q'' hE' => hmin Q'' (hAdm.of_equivalent hE') hE'⟩
  · rintro ⟨hE, hmin⟩
    exact ⟨hQ.of_equivalent hE, hE, fun Q'' _ hE' => hmin Q'' hE'⟩

/-- Membership in the atom set is membership in the body list. -/
private theorem mem_atoms_iff {Q : Query} {x : ℕ × List Term} :
    x ∈ Q.atoms ↔ x ∈ Q.body :=
  List.mem_toFinset

/-- A query maps back by the identity when it shares the head list and its atoms are
included. -/
private theorem hom_var_of_head_atoms {Q' Q : Query} (hhead : Q'.head = Q.head)
    (hsub : Q'.atoms ⊆ Q.atoms) : Hom Q' Q Term.var := by
  constructor
  · rw [map_subst_var, hhead]
  · intro a ha
    have haQ : a ∈ Q.body := List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr ha))
    have h2 := map_subst_var a.2
    rw [h2]
    exact haQ

/-- The image of `Q''` under `g`, with head list `H`: each body atom `a` of `Q''` becomes
`(a.1, a.2.map (Term.subst g))`. Used for minimization arguments. -/
private def imageQuery (H : List Term) (Q'' : Query) (g : ℕ → Term) : Query :=
  ⟨H, Q''.body.map fun a => (a.1, a.2.map (Term.subst g))⟩

/-- The head list of an image query. -/
private theorem imageQuery_head (H : List Term) (Q'' : Query) (g : ℕ → Term) :
    (imageQuery H Q'' g).head = H :=
  rfl

/-- The body of an image query. -/
private theorem imageQuery_body (H : List Term) (Q'' : Query) (g : ℕ → Term) :
    (imageQuery H Q'' g).body =
      Q''.body.map fun a => (a.1, a.2.map (Term.subst g)) :=
  rfl

/-- The atoms of the image of `Q''` under a homomorphism into `Q'` are atoms of `Q'`. -/
private theorem imageQuery_atoms_subset {H : List Term} {Q' Q'' : Query} {g : ℕ → Term}
    (hg : Hom Q'' Q' g) : (imageQuery H Q'' g).atoms ⊆ Q'.atoms := by
  intro x hx
  rw [mem_atoms_iff, imageQuery_body, List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  rw [mem_atoms_iff]
  exact hg.2 a ha

/-- The image of `Q''` has at most as many distinct atoms as `Q''`, since its atoms are the
image of the atoms of `Q''` under the atom map. -/
private theorem imageQuery_card_le {H : List Term} {Q'' : Query} {g : ℕ → Term} :
    (imageQuery H Q'' g).atoms.card ≤ Q''.atoms.card := by
  have hsub : (imageQuery H Q'' g).atoms ⊆
      Q''.atoms.image (fun a : ℕ × List Term => (a.1, a.2.map (Term.subst g))) := by
    intro x hx
    rw [mem_atoms_iff, imageQuery_body, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Finset.mem_image]
    exact ⟨a, List.mem_toFinset.mpr ha, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The homomorphism into the image: `Q''` maps to its own image under `g`. -/
private theorem imageQuery_hom {Q' Q'' : Query} {g : ℕ → Term} (hg : Hom Q'' Q' g) :
    Hom Q'' (imageQuery Q'.head Q'' g) g := by
  constructor
  · rw [imageQuery_head]
    exact hg.1
  · intro a ha
    rw [imageQuery_body, List.mem_map]
    exact ⟨a, ha, rfl⟩

/-- The image of `Q''` under a homomorphism into a minimal query `Q'` covers all atoms of
`Q'`: it is equivalent to `Q'` and admissible, so minimality forces the atom sets equal. -/
private theorem imageQuery_atoms_eq {S : Schema} {Q' Q'' : Query} {hm hr : ℕ → Term}
    (hh : Hom Q'' Q' hm) (hrh : Hom Q' Q'' hr)
    (hmin : ∀ M : Query, M.Admissible S → Equivalent Q' M → Q'.size ≤ M.size)
    (hadm : Q'.Admissible S) :
    (imageQuery Q'.head Q'' hm).atoms = Q'.atoms := by
  have hsub : (imageQuery Q'.head Q'' hm).atoms ⊆ Q'.atoms :=
    imageQuery_atoms_subset hh
  have hmk : Hom Q'' (imageQuery Q'.head Q'' hm) hm := imageQuery_hom hh
  have hkm : Hom (imageQuery Q'.head Q'' hm) Q' Term.var :=
    hom_var_of_head_atoms rfl hsub
  have hequiv : Equivalent Q' (imageQuery Q'.head Q'' hm) :=
    Equivalent.of_hom_hom (Hom.comp hrh hmk) hkm
  have hge : Q'.size ≤ (imageQuery Q'.head Q'' hm).size :=
    hmin _ (hadm.of_equivalent hequiv) hequiv
  exact Finset.eq_of_subset_of_card_le hsub hge

/-- **Core.** `Q'` is a core of `Q` when `Q'` has the head list of `Q`, the atoms of `Q'` are
atoms of `Q`, some homomorphism maps `Q` to `Q'` (so it fixes the head), and no homomorphism
maps `Q'` to a query with the same head list whose atom set is a proper subset of that of
`Q'`. -/
def IsCore (Q' Q : Query) : Prop :=
  Q'.head = Q.head ∧ Q'.atoms ⊆ Q.atoms ∧ (∃ h, Hom Q Q' h) ∧
    ∀ Q'' : Query, Q''.head = Q'.head → Q''.atoms ⊂ Q'.atoms → ¬ ∃ h, Hom Q' Q'' h

/-- Every query has a core: descend to a proper sub-atom-set target while one receives a
homomorphism. Induction on an upper bound of the number of distinct atoms. -/
private theorem exists_core_of : ∀ Q : Query, ∃ C, IsCore C Q := by
  have aux : ∀ (n : ℕ) (Q : Query), Q.size ≤ n → ∃ C, IsCore C Q := by
    intro n
    induction n with
    | zero =>
      intro Q hQ
      refine ⟨Q, rfl, Finset.Subset.rfl, ⟨_, Hom.refl Q⟩, ?_⟩
      intro Q'' _ hss _
      have hlt := Finset.card_lt_card hss
      have h0 : Q.atoms.card = 0 := Nat.le_zero.mp hQ
      omega
    | succ n ih =>
      intro Q hQ
      by_cases hmin : ∀ Q'' : Query, Q''.head = Q.head → Q''.atoms ⊂ Q.atoms →
        ¬∃ h, Hom Q Q'' h
      · exact ⟨Q, rfl, Finset.Subset.rfl, ⟨_, Hom.refl Q⟩, hmin⟩
      · have hex : ∃ Q'' : Query, Q''.head = Q.head ∧ Q''.atoms ⊂ Q.atoms ∧
            ∃ h, Hom Q Q'' h := by
          by_contra hcon
          apply hmin
          intro Q'' h1 h2 h3
          exact hcon ⟨Q'', h1, h2, h3⟩
        obtain ⟨Q'', hhead, hsub, hhom⟩ := hex
        have hsize : Q''.size ≤ n := by
          have hlt := Finset.card_lt_card hsub
          have e1 : Q.size = Q.atoms.card := rfl
          have e2 : Q''.size = Q''.atoms.card := rfl
          omega
        obtain ⟨C, hC⟩ := ih Q'' hsize
        obtain ⟨_, hhom'⟩ := hhom
        obtain ⟨_, hhom''⟩ := hC.2.2.1
        exact ⟨C, hC.1.trans hhead, hC.2.1.trans (Finset.ssubset_iff_subset_ne.mp hsub).1,
          ⟨_, Hom.comp hhom' hhom''⟩, hC.2.2.2⟩
  intro Q
  exact aux Q.size Q le_rfl

/-- **Every admissible query has a core.** For a query `Q` admissible over `S`, some core of `Q`
exists, and it is admissible over `S`. -/
theorem exists_isCore {S : Schema} {Q : Query} (hQ : Q.Admissible S) :
    ∃ Q', IsCore Q' Q ∧ Q'.Admissible S := by
  obtain ⟨C, hC⟩ := exists_core_of Q
  obtain ⟨_, hhom⟩ := hC.2.2.1
  exact ⟨C, hC, hQ.of_equivalent
    (Equivalent.of_hom_hom hhom (hom_var_of_head_atoms hC.1 hC.2.1))⟩

/-- **Every core is a minimization.** If `Q` is admissible over `S` and `Q'` is a core of `Q`,
then `Q'` is a minimization of `Q` over `S`. -/
theorem IsCore.isMinimization {S : Schema} {Q Q' : Query} (hQ : Q.Admissible S)
    (hC : IsCore Q' Q) : IsMinimization S Q' Q := by
  refine (isMinimization_iff_native hQ).mpr ⟨?_, ?_⟩
  · obtain ⟨_, hhom⟩ := hC.2.2.1
    exact Equivalent.of_hom_hom hhom (hom_var_of_head_atoms hC.1 hC.2.1)
  · intro Q'' hE
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨⟨g, hg⟩, ⟨h', hh'⟩⟩ := (equivalent_iff_hom Q' Q'').mp hE
    have hMg : Hom Q'' (imageQuery Q'.head Q'' g) g := imageQuery_hom hg
    have hQM : Hom Q' (imageQuery Q'.head Q'' g) _ := Hom.comp hh' hMg
    have hsub : (imageQuery Q'.head Q'' g).atoms ⊆ Q'.atoms :=
      imageQuery_atoms_subset hg
    have hcard : (imageQuery Q'.head Q'' g).atoms.card ≤ Q''.atoms.card :=
      imageQuery_card_le
    have hlt : (imageQuery Q'.head Q'' g).atoms.card < Q'.atoms.card :=
      lt_of_le_of_lt hcard hcon
    have hne : (imageQuery Q'.head Q'' g).atoms ≠ Q'.atoms := by
      intro heq
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    have hss : (imageQuery Q'.head Q'' g).atoms ⊂ Q'.atoms :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    exact hC.2.2.2 (imageQuery Q'.head Q'' g) rfl hss ⟨_, hQM⟩

/-- **Minimization by removing atoms.** Every query `Q` admissible over `S` has a minimization
over `S` with the head list of `Q` and a subset of the atoms of `Q`. -/
theorem exists_isMinimization_sub {S : Schema} {Q : Query} (hQ : Q.Admissible S) :
    ∃ Q', Q'.head = Q.head ∧ Q'.atoms ⊆ Q.atoms ∧ IsMinimization S Q' Q := by
  obtain ⟨Q', hC, -⟩ := exists_isCore hQ
  exact ⟨Q', hC.1, hC.2.1, hC.isMinimization hQ⟩

/-- The variable of a term, if it is one: `some v` for `var v`, `none` for a constant. -/
private def Term.getVar? : Term → Option ℕ
  | .var v => some v
  | .const _ => none

/-- A term has variable `v` exactly when it is `var v`. -/
private theorem Term.getVar?_eq_some {t : Term} {v : ℕ} :
    t.getVar? = some v ↔ t = .var v := by
  cases t with
  | var u =>
    change (some u = some v) ↔ (Term.var u = Term.var v)
    simp
  | const c =>
    change (none = some v) ↔ (Term.const c = Term.var v)
    simp

/-- The variables occurring in `Q`, in its head or in its body atoms, as a finite set. -/
private def Query.vars (Q : Query) : Finset ℕ :=
  ((Q.head ++ Q.body.flatMap (fun a => a.2)).filterMap Term.getVar?).toFinset

/-- The edge set of the variable-hitting relation: pairs `(u, w)` with `u ∈ V₁`, `w ∈ V₂`
and `m u = var w`, as a finset built from the product list. -/
private noncomputable def hitEdges (V₁ V₂ : Finset ℕ) (m : ℕ → Term) : Finset (ℕ × ℕ) :=
  ((V₁.toList.flatMap fun u => V₂.toList.map fun w => (u, w)).filter
    fun p => decide (m p.1 = .var p.2)).toFinset

/-- Membership in the edge set. -/
private theorem mem_hitEdges {V₁ V₂ : Finset ℕ} {m : ℕ → Term} {p : ℕ × ℕ} :
    p ∈ hitEdges V₁ V₂ m ↔ p.1 ∈ V₁ ∧ p.2 ∈ V₂ ∧ m p.1 = .var p.2 := by
  unfold hitEdges
  rw [List.mem_toFinset, List.mem_filter, List.mem_flatMap]
  constructor
  · intro h
    obtain ⟨⟨u, hu, hpu⟩, hdec⟩ := h
    rw [List.mem_map] at hpu
    obtain ⟨w, hw, huw⟩ := hpu
    subst huw
    exact ⟨Finset.mem_toList.mp hu, Finset.mem_toList.mp hw, of_decide_eq_true hdec⟩
  · intro h
    obtain ⟨hu, hw, heq⟩ := h
    refine ⟨⟨p.1, Finset.mem_toList.mpr hu, ?_⟩, decide_eq_true heq⟩
    rw [List.mem_map]
    exact ⟨p.2, Finset.mem_toList.mpr hw, Prod.mk.eta⟩

/-- First projection is injective on hitting edges: an edge is determined by its source,
since the target is forced by the map. -/
private theorem hitEdges_injOn_fst (V₁ V₂ : Finset ℕ) (m : ℕ → Term) :
    Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) ↑(hitEdges V₁ V₂ m) := by
  intro x hx y hy hxy
  have hx' := mem_hitEdges.mp (Finset.mem_coe.mp hx)
  have hy' := mem_hitEdges.mp (Finset.mem_coe.mp hy)
  obtain ⟨-, -, hxeq⟩ := hx'
  obtain ⟨-, -, hyeq⟩ := hy'
  have h2 : x.2 = y.2 := by
    have e : Term.var x.2 = Term.var y.2 := by rw [← hxeq, ← hyeq, hxy]
    exact Term.var.inj e
  exact Prod.ext hxy h2

/-- Edge counting: every variable of `V₂` hit from `V₁` gives `|V₂| ≤ |E| ≤ |V₁|`. -/
private theorem hitEdges_card {V₁ V₂ : Finset ℕ} {m : ℕ → Term}
    (hhit : ∀ w ∈ V₂, ∃ u ∈ V₁, m u = .var w) :
    V₂.card ≤ (hitEdges V₁ V₂ m).card ∧ (hitEdges V₁ V₂ m).card ≤ V₁.card := by
  constructor
  · have hsub : V₂ ⊆ (hitEdges V₁ V₂ m).image Prod.snd := by
      intro w hw
      rw [Finset.mem_image]
      obtain ⟨u, hu, huw⟩ := hhit w hw
      exact ⟨(u, w), mem_hitEdges.mpr ⟨hu, hw, huw⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · exact Finset.card_le_card_of_injOn Prod.fst
      (fun x hx => Finset.mem_coe.mpr (mem_hitEdges.mp (Finset.mem_coe.mp hx)).1)
      (hitEdges_injOn_fst V₁ V₂ m)

/-- If every variable of `V₂` is hit by `m` from `V₁` and the two sets have the same size,
then `m` maps every variable of `V₁` to a variable: otherwise the edges would land in a
smaller set. -/
private theorem maps_to_var_of_hit {V₁ V₂ : Finset ℕ} {m : ℕ → Term}
    (hhit : ∀ w ∈ V₂, ∃ u ∈ V₁, m u = .var w) (heq : V₁.card = V₂.card) :
    ∀ u ∈ V₁, ∃ w, m u = .var w := by
  obtain ⟨hle1, hle2⟩ := hitEdges_card hhit
  have hEeq : (hitEdges V₁ V₂ m).card = V₁.card := by omega
  intro u₀ hu₀
  by_contra hcon
  have hcon' : ∀ w, m u₀ ≠ .var w := fun w hw => hcon ⟨w, hw⟩
  have hmaps : Set.MapsTo (Prod.fst : ℕ × ℕ → ℕ) ↑(hitEdges V₁ V₂ m) ↑(V₁ \ {u₀}) := by
    intro x hx
    have hx' := mem_hitEdges.mp (Finset.mem_coe.mp hx)
    obtain ⟨hx1, -, hxeq⟩ := hx'
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨hx1, ?_⟩
    intro hcon2
    have hxeq' : m u₀ = .var x.2 := by
      rw [← hcon2]
      exact hxeq
    exact hcon' _ hxeq'
  have hle := Finset.card_le_card_of_injOn Prod.fst hmaps (hitEdges_injOn_fst V₁ V₂ m)
  have hsdiff : (V₁ \ {u₀}).card = V₁.card - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu₀]
  have hpos : 1 ≤ V₁.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
  omega

/-- Iterating the endomorphism `v ↦ (h v).subst g` on terms, starting from variables. -/
private def termIterate (h g : ℕ → Term) : ℕ → ℕ → Term
  | 0, v => .var v
  | k + 1, v => (termIterate h g k v).subst fun v => (h v).subst g

/-- A finite injective self-map has an iterate that is the identity: if `F` maps `V` to
itself and is injective on `V`, then `F^[L] u = u` for all `u ∈ V`, for some `L ≥ 1`. Every
point is periodic (pigeonhole on its orbit), and `L` is a common multiple of the periods. -/
private theorem exists_iterate_id {V : Finset ℕ} {F : ℕ → ℕ}
    (hmaps : ∀ u ∈ V, F u ∈ V) (hinj : Set.InjOn F ↑V) :
    ∃ L, 1 ≤ L ∧ ∀ u ∈ V, Nat.iterate F L u = u := by
  have hmapsIt : ∀ k u, u ∈ V → Nat.iterate F k u ∈ V := by
    intro k
    induction k with
    | zero => intro u hu; exact hu
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply']
      exact hmaps _ (ih u hu)
  have hpeel : ∀ k x, x ∈ V → ∀ y ∈ V, Nat.iterate F k x = Nat.iterate F k y → x = y := by
    intro k
    induction k with
    | zero =>
      intro x _ y _ hxy
      exact hxy
    | succ k ih =>
      intro x hx y hy hxy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hxy
      have hFx : Nat.iterate F k x ∈ V := hmapsIt k x hx
      have hFy : Nat.iterate F k y ∈ V := hmapsIt k y hy
      have e := hinj (Finset.mem_coe.mpr hFx) (Finset.mem_coe.mpr hFy) hxy
      exact ih x hx y hy e
  have hper : ∀ u ∈ V, ∃ n, 1 ≤ n ∧ Nat.iterate F n u = u := by
    intro u hu
    have hcard : V.card < (Finset.range (V.card + 1)).card := by
      rw [Finset.card_range]
      omega
    have hmaps' : Set.MapsTo (fun k => Nat.iterate F k u) ↑(Finset.range (V.card + 1))
        ↑V := by
      intro k _
      exact Finset.mem_coe.mpr (hmapsIt k u hu)
    obtain ⟨a, _, b, _, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨b - a, by omega, ?_⟩
      have hba : b = a + (b - a) := (Nat.add_sub_cancel' hlt.le).symm
      have heq' : Nat.iterate F a u = Nat.iterate F (a + (b - a)) u := by
        rw [← hba]
        exact heq
      rw [Function.iterate_add_apply] at heq'
      have hmem : Nat.iterate F (b - a) u ∈ V := hmapsIt _ u hu
      have e := hpeel a u hu _ hmem heq'
      exact e.symm
    · refine ⟨a - b, by omega, ?_⟩
      have hab : a = b + (a - b) := (Nat.add_sub_cancel' hgt.le).symm
      have heq' : Nat.iterate F b u = Nat.iterate F (b + (a - b)) u := by
        rw [← hab]
        exact heq.symm
      rw [Function.iterate_add_apply] at heq'
      have hmem : Nat.iterate F (a - b) u ∈ V := hmapsIt _ u hu
      have e := hpeel b u hu _ hmem heq'
      exact e.symm
  have hcoll : ∀ u, ∃ n, u ∈ V → 1 ≤ n ∧ Nat.iterate F n u = u := by
    intro u
    by_cases hu : u ∈ V
    · obtain ⟨n, hn1, hnn⟩ := hper u hu
      exact ⟨n, fun _ => ⟨hn1, hnn⟩⟩
    · exact ⟨1, fun hcon => absurd hcon hu⟩
  obtain ⟨P, hP⟩ := Classical.skolem.mp hcoll
  have hpos : ∀ x ∈ V.toList.map P, 1 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact (hP u (Finset.mem_toList.mp hu)).1
  have hgen1 : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → 1 ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons b bs ih =>
      intro h
      rw [List.prod_cons]
      have hb : 1 ≤ b := h b (by simp)
      have hbs : 1 ≤ bs.prod := ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
      exact Nat.mul_le_mul hb hbs
  have hL1 : 1 ≤ (V.toList.map P).prod := hgen1 _ hpos
  have hgenDvd : ∀ l : List ℕ, ∀ a ∈ l, a ∣ l.prod := by
    intro l
    induction l with
    | nil =>
      intro a ha
      simp at ha
    | cons b bs ih =>
      intro a ha
      rw [List.mem_cons] at ha
      rcases ha with rfl | hmem
      · rw [List.prod_cons]
        exact ⟨bs.prod, rfl⟩
      · rw [List.prod_cons]
        obtain ⟨k, hk⟩ := ih a hmem
        exact ⟨b * k, by rw [hk]; exact Nat.mul_left_comm b a k⟩
  have hdvd : ∀ u ∈ V, P u ∣ (V.toList.map P).prod := by
    intro u hu
    exact hgenDvd _ _ (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩)
  refine ⟨(V.toList.map P).prod, hL1, ?_⟩
  intro u hu
  obtain ⟨k, hk⟩ := hdvd u hu
  have hPu := (hP u hu).2
  have hmul : ∀ j, Nat.iterate F (P u * j) u = u := by
    intro j
    induction j with
    | zero =>
      change Nat.iterate F 0 u = u
      exact Function.iterate_zero_apply F u
    | succ j ih =>
      have e : P u * (j + 1) = P u + P u * j := by rw [Nat.mul_succ, Nat.add_comm]
      rw [e, Function.iterate_add_apply, ih]
      exact hPu
  rw [hk]
  exact hmul k

/-- The variable `v` occurs in `Q`, in its head or in one of its body atoms. -/
def Query.HasVar (Q : Query) (v : ℕ) : Prop :=
  Term.var v ∈ Q.head ∨ ∃ a ∈ Q.body, Term.var v ∈ a.2

/-- Membership in the variable set is the `HasVar` predicate. -/
private theorem mem_vars_iff {Q : Query} {v : ℕ} : v ∈ Q.vars ↔ Q.HasVar v := by
  unfold Query.vars Query.HasVar
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · intro h
    obtain ⟨t, htm, htv⟩ := h
    rw [Term.getVar?_eq_some] at htv
    subst htv
    rw [List.mem_append] at htm
    cases htm with
    | inl hhead => exact Or.inl hhead
    | inr hflat =>
      rw [List.mem_flatMap] at hflat
      obtain ⟨a, ha, hmem⟩ := hflat
      exact Or.inr ⟨a, ha, hmem⟩
  · intro h
    cases h with
    | inl hhead =>
      exact ⟨Term.var v, List.mem_append.mpr (Or.inl hhead),
        Term.getVar?_eq_some.mpr rfl⟩
    | inr hex =>
      obtain ⟨a, ha, hmem⟩ := hex
      exact ⟨Term.var v,
        List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨a, ha, hmem⟩)),
        Term.getVar?_eq_some.mpr rfl⟩

/-- Every variable of `Q'` is hit by `hm` from a variable of `Q''`, when the image of `Q''`
under `hm` covers all atoms of `Q'`. -/
private theorem hit_of_atoms_eq {S : Schema} {Q' Q'' : Query} {hm : ℕ → Term}
    (hadm : Q'.Admissible S)
    (hatoms : (imageQuery Q'.head Q'' hm).atoms = Q'.atoms) :
    ∀ w ∈ Q'.vars, ∃ u ∈ Q''.vars, hm u = .var w := by
  intro w hw
  have hvar := mem_vars_iff.mp hw
  have hbody : ∃ a ∈ Q'.body, Term.var w ∈ a.2 := by
    cases hvar with
    | inl hhead => exact hadm.head_mem_body _ hhead
    | inr hex => exact hex
  obtain ⟨a, ha, hmem⟩ := hbody
  have haM : a ∈ (imageQuery Q'.head Q'' hm).atoms := by
    rw [hatoms]
    exact List.mem_toFinset.mpr ha
  rw [mem_atoms_iff, imageQuery_body, List.mem_map] at haM
  obtain ⟨b, hb, rfl⟩ := haM
  have hmem' : Term.var w ∈ b.2.map (Term.subst hm) := hmem
  obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hmem'
  cases t with
  | var u =>
    refine ⟨u, mem_vars_iff.mpr (Or.inr ⟨b, hb, ht⟩), ?_⟩
    exact hteq
  | const c =>
    simp [Term.subst] at hteq

/-- A homomorphism maps occurring variables to occurring variables: if `m u = var w` for a
variable `u` of `Q`, then `w` is a variable of `Q'`. -/
private theorem mem_vars_of_map_var {S : Schema} {Q Q' : Query} {m : ℕ → Term}
    (hm : Hom Q Q' m) (hadm : Q.Admissible S) (u : ℕ) (hu : u ∈ Q.vars) (w : ℕ)
    (hw : m u = .var w) : w ∈ Q'.vars := by
  have hvar := mem_vars_iff.mp hu
  have hbody : ∃ a ∈ Q.body, Term.var u ∈ a.2 := by
    cases hvar with
    | inl hhead => exact hadm.head_mem_body _ hhead
    | inr hex => exact hex
  obtain ⟨b, hb, hmem⟩ := hbody
  have hmem' : Term.var w ∈ b.2.map (Term.subst m) := by
    have e : (Term.var u).subst m = .var w := hw
    have h0 : (Term.var u).subst m ∈ b.2.map (Term.subst m) :=
      List.mem_map.mpr ⟨Term.var u, hmem, rfl⟩
    rwa [e] at h0
  have hbQ' : (b.1, b.2.map (Term.subst m)) ∈ Q'.body := hm.2 b hb
  exact mem_vars_iff.mpr (Or.inr ⟨_, hbQ', hmem'⟩)

/-- **Isomorphism.** `Q₁` and `Q₂` are isomorphic when a homomorphism `h` maps `Q₁` to `Q₂`, a
homomorphism `g` maps `Q₂` to `Q₁`, `h` sends every variable occurring in `Q₁` to a variable
that `g` sends back, and `g` sends every variable occurring in `Q₂` to a variable that `h` sends
back. Constants are fixed by both maps. -/
def Iso (Q₁ Q₂ : Query) : Prop :=
  ∃ h g : ℕ → Term, Hom Q₁ Q₂ h ∧ Hom Q₂ Q₁ g ∧
    (∀ v, Q₁.HasVar v → ∃ w, h v = .var w ∧ g w = .var v) ∧
    (∀ w, Q₂.HasVar w → ∃ v, g w = .var v ∧ h v = .var w)

/-- Isomorphic queries are equivalent. -/
theorem Iso.equivalent {Q₁ Q₂ : Query} (hI : Iso Q₁ Q₂) : Equivalent Q₁ Q₂ := by
  obtain ⟨h, g, hh, hg, -, -⟩ := hI
  exact ⟨(contained_iff_hom Q₁ Q₂).mpr ⟨g, hg⟩, (contained_iff_hom Q₂ Q₁).mpr ⟨h, hh⟩⟩

/-- **Minimizations are unique up to isomorphism.** If `Q₁` and `Q₂` are minimizations over `S`
of the same query `Q`, then `Q₁` and `Q₂` are isomorphic. Minimizations are admissible over `S`
by definition. -/
theorem IsMinimization.iso {S : Schema} {Q Q₁ Q₂ : Query} (h₁ : IsMinimization S Q₁ Q)
    (h₂ : IsMinimization S Q₂ Q) : Iso Q₁ Q₂ := by
  obtain ⟨hadm₁, heq₁, hmin₁⟩ := h₁
  obtain ⟨hadm₂, heq₂, hmin₂⟩ := h₂
  have heq₁₂ : Equivalent Q₁ Q₂ := heq₁.symm.trans heq₂
  obtain ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ := (equivalent_iff_hom Q₁ Q₂).mp heq₁₂
  have hatoms_h : (imageQuery Q₂.head Q₁ h).atoms = Q₂.atoms :=
    imageQuery_atoms_eq hh hg hmin₂ hadm₂
  have hatoms_g : (imageQuery Q₁.head Q₂ g).atoms = Q₁.atoms :=
    imageQuery_atoms_eq hg hh hmin₁ hadm₁
  have hhit_h : ∀ w ∈ Q₂.vars, ∃ u ∈ Q₁.vars, h u = .var w :=
    hit_of_atoms_eq hadm₂ hatoms_h
  have hhit_g : ∀ v ∈ Q₁.vars, ∃ w ∈ Q₂.vars, g w = .var v :=
    hit_of_atoms_eq hadm₁ hatoms_g
  obtain ⟨hle1, hle2⟩ := hitEdges_card hhit_h
  obtain ⟨hle3, hle4⟩ := hitEdges_card hhit_g
  have hVeq : Q₁.vars.card = Q₂.vars.card := by omega
  have hvar_h : ∀ u ∈ Q₁.vars, ∃ w, h u = .var w := maps_to_var_of_hit hhit_h hVeq
  have hvar_g : ∀ w ∈ Q₂.vars, ∃ v, g w = .var v := maps_to_var_of_hit hhit_g hVeq.symm
  have hH : ∀ u ∈ Q₁.vars, ∃ w, w ∈ Q₂.vars ∧ h u = .var w := by
    intro u hu
    obtain ⟨w, hw⟩ := hvar_h u hu
    exact ⟨w, mem_vars_of_map_var hh hadm₁ u hu w hw, hw⟩
  have hG : ∀ w ∈ Q₂.vars, ∃ v, v ∈ Q₁.vars ∧ g w = .var v := by
    intro w hw
    obtain ⟨v, hv⟩ := hvar_g w hw
    exact ⟨v, mem_vars_of_map_var hg hadm₂ w hw v hv, hv⟩
  have hH2 : ∀ u, ∃ w, u ∈ Q₁.vars → w ∈ Q₂.vars ∧ h u = .var w := by
    intro u
    by_cases hu : u ∈ Q₁.vars
    · obtain ⟨w, hw1, hw2⟩ := hH u hu
      exact ⟨w, fun _ => ⟨hw1, hw2⟩⟩
    · exact ⟨0, fun hcon => absurd hcon hu⟩
  obtain ⟨H, hH'⟩ := Classical.skolem.mp hH2
  have hG2 : ∀ w, ∃ v, w ∈ Q₂.vars → v ∈ Q₁.vars ∧ g w = .var v := by
    intro w
    by_cases hw : w ∈ Q₂.vars
    · obtain ⟨v, hv1, hv2⟩ := hG w hw
      exact ⟨v, fun _ => ⟨hv1, hv2⟩⟩
    · exact ⟨0, fun hcon => absurd hcon hw⟩
  obtain ⟨G, hG'⟩ := Classical.skolem.mp hG2
  have hHmem : ∀ u ∈ Q₁.vars, H u ∈ Q₂.vars := fun u hu => (hH' u hu).1
  have hHeq : ∀ u ∈ Q₁.vars, h u = .var (H u) := fun u hu => (hH' u hu).2
  have hGmem : ∀ w ∈ Q₂.vars, G w ∈ Q₁.vars := fun w hw => (hG' w hw).1
  have hGeq : ∀ w ∈ Q₂.vars, g w = .var (G w) := fun w hw => (hG' w hw).2
  set F : ℕ → ℕ := fun u => G (H u)
  set E : ℕ → ℕ := fun w => H (G w)
  have hFapp : ∀ u, F u = G (H u) := fun u => rfl
  have hEapp : ∀ w, E w = H (G w) := fun w => rfl
  have hFmaps : ∀ u ∈ Q₁.vars, F u ∈ Q₁.vars := by
    intro u hu
    rw [hFapp]
    exact hGmem _ (hHmem u hu)
  have hEmaps : ∀ w ∈ Q₂.vars, E w ∈ Q₂.vars := by
    intro w hw
    rw [hEapp]
    exact hHmem _ (hGmem w hw)
  have hFsurj : ∀ v ∈ Q₁.vars, ∃ u ∈ Q₁.vars, F u = v := by
    intro v hv
    obtain ⟨w, hw, hgw⟩ := hhit_g v hv
    obtain ⟨u, hu, hhu⟩ := hhit_h w hw
    have hGw : G w = v := by
      have e1 : Term.var (G w) = Term.var v := by rw [← hGeq w hw, hgw]
      exact Term.var.inj e1
    have hHu : H u = w := by
      have e1 : Term.var (H u) = Term.var w := by rw [← hHeq u hu, hhu]
      exact Term.var.inj e1
    refine ⟨u, hu, ?_⟩
    rw [hFapp, hHu]
    exact hGw
  have hEsurj : ∀ w ∈ Q₂.vars, ∃ u ∈ Q₂.vars, E u = w := by
    intro w hw
    obtain ⟨u, hu, hhu⟩ := hhit_h w hw
    obtain ⟨v, hv, hgv⟩ := hhit_g u hu
    have hHu : H u = w := by
      have e1 : Term.var (H u) = Term.var w := by rw [← hHeq u hu, hhu]
      exact Term.var.inj e1
    have hGv : G v = u := by
      have e1 : Term.var (G v) = Term.var u := by rw [← hGeq v hv, hgv]
      exact Term.var.inj e1
    refine ⟨v, hv, ?_⟩
    rw [hEapp, hGv]
    exact hHu
  have hFinj : Set.InjOn F ↑Q₁.vars := by
    have hsurj : ∀ b ∈ Q₁.vars, ∃ a, ∃ (_ : a ∈ Q₁.vars), F a = b := by
      intro b hb
      obtain ⟨a, ha, hab⟩ := hFsurj b hb
      exact ⟨a, ha, hab⟩
    have h := Finset.inj_on_of_surj_on_of_card_le (s := Q₁.vars) (t := Q₁.vars)
      (fun a _ => F a) (fun a ha => hFmaps a ha) hsurj le_rfl
    intro a ha b hb hab
    exact h (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) hab
  have hEinj : Set.InjOn E ↑Q₂.vars := by
    have hsurj : ∀ b ∈ Q₂.vars, ∃ a, ∃ (_ : a ∈ Q₂.vars), E a = b := by
      intro b hb
      obtain ⟨a, ha, hab⟩ := hEsurj b hb
      exact ⟨a, ha, hab⟩
    have h := Finset.inj_on_of_surj_on_of_card_le (s := Q₂.vars) (t := Q₂.vars)
      (fun a _ => E a) (fun a ha => hEmaps a ha) hsurj le_rfl
    intro a ha b hb hab
    exact h (Finset.mem_coe.mp ha) (Finset.mem_coe.mp hb) hab
  obtain ⟨N₁, hN₁, hFN₁⟩ := exists_iterate_id hFmaps hFinj
  obtain ⟨N₂, hN₂, hEN₂⟩ := exists_iterate_id hEmaps hEinj
  have hL : 1 ≤ N₁ * N₂ := Nat.mul_le_mul hN₁ hN₂
  have hL1 : N₁ * N₂ = (N₁ * N₂ - 1) + 1 := (Nat.sub_add_cancel hL).symm
  have hFmul : ∀ v ∈ Q₁.vars, ∀ j, Nat.iterate F (N₁ * j) v = v := by
    intro v hv j
    induction j with
    | zero =>
      change Nat.iterate F 0 v = v
      exact Function.iterate_zero_apply F v
    | succ j ih =>
      have e : N₁ * (j + 1) = N₁ + N₁ * j := by rw [Nat.mul_succ, Nat.add_comm]
      rw [e, Function.iterate_add_apply, ih]
      exact hFN₁ v hv
  have hEmul : ∀ w ∈ Q₂.vars, ∀ j, Nat.iterate E (N₂ * j) w = w := by
    intro w hw j
    induction j with
    | zero =>
      change Nat.iterate E 0 w = w
      exact Function.iterate_zero_apply E w
    | succ j ih =>
      have e : N₂ * (j + 1) = N₂ + N₂ * j := by rw [Nat.mul_succ, Nat.add_comm]
      rw [e, Function.iterate_add_apply, ih]
      exact hEN₂ w hw
  have hFL : ∀ v ∈ Q₁.vars, Nat.iterate F (N₁ * N₂) v = v := fun v hv => hFmul v hv N₂
  have hEL : ∀ w ∈ Q₂.vars, Nat.iterate E (N₁ * N₂) w = w := by
    intro w hw
    have e : N₁ * N₂ = N₂ * N₁ := Nat.mul_comm _ _
    rw [e]
    exact hEmul w hw N₁
  have hFmapsIt : ∀ k u, u ∈ Q₁.vars → Nat.iterate F k u ∈ Q₁.vars := by
    intro k
    induction k with
    | zero => intro u hu; exact hu
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply']
      exact hFmaps _ (ih u hu)
  have f_eq : ∀ w ∈ Q₁.vars, (fun v => (h v).subst g) w = .var (F w) := by
    intro w hw
    change (h w).subst g = .var (G (H w))
    rw [hHeq w hw]
    exact hGeq (H w) (hHmem w hw)
  have htf_var : ∀ k u, u ∈ Q₁.vars → termIterate h g k u = .var (Nat.iterate F k u) := by
    intro k
    induction k with
    | zero => intro u _; rfl
    | succ k ih =>
      intro u hu
      have hFk : Nat.iterate F k u ∈ Q₁.vars := hFmapsIt k u hu
      have e1 := ih u hu
      change ((termIterate h g k u).subst fun v => (h v).subst g) = _
      rw [e1]
      have e2 : (Term.var (Nat.iterate F k u)).subst (fun v => (h v).subst g) =
          .var (F (Nat.iterate F k u)) := f_eq _ hFk
      rw [e2, Function.iterate_succ_apply']
  have hfah : Hom Q₁ Q₁ (fun v => (h v).subst g) := Hom.comp hh hg
  have htf : ∀ k, Hom Q₁ Q₁ (termIterate h g k) := by
    intro k
    induction k with
    | zero =>
      change Hom Q₁ Q₁ Term.var
      exact Hom.refl Q₁
    | succ k ih => exact Hom.comp ih hfah
  have hcomm : ∀ k w, w ∈ Q₂.vars → H (Nat.iterate F k (G w)) = Nat.iterate E (k + 1) w := by
    intro k
    induction k with
    | zero =>
      intro w _
      rw [Function.iterate_zero_apply, Function.iterate_succ_apply',
        Function.iterate_zero_apply, hEapp]
    | succ k ih =>
      intro w hw
      have e1 : H (Nat.iterate F (k + 1) (G w)) = E (H (Nat.iterate F k (G w))) := by
        rw [Function.iterate_succ_apply', hFapp, hEapp]
      rw [e1, ih w hw, Function.iterate_succ_apply' E (k + 1) w]
  have hρ : Hom Q₁ Q₂ (fun v => (termIterate h g (N₁ * N₂ - 1) v).subst h) :=
    Hom.comp (htf (N₁ * N₂ - 1)) hh
  refine ⟨_, _, hρ, hg, ?_, ?_⟩
  · intro v hv
    have hvV : v ∈ Q₁.vars := mem_vars_iff.mpr hv
    have htfv : termIterate h g (N₁ * N₂ - 1) v =
        .var (Nat.iterate F (N₁ * N₂ - 1) v) := htf_var _ v hvV
    have hFv : Nat.iterate F (N₁ * N₂ - 1) v ∈ Q₁.vars := hFmapsIt _ v hvV
    refine ⟨H (Nat.iterate F (N₁ * N₂ - 1) v), ?_, ?_⟩
    · rw [htfv]
      exact hHeq _ hFv
    · have e1 : g (H (Nat.iterate F (N₁ * N₂ - 1) v)) =
          .var (G (H (Nat.iterate F (N₁ * N₂ - 1) v))) := hGeq _ (hHmem _ hFv)
      rw [e1]
      have e2 : G (H (Nat.iterate F (N₁ * N₂ - 1) v)) = v := by
        have eFL := hFL v hvV
        rw [hL1, Function.iterate_succ_apply'] at eFL
        exact eFL
      rw [e2]
  · intro w hw
    have hwV : w ∈ Q₂.vars := mem_vars_iff.mpr hw
    refine ⟨G w, hGeq w hwV, ?_⟩
    have hGwV : G w ∈ Q₁.vars := hGmem w hwV
    have htfw : termIterate h g (N₁ * N₂ - 1) (G w) =
        .var (Nat.iterate F (N₁ * N₂ - 1) (G w)) := htf_var _ _ hGwV
    rw [htfw]
    have hFGw : Nat.iterate F (N₁ * N₂ - 1) (G w) ∈ Q₁.vars := hFmapsIt _ _ hGwV
    have e1 : h (Nat.iterate F (N₁ * N₂ - 1) (G w)) =
        .var (H (Nat.iterate F (N₁ * N₂ - 1) (G w))) := hHeq _ hFGw
    have e2 : H (Nat.iterate F (N₁ * N₂ - 1) (G w)) = w := by
      have ec := hcomm (N₁ * N₂ - 1) w hwV
      have eEL := hEL w hwV
      rw [hL1] at eEL
      rw [ec]
      exact eEL
    change h (Nat.iterate F (N₁ * N₂ - 1) (G w)) = .var w
    rw [e1, e2]

/-- **Cores are unique up to isomorphism.** If `Q` is admissible over `S` and `Q₁` and `Q₂` are
cores of `Q`, then `Q₁` and `Q₂` are isomorphic. -/
theorem IsCore.iso {S : Schema} {Q Q₁ Q₂ : Query} (hQ : Q.Admissible S) (h₁ : IsCore Q₁ Q)
    (h₂ : IsCore Q₂ Q) : Iso Q₁ Q₂ := by
  exact (h₁.isMinimization hQ).iso (h₂.isMinimization hQ)

/-- The answer set of a union `U` of queries on `D`: the tuples that are answers of some
disjunct of `U`, with assignments ranging over all of `ℕ`. -/
def uanswers (D : DB) (U : List Query) : Set (List ℕ) :=
  {t | ∃ q ∈ U, t ∈ answers D q}

/-- Containment of unions of queries: on every database, every answer of the union `U` is an
answer of the union `U'`. -/
def UContained (U U' : List Query) : Prop :=
  ∀ D : DB, uanswers D U ⊆ uanswers D U'

/-- **Unions of conjunctive queries over a schema, with a shared head.** The list `U` is a union
over `S` with head list `H` when it has at least one disjunct, every disjunct is admissible over
`S`, and every disjunct has exactly the head list `H`, repetitions included. Equal head length
alone does not suffice. -/
structure UCQAdmissible (S : Schema) (H : List Term) (U : List Query) : Prop where
  /-- The union has at least one disjunct. -/
  ne_nil : U ≠ []
  /-- Every disjunct is admissible over the schema. -/
  admissible : ∀ q ∈ U, q.Admissible S
  /-- Every disjunct has the head list `H`. -/
  head_eq : ∀ q ∈ U, q.head = H

/-- **Containment of unions of conjunctive queries.** The following are equivalent: (1) on every
database, every answer of `U` is an answer of `U'`; (2) for each disjunct `q` of `U`, some
disjunct `q'` of `U'` contains `q` on every database. Unions of conjunctive queries over a schema
with a shared head list (`UCQAdmissible`) are a special case. -/
theorem ucontained_iff (U U' : List Query) :
    UContained U U' ↔ ∀ q ∈ U, ∃ q' ∈ U', Contained q q' := by
  constructor
  · intro hU q hq
    set N := (q.consts ++ U'.flatMap Query.consts).sum + 1 with hN
    have hmem : q.head.map (Term.eval (freeze N)) ∈ answers (canonDB N q) q :=
      ⟨freeze N, satisfies_canonDB N q, rfl⟩
    have hUmem : q.head.map (Term.eval (freeze N)) ∈ uanswers (canonDB N q) U :=
      ⟨q, hq, hmem⟩
    have hU'mem := hU (canonDB N q) hUmem
    obtain ⟨q', hq', hmem'⟩ := hU'mem
    refine ⟨q', hq', (contained_iff_mem_answers_canonDB q q' N ?_).mpr hmem'⟩
    intro c hc
    have hc' : c ∈ q.consts ++ U'.flatMap Query.consts := by
      rw [List.mem_append] at hc ⊢
      cases hc with
      | inl h => exact Or.inl h
      | inr h =>
        refine Or.inr ?_
        rw [List.mem_flatMap]
        exact ⟨q', hq', h⟩
    have hle := List.le_sum_of_mem hc'
    omega
  · intro h D t ht
    obtain ⟨q, hq, hmem⟩ := ht
    obtain ⟨q', hq', hC⟩ := h q hq
    exact ⟨q', hq', (contained_iff_answers_subset q q').mp hC D hmem⟩

/-- **Containment of unions by homomorphisms.** A union `U` of queries is contained in a union
`U'` exactly when for every disjunct `q` of `U` some homomorphism maps some disjunct of `U'` to
`q`. Unions over a schema with a shared head list (`UCQAdmissible`) are a special case. -/
theorem ucontained_iff_hom (U U' : List Query) :
    UContained U U' ↔ ∀ q ∈ U, ∃ q' ∈ U', ∃ h, Hom q' q h := by
  rw [ucontained_iff U U']
  constructor
  · intro h q hq
    obtain ⟨q', hq', hC⟩ := h q hq
    obtain ⟨h, hh⟩ := (contained_iff_hom q q').mp hC
    exact ⟨q', hq', h, hh⟩
  · intro h q hq
    obtain ⟨q', hq', h, hh⟩ := h q hq
    exact ⟨q', hq', (contained_iff_hom q q').mpr ⟨h, hh⟩⟩

/-- **Every conjunctive query has a core, and every core is a minimization.** For a query `Q`
admissible over a schema `S`, some query is a core of `Q` (`IsCore`), and every core of `Q` is a
minimization of `Q` over `S` (`IsMinimization`).

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Proposition 16.4 and Lemma 16.5 (p. 126). -/
theorem exists_isCore_and_isMinimization {S : Schema} {Q : Query} (hQ : Q.Admissible S) :
    (∃ Q', IsCore Q' Q) ∧ ∀ Q', IsCore Q' Q → IsMinimization S Q' Q :=
  ⟨(exists_isCore hQ).imp fun _ h => h.1, fun _ h => h.isMinimization hQ⟩

end Cslib.Databases.ConjunctiveQueries.WithConstants
