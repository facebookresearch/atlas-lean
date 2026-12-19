/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryCores

/-!
# Removing redundant atoms computes a core

Start from the atoms of a conjunctive query and, while some atom can be removed so that every
head term still occurs in a remaining atom and a homomorphism fixing the head maps the current
atoms to the remaining ones, remove such an atom. Every run of this procedure removes at most
as many atoms as the query has, and whatever atoms it chooses, the query with the original head
and the final atoms is a core of the original query.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Algorithm 4 (ComputeCore) and Lemma 16.6
(pp. 126–127).
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The query with head list `H` whose body lists the atoms of the finite set `S`. -/
noncomputable def Query.ofAtoms (H : List Term) (S : Finset (ℕ × List Term)) : Query :=
  ⟨H, S.toList⟩

/-- The atom set of `Query.ofAtoms H S` is `S`. -/
theorem Query.atoms_ofAtoms (H : List Term) (S : Finset (ℕ × List Term)) :
    (Query.ofAtoms H S).atoms = S :=
  Finset.toList_toFinset S

/-- **One removal step.** The set `S'` arises from the set `S` of atoms by removing an atom `a`
of `S` such that every term of the head list `H` occurs in an atom of `S'`, and some
homomorphism maps the query with head `H` and atoms `S` to the query with head `H` and atoms
`S'`. -/
def RemovesAtom (H : List Term) (S S' : Finset (ℕ × List Term)) : Prop :=
  ∃ a ∈ S, S' = S.erase a ∧ (∀ t ∈ H, ∃ b ∈ S', t ∈ b.2) ∧
    ∃ h, Hom (Query.ofAtoms H S) (Query.ofAtoms H S') h

/-- A removal step removes exactly one atom. -/
theorem RemovesAtom.card_add_one {H : List Term} {S S' : Finset (ℕ × List Term)}
    (h : RemovesAtom H S S') : S'.card + 1 = S.card := by
  obtain ⟨a, ha, rfl, -, -⟩ := h
  exact Finset.card_erase_add_one ha

/-- **Removing redundant atoms computes a core.** Let `Q` be a conjunctive query admissible
over a schema. Every run of `n` removal steps (`RemovesAtom`) starting from the atoms of `Q`
has `n` at most the number of atoms of `Q`; and if a run reaches a set `S` of atoms from which
no atom can be removed, then the query with the head of `Q` and the atoms `S` is a core of `Q`
(`IsCore`), whatever atoms the run removed.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Algorithm 4 (ComputeCore) and Lemma 16.6
(pp. 126–127). -/
theorem removesAtom_isCore {Sch : Schema} {Q : Query} (hQ : Q.Admissible Sch) :
    (∀ (n : ℕ) (f : ℕ → Finset (ℕ × List Term)), f 0 = Q.atoms →
      (∀ i < n, RemovesAtom Q.head (f i) (f (i + 1))) → n ≤ Q.size) ∧
    ∀ S, Relation.ReflTransGen (RemovesAtom Q.head) Q.atoms S →
      (∀ S', ¬ RemovesAtom Q.head S S') → IsCore (Query.ofAtoms Q.head S) Q := by
  have hcard : ∀ (n : ℕ) (f : ℕ → Finset (ℕ × List Term)), f 0 = Q.atoms →
      (∀ i < n, RemovesAtom Q.head (f i) (f (i + 1))) → (f n).card + n = Q.atoms.card := by
    intro n f h0 hs
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have h1 := (hs n (by omega)).card_add_one
      have h2 := ih fun i hi => hs i (by omega)
      omega
  have inv : ∀ S, Relation.ReflTransGen (RemovesAtom Q.head) Q.atoms S →
      S ⊆ Q.atoms ∧ (∀ t ∈ Q.head, ∃ b ∈ S, t ∈ b.2) ∧
        ∃ h, Hom Q (Query.ofAtoms Q.head S) h := by
    intro S hS
    induction hS with
    | refl =>
      refine ⟨subset_rfl, fun t ht => ?_, ⟨Term.var, (Hom.refl Q).1, fun a ha => ?_⟩⟩
      · obtain ⟨a, ha, hta⟩ := hQ.head_mem_body t ht
        exact ⟨a, List.mem_toFinset.mpr ha, hta⟩
      · exact Finset.mem_toList.mpr (List.mem_toFinset.mpr ((Hom.refl Q).2 a ha))
    | tail _ hstep ih =>
      obtain ⟨hsub, -, g, hg⟩ := ih
      obtain ⟨a, -, rfl, hhead', g', hg'⟩ := hstep
      exact ⟨(Finset.erase_subset _ _).trans hsub, hhead', ⟨_, Hom.comp hg hg'⟩⟩
  refine ⟨fun n f h0 hs => ?_, fun S hS hnf => ?_⟩
  · have := hcard n f h0 hs
    unfold Query.size
    omega
  obtain ⟨hsub, hhead, hhom⟩ := inv S hS
  refine ⟨rfl, by rw [Query.atoms_ofAtoms]; exact hsub, hhom, ?_⟩
  rintro Q'' hQ''h hss ⟨g, hg⟩
  rw [Query.atoms_ofAtoms] at hss
  obtain ⟨a, haS, haQ''⟩ := Finset.exists_of_ssubset hss
  have he : Q.head.map (Term.subst g) = Q.head := hg.1.trans hQ''h
  have hfix : ∀ t ∈ Q.head, t.subst g = t := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have := congrArg (fun l => l[i]?) he
    simpa [hi] using this
  have hmapS : ∀ b ∈ S, (b.1, b.2.map (Term.subst g)) ∈ S.erase a := by
    intro b hb
    have h1 : (b.1, b.2.map (Term.subst g)) ∈ Q''.body := hg.2 b (Finset.mem_toList.mpr hb)
    have h2 : (b.1, b.2.map (Term.subst g)) ∈ Q''.atoms := List.mem_toFinset.mpr h1
    refine Finset.mem_erase.mpr ⟨?_, hss.subset h2⟩
    rintro heq
    exact haQ'' (heq ▸ h2)
  refine hnf (S.erase a) ⟨a, haS, rfl, fun t ht => ?_, ⟨g, he, fun b hb => ?_⟩⟩
  · obtain ⟨b, hb, htb⟩ := hhead t ht
    refine ⟨_, hmapS b hb, ?_⟩
    rw [← hfix t ht]
    exact List.mem_map_of_mem htb
  · exact Finset.mem_toList.mpr (hmapS b (Finset.mem_toList.mp hb))

end Cslib.Databases.ConjunctiveQueries.WithConstants
