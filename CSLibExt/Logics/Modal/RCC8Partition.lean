/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.RCC8

/-!
# The partition of pairs by the RCC8 relations

Exactly one RCC8 relation holds between any two nonempty regular closed regions.
The key topological fact is that a nonempty regular closed set has nonempty interior,
so comparable regions cannot have disjoint interiors.

See Lutz and Wolter, *Modal logics of topological relations*,
[arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), §2, pp. 4–6.
-/

public section

namespace Cslib.Modal.RCC8

variable {X : Type*} [TopologicalSpace X]

private theorem interiors_not_disjoint (s t : Region X) (hst : s.carrier ⊆ t.carrier) :
    ¬ Disjoint (interior s.carrier) (interior t.carrier) := by
  have hn : (closure (interior s.carrier)).Nonempty := s.closure_interior.symm ▸ s.nonempty
  obtain ⟨x, hx⟩ := closure_nonempty_iff.mp hn
  exact fun h => Set.disjoint_left.mp h hx (interior_mono hst hx)

private theorem carriers_not_disjoint (s t : Region X)
    (hi : ¬ Disjoint (interior s.carrier) (interior t.carrier)) :
    ¬ Disjoint s.carrier t.carrier :=
  fun h => hi (Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp h (interior_subset hx) (interior_subset hy))

private noncomputable def classify (s t : Region X) : Rel := by
  classical
  exact if s.carrier = t.carrier then .eq
    else if Disjoint s.carrier t.carrier then .dc
    else if Disjoint (interior s.carrier) (interior t.carrier) then .ec
    else if s.carrier ⊆ t.carrier then
      if s.carrier ⊆ interior t.carrier then .ntpp else .tpp
    else if t.carrier ⊆ s.carrier then
      if t.carrier ⊆ interior s.carrier then .ntppi else .tppi
    else .po

private theorem classify_eq_of_holds {r : Rel} {s t : Region X} (h : r.Holds s t) :
    classify s t = r := by
  classical
  cases r with
  | eq =>
    have he : s.carrier = t.carrier := h
    simp only [classify, ite_eq_left he]
  | dc =>
    have hd : Disjoint s.carrier t.carrier := h
    have he : s.carrier ≠ t.carrier := fun he =>
      carriers_not_disjoint s t (interiors_not_disjoint s t he.le) hd
    simp only [classify, ite_eq_right he, ite_eq_left hd]
  | ec =>
    obtain ⟨hi, hd⟩ := h
    have he : s.carrier ≠ t.carrier := fun he => interiors_not_disjoint s t he.le hi
    simp only [classify, ite_eq_right he, ite_eq_right hd, ite_eq_left hi]
  | po =>
    obtain ⟨hi, hs, ht⟩ := h
    have he : s.carrier ≠ t.carrier := fun he => hs he.le
    simp only [classify, ite_eq_right he, ite_eq_right (carriers_not_disjoint s t hi),
      ite_eq_right hi,
      ite_eq_right hs, ite_eq_right ht]
  | tpp =>
    obtain ⟨hs, hsi, he⟩ := h
    have hi := interiors_not_disjoint s t hs
    simp only [classify, ite_eq_right he, ite_eq_right (carriers_not_disjoint s t hi),
      ite_eq_right hi,
      ite_eq_left hs, ite_eq_right hsi]
  | ntpp =>
    obtain ⟨hsi, he⟩ := h
    have hs : s.carrier ⊆ t.carrier := hsi.trans interior_subset
    have hi := interiors_not_disjoint s t hs
    simp only [classify, ite_eq_right he, ite_eq_right (carriers_not_disjoint s t hi),
      ite_eq_right hi,
      ite_eq_left hs, ite_eq_left hsi]
  | tppi =>
    obtain ⟨ht, hti, he⟩ := h
    have hs : ¬ s.carrier ⊆ t.carrier := fun hs => he (ht.antisymm hs)
    have hi : ¬ Disjoint (interior s.carrier) (interior t.carrier) :=
      fun h' => interiors_not_disjoint t s ht h'.symm
    simp only [classify, ite_eq_right (Ne.symm he), ite_eq_right (carriers_not_disjoint s t hi),
      ite_eq_right hi,
      ite_eq_right hs, ite_eq_left ht, ite_eq_right hti]
  | ntppi =>
    obtain ⟨hti, he⟩ := h
    have ht : t.carrier ⊆ s.carrier := hti.trans interior_subset
    have hs : ¬ s.carrier ⊆ t.carrier := fun hs => he (ht.antisymm hs)
    have hi : ¬ Disjoint (interior s.carrier) (interior t.carrier) :=
      fun h' => interiors_not_disjoint t s ht h'.symm
    simp only [classify, ite_eq_right (Ne.symm he), ite_eq_right (carriers_not_disjoint s t hi),
      ite_eq_right hi,
      ite_eq_right hs, ite_eq_left ht, ite_eq_left hti]

/-- If two RCC8 labels hold on the same ordered pair of regions, then they are equal. -/
theorem rel_eq_of_holds {r q : Rel} {s t : Region X} (hr : r.Holds s t) (hq : q.Holds s t) :
    r = q :=
  (classify_eq_of_holds hr).symm.trans (classify_eq_of_holds hq)

/-- The eight RCC8 relations are jointly exhaustive and pairwise disjoint on regions. -/
theorem existsUnique_rel (s t : Region X) : ∃! r : Rel, r.Holds s t := by
  obtain ⟨r, hr⟩ := exists_rel s t
  exact ⟨r, hr, fun _ hq => rel_eq_of_holds hq hr⟩

end Cslib.Modal.RCC8
