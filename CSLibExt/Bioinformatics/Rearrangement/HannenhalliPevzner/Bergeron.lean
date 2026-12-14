/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Relation

/-!
# Safe oriented vertices of an overlap graph

On a finite graph with oriented and unoriented vertices, reversing an oriented vertex `v` toggles
the orientation of the closed neighbourhood of `v` and complements the edges inside it. The *score*
of an oriented vertex is the number of oriented vertices after the reversal, `T + U - O - 1`, where
`T` is the number of oriented vertices and `U`, `O` the numbers of unoriented and oriented
neighbours of the vertex. For an oriented vertex of maximal score, no component with an edge of
the new graph that meets the neighbourhood of `v` is entirely unoriented (`no_new_unoriented`).

## References

* [A. Bergeron, *A very elementary presentation of the Hannenhalli–Pevzner theory*
  (Theorem 1)][bergeron2001hp]
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

variable {V : Type*} [Fintype V]

open Classical in
/-- The oriented vertices. -/
noncomputable def oSet (o : V → Prop) : Finset V := Finset.univ.filter o

open Classical in
/-- The unoriented neighbours of `u`. -/
noncomputable def uNbrs (Q : V → V → Prop) (o : V → Prop) (u : V) : Finset V :=
  Finset.univ.filter fun t => Q u t ∧ ¬ o t

open Classical in
/-- The oriented neighbours of `u`. -/
noncomputable def oNbrs (Q : V → V → Prop) (o : V → Prop) (u : V) : Finset V :=
  Finset.univ.filter fun t => Q u t ∧ o t

/-- The number of oriented vertices after reversing `u`. -/
noncomputable def score (Q : V → V → Prop) (o : V → Prop) (u : V) : ℤ :=
  (oSet o).card + (uNbrs Q o u).card - (oNbrs Q o u).card - 1

theorem mem_uNbrs {Q : V → V → Prop} {o : V → Prop} {u t : V} :
    t ∈ uNbrs Q o u ↔ Q u t ∧ ¬ o t := by
  classical
  unfold uNbrs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_oNbrs {Q : V → V → Prop} {o : V → Prop} {u t : V} :
    t ∈ oNbrs Q o u ↔ Q u t ∧ o t := by
  classical
  unfold oNbrs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **A vertex of maximal score creates no unoriented component with an edge.** Here `Q` and `Q'`
are the adjacency before and after the reversal of `v`, `o` and `o'` the orientation, and `X` the
closed neighbourhood of `v`: the adjacency of two vertices of `X` is complemented, the
orientation of a vertex of `X` is toggled, and nothing else changes.

Source: [A. Bergeron, *A very elementary presentation of the Hannenhalli–Pevzner theory*
(Theorem 1)][bergeron2001hp]. The statement for this abstract graph, and its proof after the
source's, are derived here. -/
theorem no_new_unoriented {Q Q' : V → V → Prop} {o o' X : V → Prop} {v : V}
    (hsymm : ∀ s t, Q s t → Q t s) (hirr : ∀ s, ¬ Q s s) (hirr' : ∀ s, ¬ Q' s s)
    (hQ' : ∀ s t, s ≠ t → (Q' s t ↔ (Q s t ↔ ¬ (X s ∧ X t))))
    (ho' : ∀ t, o' t ↔ (o t ↔ ¬ X t))
    (hX : ∀ t, X t ↔ (t = v ∨ Q v t)) (hv : o v)
    (hmax : ∀ u, o u → score Q o u ≤ score Q o v)
    {w : V} (hw : X w) (hnb : ∃ s, Q' w s) :
    ∃ t, Relation.ReflTransGen Q' w t ∧ o' t := by
  classical
  by_contra hall
  push Not at hall
  -- `v` itself is isolated after the reversal
  have hiso : ∀ s, ¬ Q' v s := by
    intro s hs
    have hsv : v ≠ s := fun e => hirr' v (e ▸ hs)
    have hXv : X v := (hX v).mpr (Or.inl rfl)
    have := (hQ' v s hsv).mp hs
    by_cases hXs : X s
    · rcases (hX s).mp hXs with e | e
      · exact hsv e.symm
      · exact (this.mp e) ⟨hXv, hXs⟩
    · have : Q v s := this.mpr (fun h => hXs h.2)
      exact hXs ((hX s).mpr (Or.inr this))
  have hwv : w ≠ v := by
    rintro rfl
    obtain ⟨s, hs⟩ := hnb
    exact hiso s hs
  have hvw : Q v w := ((hX w).mp hw).resolve_left hwv
  have hnow : ¬ o' w := hall w Relation.ReflTransGen.refl
  have hoW : o w := by
    by_contra hc
    exact hnow ((ho' w).mpr ⟨fun h => absurd h hc, fun h => absurd hw h⟩)
  -- unoriented neighbours of `v` are unoriented neighbours of `w`
  have hUsub : uNbrs Q o v ⊆ uNbrs Q o w := by
    intro t ht
    obtain ⟨hvt, hot⟩ := mem_uNbrs.mp ht
    rw [mem_uNbrs]
    refine ⟨?_, hot⟩
    by_contra hwt
    have htw : w ≠ t := fun e => hot (e ▸ hoW)
    have hXt : X t := (hX t).mpr (Or.inr hvt)
    have hq : Q' w t := (hQ' w t htw).mpr ⟨fun h => absurd h hwt, fun h => absurd ⟨hw, hXt⟩ h⟩
    have := hall t (Relation.ReflTransGen.single hq)
    exact this ((ho' t).mpr ⟨fun h => absurd h hot, fun h => absurd hXt h⟩)
  -- oriented neighbours of `w` are `v` or oriented neighbours of `v`
  have hOsub : oNbrs Q o w ⊆ insert v ((oNbrs Q o v).erase w) := by
    intro t ht
    obtain ⟨hwt, hot⟩ := mem_oNbrs.mp ht
    have htw : t ≠ w := fun e => hirr w (e ▸ hwt)
    by_cases htv : t = v
    · exact Finset.mem_insert.mpr (Or.inl htv)
    refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨htw, mem_oNbrs.mpr ⟨?_, hot⟩⟩))
    by_contra hvt
    have hXt : ¬ X t := fun h => ((hX t).mp h).elim htv hvt
    have hq : Q' w t := (hQ' w t (Ne.symm htw)).mpr ⟨fun _ => fun h => hXt h.2, fun _ => hwt⟩
    have := hall t (Relation.ReflTransGen.single hq)
    exact this ((ho' t).mpr ⟨fun _ => hXt, fun _ => hot⟩)
  have hwO : w ∈ oNbrs Q o v := mem_oNbrs.mpr ⟨hvw, hoW⟩
  have hvnot : v ∉ (oNbrs Q o v).erase w := fun h =>
    hirr v (mem_oNbrs.mp (Finset.mem_of_mem_erase h)).1
  have c1 := Finset.card_le_card hUsub
  have c2 := Finset.card_le_card hOsub
  have c3 : (insert v ((oNbrs Q o v).erase w)).card = (oNbrs Q o v).card := by
    rw [Finset.card_insert_of_notMem hvnot, Finset.card_erase_of_mem hwO]
    have := Finset.card_pos.mpr ⟨w, hwO⟩
    omega
  have hmw := hmax w hoW
  unfold score at hmw
  have hUeq : uNbrs Q o w = uNbrs Q o v :=
    (Finset.eq_of_subset_of_card_le hUsub (by omega)).symm
  have hOeq : oNbrs Q o w = insert v ((oNbrs Q o v).erase w) :=
    Finset.eq_of_subset_of_card_le hOsub (by omega)
  -- hence `w` is isolated after the reversal
  obtain ⟨s, hs⟩ := hnb
  have hsw : w ≠ s := fun e => hirr' w (e ▸ hs)
  have hq := (hQ' w s hsw).mp hs
  by_cases hXs : X s
  · have hnq : ¬ Q w s := fun h => (hq.mp h) ⟨hw, hXs⟩
    rcases (hX s).mp hXs with e | e
    · exact hnq (e ▸ hsymm _ _ hvw)
    · by_cases hos : o s
      · have : s ∈ oNbrs Q o w := by
          rw [hOeq]
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
            ⟨fun h => hsw h.symm |>.elim, mem_oNbrs.mpr ⟨e, hos⟩⟩))
        exact hnq (mem_oNbrs.mp this).1
      · have : s ∈ uNbrs Q o w := by
          rw [hUeq]; exact mem_uNbrs.mpr ⟨e, hos⟩
        exact hnq (mem_uNbrs.mp this).1
  · have hQws : Q w s := hq.mpr (fun h => hXs h.2)
    by_cases hos : o s
    · have : s ∈ oNbrs Q o w := mem_oNbrs.mpr ⟨hQws, hos⟩
      rw [hOeq] at this
      rcases Finset.mem_insert.mp this with e | e
      · exact hXs ((hX s).mpr (Or.inl e))
      · exact hXs ((hX s).mpr (Or.inr (mem_oNbrs.mp (Finset.mem_of_mem_erase e)).1))
    · have : s ∈ uNbrs Q o w := mem_uNbrs.mpr ⟨hQws, hos⟩
      rw [hUeq] at this
      exact hXs ((hX s).mpr (Or.inr (mem_uNbrs.mp this).1))

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
