/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TableauChaseChurchRosser

/-!
# Containment of tableau queries under functional and join dependencies via the chase

On relations satisfying the dependencies a tableau query and its chase have the same answers,
which gives one direction. For the other, the rows of the chase of the first query, read as a
relation whose values are the variables, satisfy the dependencies because the chase is terminal.
The summary of that chase is an answer on this relation, hence an answer of the second query and
of its chase; the valuation behind it maps the rows of the second chase to rows of the first and
its summary to the first summary, so composing with it turns every answer of the first chase into
an answer of the second.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995;
authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 8.4.8 (p. 177).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Databases.TableauChase

universe u

variable {A : Type*} {V : Type u} {O : Type*} [Fintype A] [DecidableEq A] [LinearOrder V]
  [Finite O] {F : Finset (FD A)} {J : Finset (JD A)}

/-- The rows of a terminal tableau query, read as a relation whose values are its variables,
form a relation over the input schema satisfying the dependencies, on which the summary is an
answer. -/
private theorem canonical_relation (hJ : ∀ j ∈ J, j.IsOver Finset.univ)
    {q : TableauQuery A V O} (ht : IsTerminal F J q) :
    IsOver Finset.univ (q.rows.image (TableauQuery.valuate id)) ∧
      SatisfiesOn F Finset.univ (q.rows.image (TableauQuery.valuate id)) ∧
      (∀ j ∈ J, j.HoldsIn (q.rows.image (TableauQuery.valuate id))) := by
  have hSat : q.Satisfies F J := (isTerminal_iff_satisfies hJ q).mp ht
  refine ⟨?_, ?_, hSat.2⟩
  · intro t ht
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
    intro b
    simp [TableauQuery.valuate]
  · have hSatV : Satisfies (↑q.rows : Set (A → V)) F := hSat.1
    intro X _ Y _ hXY t₁ ht₁ t₂ ht₂ hagree a ha
    rw [Finset.mem_coe] at ht₁ ht₂
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp ht₂
    have hagV : ∀ b ∈ X, u₁ b = u₂ b := fun b hb => by
      have h := hagree b hb
      simpa [TableauQuery.valuate] using h
    have huv := Derives.sound hSatV hXY u₁ (Finset.mem_coe.mpr hu₁) u₂
      (Finset.mem_coe.mpr hu₂) hagV a ha
    simp [TableauQuery.valuate, huv]

omit [DecidableEq A] in
/-- A valuation mapping the rows of `q₂` into the rows of `q₁`, read as a relation over the
variables, and the summary of `q₂` to that of `q₁`, gives containment on every relation. -/
private theorem answers_subset_of_hom {D : Type*} {q₁ q₂ : TableauQuery A V O} {ν : V → V}
    (hrows : ∀ u ∈ q₂.rows, TableauQuery.valuate ν u ∈ q₁.rows.image (TableauQuery.valuate id))
    (hsum : TableauQuery.valuate ν q₂.summary = TableauQuery.valuate id q₁.summary)
    (r : Finset (Tuple A D)) : q₁.answers r ⊆ q₂.answers r := by
  rintro s ⟨μ, hμ, rfl⟩
  refine ⟨μ ∘ ν, fun u hu => ?_, ?_⟩
  · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (hrows u hu)
    have hw' : w = ν ∘ u := by
      funext b
      have h := congrFun hwe b
      simpa [TableauQuery.valuate] using h
    have := hμ w hw
    rw [hw'] at this
    exact this
  · funext o
    have h := congrFun hsum o
    simp only [TableauQuery.valuate, Option.some.injEq, id] at h
    simp [TableauQuery.valuate, h]

/-- **Containment of tableau queries under functional and join dependencies via the chase.**
For a finite input attribute type `A`, finite sets `F` of functional and `J` of join dependencies
with every `j ∈ J` over the input schema, and tableau queries `q₁`, `q₂` without constants with
variables in `V`:

1. `q₁ ⊆_F q₂`, that is, `q₁(r) ⊆ q₂(r)` for every relation `r` over the input schema, with
   values in any type `D` in the universe of `V`, that satisfies `F` and `J`, holds if and only
   if `chase(q₁) ⊆ chase(q₂)` on every relation; and
2. `q₁ ≡_F q₂` holds if and only if the two chases have the same answers on every relation.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995;
authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 8.4.8 (p. 177). -/
theorem contained_iff_chase_contained (hJ : ∀ j ∈ J, j.IsOver Finset.univ)
    (q₁ q₂ : TableauQuery A V O) :
    ((∀ (D : Type u) [DecidableEq D] (r : Finset (Tuple A D)), IsOver Finset.univ r →
        SatisfiesOn F Finset.univ r → (∀ j ∈ J, j.HoldsIn r) → q₁.answers r ⊆ q₂.answers r) ↔
      ∀ (D : Type u) (r : Finset (Tuple A D)),
        (chase F J hJ q₁).answers r ⊆ (chase F J hJ q₂).answers r) ∧
    ((∀ (D : Type u) [DecidableEq D] (r : Finset (Tuple A D)), IsOver Finset.univ r →
        SatisfiesOn F Finset.univ r → (∀ j ∈ J, j.HoldsIn r) → q₁.answers r = q₂.answers r) ↔
      ∀ (D : Type u) (r : Finset (Tuple A D)),
        (chase F J hJ q₁).answers r = (chase F J hJ q₂).answers r) := by
  have key : ∀ q₁ q₂ : TableauQuery A V O,
      ((∀ (D : Type u) [DecidableEq D] (r : Finset (Tuple A D)), IsOver Finset.univ r →
        SatisfiesOn F Finset.univ r → (∀ j ∈ J, j.HoldsIn r) → q₁.answers r ⊆ q₂.answers r) ↔
      ∀ (D : Type u) (r : Finset (Tuple A D)),
        (chase F J hJ q₁).answers r ⊆ (chase F J hJ q₂).answers r) := by
    intro q₁ q₂
    constructor
    · intro hC
      obtain ⟨hr, hF, hJr⟩ := canonical_relation hJ (isTerminal_chase (F := F) hJ q₁)
      set r₀ := (chase F J hJ q₁).rows.image (TableauQuery.valuate (id : V → V))
      have hmem : TableauQuery.valuate id (chase F J hJ q₁).summary ∈
          (chase F J hJ q₁).answers r₀ :=
        ⟨id, fun u hu => Finset.mem_image_of_mem _ hu, rfl⟩
      rw [answers_chase hJ q₁ hr hF hJr] at hmem
      have hmem₂ := hC V r₀ hr hF hJr hmem
      rw [← answers_chase hJ q₂ hr hF hJr] at hmem₂
      obtain ⟨ν, hν, hsum⟩ := hmem₂
      exact fun D r => answers_subset_of_hom hν hsum.symm r
    · intro hC D _ r hr hF hJr
      rw [← answers_chase hJ q₁ hr hF hJr, ← answers_chase hJ q₂ hr hF hJr]
      exact hC D r
  refine ⟨key q₁ q₂, ⟨fun h D r => ?_, fun h D _ r hr hF hJr => ?_⟩⟩
  · exact Set.Subset.antisymm
      ((key q₁ q₂).1 (fun D _ r hr hF hJr => (h D r hr hF hJr).subset) D r)
      ((key q₂ q₁).1 (fun D _ r hr hF hJr => (h D r hr hF hJr).symm.subset) D r)
  · rw [← answers_chase hJ q₁ hr hF hJr, ← answers_chase hJ q₂ hr hF hJr]
    exact h D r

end Cslib.Databases.TableauChase
