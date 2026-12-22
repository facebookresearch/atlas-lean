/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Reconstructing two tables from merged collision reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionaries and hash collisions, pp. 66–67. Vadhan studies dictionary hashing and
collisions. The unnamed two-table observation, maximal-fiber characterization and orientation
freedom are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.MergedAddressConflictCliques
open Finset
variable {I B C : Type*} [Fintype I] [DecidableEq B] [DecidableEq C]

/-- **Keys mutually conflicting in two unnamed tables.** For each pair of keys in
the set at least one address coordinate agrees. The report does not specify which table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionaries and hash collisions, pp. 66–67. Vadhan discusses dictionary collisions. The
merged pair report for two address maps is defined here. -/
def clique (h : I → B) (g : I → C) (S : Finset I) := ∀ i ∈ S,∀ j ∈ S,h i=h j ∨ g i=g j

private theorem base {D E : Type*} [DecidableEq D] (f : I → D) (u : I → E) (i : I) :
      clique f u (univ.filter (fun k ↦ f k=f i)) := by
    intro a ha b hb; exact Or.inl ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

omit [Fintype I] in
private theorem force {D E : Type*} (f : I → D) (u : I → E) {i j : I} (T : Finset I)
      (hit : clique f u T) (it : i ∈ T) (jt : j ∈ T) (same : f i = f j) (ne : u i ≠ u j) :
      ∀ a ∈ T,f a=f i := by
    intro a ha; rcases hit a ha i it with v|v; · exact v
    rcases hit a ha j jt with e|e; · exact e.trans same.symm
    exact (ne (v.symm.trans e)).elim

/-- **The large maximal cliques recover all nontrivial fibers.** For two tables on
finitely many keys suppose the joint address pair separates keys. Then a set with at least
two keys is a maximal mutually conflicting set exactly when it is a whole fiber in one of
the two tables. Thus the unnamed collision reports determine the pooled family of such
buckets, without returning either address names or the side of the table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionaries and hash collisions, pp. 66–67. Vadhan describes the collision of dictionary
keys. This reconstruction from pooled address comparisons is proved here. -/
theorem recover (h : I → B) (g : I → C) (inj : Function.Injective fun i ↦ (h i, g i))
    (S : Finset I) (large : 1 < S.card) :
    let fibers := fun (f : I → B) i ↦ univ.filter (fun j ↦ f j=f i)
    (clique h g S ∧ ∀ T : Finset I,S⊆T → clique h g T → T=S) ↔
      ∃ i ∈ S,S=fibers h i ∨ S=univ.filter (fun j ↦ g j=g i) := by
  classical
  intro fibers; obtain ⟨i,hi,j,hj,diff⟩ := one_lt_card.mp large
  have unique (i j : I) (a : h i=h j) (b : g i=g j) : i=j := inj (Prod.ext a b)
  have flip T : clique h g T ↔ clique g h T := by
    constructor <;> intro ok a ha b hb <;> exact (ok a ha b hb).symm
  constructor
  · rintro ⟨hit,maximal⟩; refine ⟨i,hi,?_⟩; rcases hit i hi j hj with equal|equal
    · have ne : g i≠g j := fun e ↦ diff (unique i j equal e)
      left; apply Eq.symm; apply maximal _ _ (base h g i)
      exact fun a ha ↦ mem_filter.mpr ⟨mem_univ _,force h g S hit hi hj equal ne a ha⟩
    · have ne : h i≠h j := fun e ↦ diff (unique i j e equal)
      right; apply Eq.symm; apply maximal _ _ ((flip _).mpr (base g h i))
      exact fun a ha ↦ mem_filter.mpr ⟨mem_univ _,force g h S ((flip S).mp hit) hi hj equal ne a ha⟩
  · rintro ⟨k,hk,one|two⟩
    · have f (a : I) : a∈S ↔ h a=h k := by rw [one]; simp [fibers]
      refine ⟨one ▸ base h g k,?_⟩; intro T sub hit; apply Subset.antisymm _ sub
      have eq := ((f i).mp hi).trans ((f j).mp hj).symm
      intro a ha; apply (f a).mpr; exact (force h g T hit (sub hi) (sub hj) eq
        (fun e ↦ diff (unique i j eq e)) a ha).trans ((f i).mp hi)
    · have f (a : I) : a∈S ↔ g a=g k := by rw [two]; simp
      refine ⟨two ▸ (flip _).mpr (base g h k),?_⟩; intro T sub hit; apply Subset.antisymm _ sub
      have eq := ((f i).mp hi).trans ((f j).mp hj).symm
      intro a ha; apply (f a).mpr; exact (force g h T ((flip _).mp hit) (sub hi) (sub hj) eq
        (fun e ↦ diff (unique i j e eq)) a ha).trans ((f i).mp hi)

omit [Fintype I] in
/-- **Relative table sides are fixed on overlap components.** A side assignment for
a family of pooled nontrivial fibers must put different intersecting fibers on opposite sides.
Given one valid assignment, another satisfies this condition exactly when its flip relative to
the first is constant along every path of overlapping fibers. Each connected component can
therefore reverse its two side labels independently.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionaries and hash collisions, pp. 66–67. Vadhan discusses hash tables. The
overlap-path description of ambiguous side assignments is proved here. -/
theorem sides (F : Finset (Finset I)) (p q : F → Bool) :
    let edge := fun (s t : F) ↦ s≠t ∧ ∃ i,i∈s.val ∧ i∈t.val
    let ok := fun (b : F → Bool) ↦ ∀ s t,edge s t → b s≠b t
    ok p → (ok q ↔ ∀ s t,Relation.ReflTransGen edge s t → (p s ^^ q s)=(p t ^^ q t)) := by
  intro edge ok valid; constructor
  · intro good s t path; induction path with
    | refl => rfl
    | @tail t u _ h ih =>
      apply ih.trans; have a := valid _ _ h; have b := good _ _ h
      cases x : p t <;> cases y : p u <;> cases v : q t <;> cases w : q u <;> simp_all
  · intro all s t h; have e := all s t (.single h); have a := valid _ _ h
    cases x : p s <;> cases y : p t <;> cases u : q s <;> cases v : q t <;> simp_all

end MathlibExt.Combinatorics.MergedAddressConflictCliques
