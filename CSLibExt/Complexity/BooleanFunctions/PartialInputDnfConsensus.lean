/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Complete positive evaluation of a DNF on partial inputs -/

@[expose] public section
namespace CubeConsensus
open Finset

/-- **A term fits a partial assignment if each of its specified bits is already fixed there.**
None means that the coordinate has not been set. Thus every term used here is a
consistent conjunction, with at most one literal at each coordinate.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies Boolean gates. The
partial-input convention is local. Defined here. -/
def Fits {I : Type*} (u v : I → Option Bool) := ∀ i b,u i=some b → v i=some b

/-- **Positive evaluation returns true as soon as any listed term fits.**
On a fully specified assignment this is ordinary disjunction of conjunctions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean disjunction
and conjunction. Defined here. -/
def Covered {I : Type*} (T : Finset (I → Option Bool)) (v : I → Option Bool) :=
  ∃ u ∈ T,Fits u v

/-- **A DNF detects every forced true value exactly when it contains all prime true cubes.**
A true cube is a partial assignment whose every total completion satisfies the DNF.
Prime means minimal in fixed literals among true cubes. The same complete detection
property is equivalent to a local test: whenever both choices at one unset coordinate
already contain a listed term, the common partial assignment also contains a term.
The primes alone form the least family giving the complete positive evaluation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean circuits. The
partial-input criterion is local. Proved here. -/
theorem consensus {I : Type*} [Finite I] (T : Finset (I → Option Bool)) :
    let full := fun (x : I → Bool) i => some (x i)
    let forces := fun v => ∀ x,Fits v (full x) → Covered T (full x)
    let prime := fun u => forces u ∧ ∀ v,Fits v u → forces v → v=u
    let complete := ∀ u,Covered T u ↔ forces u
    (complete ↔ ∀ u,prime u → u ∈ T) ∧ ∃ P : Finset (I → Option Bool),
      (∀ u,u ∈ P ↔ prime u) ∧ IsLeast {D | ∀ u,Covered D u ↔ forces u} P := by
  classical
  let _ := Fintype.ofFinite I
  intro full forces prime complete
  have refl (u : I → Option Bool) : Fits u u := fun _ _ => id
  have trans {a b c : I → Option Bool} (h : Fits a b) (g : Fits b c) : Fits a c :=
    fun i v m => g i v (h i v m)
  have sound {v} (m : Covered T v) : forces v := by
    rintro x ext; obtain ⟨u,um,h⟩ := m; exact ⟨u,um,trans h ext⟩
  let dom (u : I → Option Bool) := univ.filter (fun i => (u i).isSome)
  have sub {u v} (h : Fits u v) : dom u ⊆ dom v := by
    intro i m; obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp (mem_filter.mp m).2
    simp [dom,h i b e]
  have anti {u v} (h : Fits u v) (le : (dom v).card≤(dom u).card) : u=v := by
    have e := eq_of_subset_of_card_le (sub h) le; funext i; cases x : u i with
    | some a => exact (h i a x).symm
    | none => cases y : v i with
      | none => rfl
      | some b => have m : i ∈ dom v := by simp [dom,y]
                  rw [←e] at m; simp [dom,x] at m
  have below (u) (fu : forces u) : ∃ p,prime p ∧ Fits p u := by
    let S := univ.filter (fun v => Fits v u ∧ forces v)
    obtain ⟨p,m,low⟩ := exists_min_image S (fun x => (dom x).card)
      ⟨u,mem_filter.mpr ⟨mem_univ _,refl _,fu⟩⟩
    obtain ⟨pu,fp⟩ := (mem_filter.mp m).2; refine ⟨p,⟨fp,?_⟩,pu⟩; intro v vp fv
    exact anti vp (low v (mem_filter.mpr ⟨mem_univ _,trans vp pu,fv⟩))
  let P := univ.filter prime
  have pm (u) : u ∈ P ↔ prime u := by simp [P]
  refine ⟨?_,P,pm,?_,?_⟩
  · constructor
    · intro all' p ⟨fp,min'⟩; obtain ⟨u,um,up⟩ := (all' _).2 fp
      exact min' _ up (sound ⟨u,um,refl _⟩) ▸ um
    · intro all' u; refine ⟨sound,?_⟩; intro fu; obtain ⟨p,fp,pu⟩ := below _ fu
      exact ⟨p,all' p fp,pu⟩
  · intro u; constructor
    · rintro ⟨p,m,h⟩ x ux; exact ((pm _).1 m).1 x (trans h ux)
    · intro fu; obtain ⟨p,fp,pu⟩ := below _ fu; exact ⟨p,(pm _).2 fp,pu⟩
  · intro D exact' p m; obtain ⟨f,min'⟩ := (pm _).1 m
    obtain ⟨u,um,up⟩ := (exact' _).2 f
    exact min' _ up ((exact' u).1 ⟨u,um,refl _⟩) ▸ um

/-- **Merging opposite one-bit refinements is an exact local test of positive completeness.**
The splitting coordinate must be unset and the two refinements keep all other values.
It suffices to inspect this local implication, without a separate test on unassigned
inputs. The empty variable set is allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines Boolean evaluation.
The one-coordinate criterion is local. Proved here. -/
theorem splitTest {I : Type*} [Finite I] [DecidableEq I] (T : Finset (I → Option Bool)) :
    let full := fun (x : I → Bool) i => some (x i)
    let forces := fun v => ∀ x,Fits v (full x) → Covered T (full x)
    (∀ u,Covered T u ↔ forces u) ↔ ∀ u i,u i=none →
      Covered T (Function.update u i (some false)) →
        Covered T (Function.update u i (some true)) → Covered T u := by
  classical
  let _ := Fintype.ofFinite I
  intro full forces
  have trans {a b c : I → Option Bool} (h : Fits a b) (g : Fits b c) : Fits a c :=
    fun i v m => g i v (h i v m)
  have sound {u} (cv : Covered T u) : forces u := by
    rintro x ext; obtain ⟨v,vm,h⟩ := cv; exact ⟨v,vm,trans h ext⟩
  have below {u : I → Option Bool} {i} (e : u i=none) (b : Bool) :
      Fits u (Function.update u i (some b)) := by
    intro j a h; by_cases eq : j=i; · subst j; simp [e] at h
    simpa [Function.update_of_ne eq] using h
  constructor
  · intro all' u i _ lo hi; apply (all' u).2; intro x ext
    have fits : Fits (Function.update u i (some (x i))) (full x) := by
      intro j b h; by_cases eq : j=i; · subst j; simpa [full] using h
      exact ext j b (by simpa [Function.update_of_ne eq] using h)
    cases e : x i <;> rw [e] at fits
    · exact sound lo x fits
    · exact sound hi x fits
  · intro merge u; refine ⟨sound,?_⟩
    let free (u : I → Option Bool) := univ.filter (fun i => u i=none)
    induction n : (free u).card using Nat.strong_induction_on generalizing u with | ind n ih =>
      intro forced; by_cases non : (free u).Nonempty
      · obtain ⟨i,im⟩ := non; have no := (mem_filter.mp im).2
        have small (b) : (free (Function.update u i (some b))).card<(free u).card := by
          apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr; constructor
          · intro j jm; have eq := (mem_filter.mp jm).2
            by_cases e : j=i; · subst j; simp at eq
            exact mem_filter.mpr ⟨mem_univ _,by simpa [Function.update_of_ne e] using eq⟩
          · intro e; have bad : i ∈ free (Function.update u i (some b)) := e ▸ im
            simp [free] at bad
        have both (b) := ih _ ((small b).trans_eq n) (Function.update u i (some b)) rfl
          (fun x h => forced x (trans (below no _) h))
        exact merge u i no (both false) (both true)
      · have all' (i) : ∃ b,u i=some b := by
          cases e : u i with
          | none => exact (non ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩).elim
          | some b => exact ⟨b,rfl⟩
        choose x eq using all'; have same : u=full x := funext eq
        rw [same]; exact forced x (fun i b h => by simpa [←same] using h)

end CubeConsensus
