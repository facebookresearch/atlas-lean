/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.GroundCongruenceClosure
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.ModelTheory.Basic

/-!
# Congruence closure decides conjunctions of ground equalities

A conjunction of ground equations `E` and disequations `D` over uninterpreted function
symbols is satisfiable exactly when no disequation of `D` relates two terms that the
congruence closure of `E` on the subterms of `E ∪ D` identifies.

The term model consists of the congruence classes of the subterms and one extra element.
A function symbol returns the class of an application of that symbol in the subterm set
with the given argument classes, if one exists, and the extra element otherwise.
Since `E` and `D` are finite, this model is finite and transfers to a carrier in any universe.

## Main results

* `Cslib.Logic.CongruenceClosureWanted.congruence_closure_decides_ground_equalities`

## References

* G. Nelson and D. C. Oppen, "Fast decision procedures based on congruence closure",
  Journal of the ACM 27(2):356–364, 1980.
* R. Nieuwenhuis and A. Oliveras, "Fast congruence closure and extensions", Information and
  Computation 205(4):557–580, 2007, Section 2 and Theorem 9.
* M. Fredrikson, "Deciding uninterpreted functions (and arrays)", lecture notes for 15-414,
  Carnegie Mellon University, 2023, Section 4.1.
* D. Kroening and O. Strichman, *Decision Procedures: An Algorithmic Point of View*, 2nd ed.,
  Springer, 2016.
-/

@[expose] public section

universe u v w

namespace Cslib.Logic.CongruenceClosureWanted

open FirstOrder FirstOrder.Language Cslib.Logic.GroundCongruence

variable {L : Language.{u, v}}

/-- A subterm of a ground term is the term itself or a subterm of one of its arguments. -/
private theorem isSubterm_cases {a c : L.Term Empty} (h : IsSubterm a c) :
    a = c ∨ ∃ (l : ℕ) (f : L.Functions l) (ts : Fin l → L.Term Empty) (i : Fin l),
      c = Term.func f ts ∧ IsSubterm a (ts i) := by
  induction h with
  | refl t => exact .inl rfl
  | arg f ts i => exact .inr ⟨_, f, ts, i, rfl, .refl _⟩
  | trans hab _ ih₁ ih₂ =>
    rcases ih₂ with rfl | ⟨l, f, ts, i, rfl, hb⟩
    · exact ih₁
    · exact .inr ⟨l, f, ts, i, rfl, .trans hab hb⟩

/-- A ground term has finitely many subterms. -/
private theorem finite_isSubterm (t : L.Term Empty) : {s | IsSubterm s t}.Finite := by
  induction t with
  | var e => exact e.elim
  | func f ts ih =>
    refine ((Set.finite_singleton (Term.func f ts)).union (Set.finite_iUnion ih)).subset ?_
    intro s hs
    rcases isSubterm_cases hs with rfl | ⟨l, g, us, i, heq, hsub⟩
    · exact .inl rfl
    · cases heq
      exact .inr (Set.mem_iUnion.mpr ⟨i, hsub⟩)

/-- The subterms of finitely many equations and disequations are finitely many. -/
private theorem finite_subtermSet {E D : Set (L.Term Empty × L.Term Empty)} (hE : E.Finite)
    (hD : D.Finite) : (subtermSet E D).Finite := by
  refine ((hE.union hD).biUnion fun p _ =>
    (finite_isSubterm p.1).union (finite_isSubterm p.2)).subset ?_
  rintro s ⟨p, hp, hs⟩
  exact Set.mem_biUnion hp hs

/-- The arguments of an application in the subterm set lie in it. -/
private theorem arg_mem_subtermSet {E D : Set (L.Term Empty × L.Term Empty)} {l : ℕ}
    {f : L.Functions l} {ts : Fin l → L.Term Empty} (h : Term.func f ts ∈ subtermSet E D)
    (i : Fin l) : ts i ∈ subtermSet E D := by
  obtain ⟨p, hp, hs | hs⟩ := h
  · exact ⟨p, hp, .inl (.trans (.arg f ts i) hs)⟩
  · exact ⟨p, hp, .inr (.trans (.arg f ts i) hs)⟩

/-- The first side of a pair of `E ∪ D` lies in the subterm set. -/
private theorem fst_mem_subtermSet {E D : Set (L.Term Empty × L.Term Empty)}
    {p : L.Term Empty × L.Term Empty} (hp : p ∈ E ∪ D) : p.1 ∈ subtermSet E D :=
  ⟨p, hp, .inl (.refl _)⟩

/-- The second side of a pair of `E ∪ D` lies in the subterm set. -/
private theorem snd_mem_subtermSet {E D : Set (L.Term Empty × L.Term Empty)}
    {p : L.Term Empty × L.Term Empty} (hp : p ∈ E ∪ D) : p.2 ∈ subtermSet E D :=
  ⟨p, hp, .inr (.refl _)⟩

/-- The congruence closure on `S`, as an equivalence relation on the terms of `S`. -/
private def congSetoid (S : Set (L.Term Empty)) (E : Set (L.Term Empty × L.Term Empty)) :
    Setoid S where
  r x y := CongClosureOn S E x y
  iseqv := ⟨fun x => .refl x.2, fun h => .symm h, fun h₁ h₂ => .trans h₁ h₂⟩

/-- The carrier of the term model: the congruence classes of `S` and one extra element. -/
private abbrev TermModel (S : Set (L.Term Empty)) (E : Set (L.Term Empty × L.Term Empty)) :=
  Option (Quotient (congSetoid S E))

open Classical in
/-- At a tuple of argument values, `f` returns the class of an application of `f` in `S`
with those argument classes, if one exists, and the extra element otherwise. -/
private noncomputable instance termModelStructure (S : Set (L.Term Empty))
    (E : Set (L.Term Empty × L.Term Empty)) : L.Structure (TermModel S E) where
  funMap {l} f xs :=
    if h : ∃ ts : Fin l → L.Term Empty, Term.func f ts ∈ S ∧
        ∀ i, ∃ hi : ts i ∈ S, xs i = some (Quotient.mk (congSetoid S E) ⟨ts i, hi⟩) then
      some (Quotient.mk (congSetoid S E) ⟨Term.func f h.choose, h.choose_spec.1⟩)
    else none
  RelMap _ _ := False

open Classical in
/-- In the term model, a term of `S` evaluates to its congruence class, when `S` contains
the arguments of each of its applications. -/
private theorem realize_termModel {S : Set (L.Term Empty)}
    {E : Set (L.Term Empty × L.Term Empty)}
    (hS : ∀ {l} {f : L.Functions l} {ts : Fin l → L.Term Empty},
      Term.func f ts ∈ S → ∀ i, ts i ∈ S)
    (t : L.Term Empty) (ht : t ∈ S) :
    t.realize (Empty.elim : Empty → TermModel S E) =
      some (Quotient.mk (congSetoid S E) ⟨t, ht⟩) := by
  induction t with
  | var e => exact e.elim
  | func f ts ih =>
    have hex : ∃ us : Fin _ → L.Term Empty, Term.func f us ∈ S ∧
        ∀ i, ∃ hi : us i ∈ S, (ts i).realize (Empty.elim : Empty → TermModel S E) =
          some (Quotient.mk (congSetoid S E) ⟨us i, hi⟩) :=
      ⟨ts, ht, fun i => ⟨hS ht i, ih i (hS ht i)⟩⟩
    rw [Term.realize_func]
    change dite _ _ _ = _
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨hmem, hargs⟩ := hex.choose_spec
    congr 1
    apply Quotient.sound
    refine CongClosureOn.congr (fun i => ?_) hmem ht
    obtain ⟨hi, hval⟩ := hargs i
    rw [ih i (hS ht i)] at hval
    exact (Quotient.exact (Option.some_injective _ hval)).symm

/-- Satisfiability in a finite nonempty structure of any universe gives satisfiability in
universe `w`. -/
private theorem satisfiable_of_finite {E D : Set (L.Term Empty × L.Term Empty)}
    {M : Type*} [L.Structure M] [Finite M] [Nonempty M]
    (hE : ∀ p ∈ E, p.1.realize (Empty.elim : Empty → M) = p.2.realize Empty.elim)
    (hD : ∀ p ∈ D, p.1.realize (Empty.elim : Empty → M) ≠ p.2.realize Empty.elim) :
    Satisfiable.{u, v, w} E D := by
  let e : M ≃ ULift.{w} (Fin (Nat.card M)) := (Finite.equivFin M).trans Equiv.ulift.symm
  let _ : L.Structure (ULift.{w} (Fin (Nat.card M))) := Equiv.inducedStructure e
  let g := Equiv.inducedStructureEquiv (L := L) e
  have hreal (t : L.Term Empty) :
      t.realize (Empty.elim : Empty → ULift.{w} (Fin (Nat.card M))) =
        g (t.realize (Empty.elim : Empty → M)) := by
    rw [← HomClass.realize_term g]
    exact congrArg (fun v => t.realize v) (funext fun x => x.elim)
  refine ⟨ULift.{w} (Fin (Nat.card M)), inferInstance, ⟨e (Classical.arbitrary M)⟩,
    fun p hp => ?_, fun p hp => ?_⟩
  · rw [hreal, hreal, hE p hp]
  · rw [hreal, hreal]
    exact fun h => hD p hp (g.injective h)

/-- **Congruence closure decides conjunctions of ground equalities** over uninterpreted
function symbols. Let `L` be a first-order language, whose function symbols of each arity
serve as the uninterpreted function symbols and whose ground terms are `L.Term Empty`. Let `E`
be a finite set of equations and `D` a finite set of disequations between ground terms, and
let `∼` be the congruence closure of `E` on the set of subterms of `E ∪ D` (`CongClosureOn`
on `subtermSet E D`). Then some nonempty `L`-structure evaluates the two sides of every pair
in `E` equally and the two sides of every pair in `D` differently (`Satisfiable`) if and only
if no disequation `s ≠ t` in `D` has `s ∼ t`. Structures interpret the function symbols
arbitrarily; carriers are nonempty, the standard first-order assumption of the sources.
Sources: G. Nelson and D. C. Oppen, "Fast decision procedures based on congruence
closure", Journal of the ACM 27(2):356–364, 1980; R. Nieuwenhuis and A. Oliveras,
"Fast congruence closure and extensions", Information and Computation
205(4):557–580, 2007, Section 2 and Theorem 9; M. Fredrikson, "Deciding
uninterpreted functions (and arrays)", lecture notes for 15-414, Carnegie Mellon
University, 2023, Section 4.1; D. Kroening and O. Strichman, Decision Procedures:
An Algorithmic Point of View, 2nd ed., Springer, 2016. -/
public theorem congruence_closure_decides_ground_equalities {L : Language.{u, v}}
    {E D : Set (L.Term Empty × L.Term Empty)} (hE : E.Finite) (hD : D.Finite) :
    Satisfiable.{u, v, w} E D ↔
      ∀ s t, (s, t) ∈ D → ¬ CongClosureOn (subtermSet E D) E s t := by
  constructor
  · rintro ⟨M, _, -, hsatE, hsatD⟩ s t hst hcc
    refine hsatD (s, t) hst ?_
    clear hst
    induction hcc with
    | hyp h _ _ => exact hsatE _ h
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | congr _ _ _ ih =>
      simp only [Term.realize_func]
      exact congrArg _ (funext ih)
  · intro h
    have hS : ∀ {l} {f : L.Functions l} {ts : Fin l → L.Term Empty},
        Term.func f ts ∈ subtermSet E D → ∀ i, ts i ∈ subtermSet E D :=
      fun h i => arg_mem_subtermSet h i
    have : Finite (subtermSet E D) := (finite_subtermSet hE hD).to_subtype
    have : Finite (TermModel (subtermSet E D) E) := inferInstance
    refine satisfiable_of_finite (M := TermModel (subtermSet E D) E) (fun p hp => ?_)
      (fun p hp => ?_)
    · have h₁ := fst_mem_subtermSet (D := D) (Set.mem_union_left D hp)
      have h₂ := snd_mem_subtermSet (D := D) (Set.mem_union_left D hp)
      rw [realize_termModel hS _ h₁, realize_termModel hS _ h₂]
      exact congrArg some (Quotient.sound (CongClosureOn.hyp hp h₁ h₂))
    · have h₁ := fst_mem_subtermSet (E := E) (Set.mem_union_right E hp)
      have h₂ := snd_mem_subtermSet (E := E) (Set.mem_union_right E hp)
      rw [realize_termModel hS _ h₁, realize_termModel hS _ h₂]
      intro heq
      exact h p.1 p.2 hp (Quotient.exact (Option.some_injective _ heq))

end Cslib.Logic.CongruenceClosureWanted
