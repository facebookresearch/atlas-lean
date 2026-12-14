/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.RevealedPreference.EmpiricalContent

/-!
# Tests for `Domains.Economics.RevealedPreference.EmpiricalContent`

The source's Remark 1: in a language with one unary predicate `red`, the theory "exactly one
object is red" has the UNCAF axiom `∀ x ∀ y ¬ (x ≠ y ∧ red x ∧ red y)`. A structure with two red
objects violates it, so by the main theorem it is not in the empirical content.
-/

namespace DomainsTest.Economics.RevealedPreference.EmpiricalContent

open FirstOrder FirstOrder.Language
open MathlibExt.Economics.RevealedPreference.EmpiricalContent

/-- Relation symbols of the language with one unary predicate. -/
def RedRel : ℕ → Type
  | 1 => Unit
  | _ => Empty

/-- The language with one unary predicate `red` and no function symbols. -/
def redLanguage : Language.{0, 0} :=
  ⟨fun _ => Empty, RedRel⟩

instance : redLanguage.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

instance : Finite (Σ l, redLanguage.Relations l) := by
  refine Finite.of_injective (fun _ => ()) ?_
  rintro ⟨_ | _ | _, a⟩ ⟨_ | _ | _, b⟩ _ <;>
    first | exact (a : Empty).elim | exact (b : Empty).elim | rfl

/-- The predicate symbol `red`. -/
noncomputable def red : redLanguage.Relations 1 := ()

/-- The red objects of a structure. -/
def IsRed {M : Type*} [redLanguage.Structure M] (x : M) : Prop :=
  Structure.RelMap red fun _ => x

/-- The theory "exactly one object is red". -/
def exactlyOneRed : StructureClass.{0} redLanguage where
  Mem M _ _ := ∃! x : M, IsRed x
  mem_of_equiv {M N} _ _ _ _ e := by
    have he : ∀ x : M, IsRed (e x) ↔ IsRed x := fun x => by
      have := e.map_rel red fun _ => x
      simpa [IsRed, Function.comp_def] using this
    rintro ⟨x, hx, hu⟩
    refine ⟨e x, (he x).2 hx, fun y hy => ?_⟩
    have := hu (e.symm y) ((he _).1 (by simpa using hy))
    simpa using congrArg e this

/-- The axiom `∀ x ∀ y ¬ (x ≠ y ∧ red x ∧ red y)`. -/
noncomputable def atMostOneRed : redLanguage.Sentence :=
  uncafAxiom [UncafAtom.ne (0 : Fin 2) 1, UncafAtom.rel red ![0], UncafAtom.rel red ![1] ]

/-- The at-most-one-red axiom holds exactly when no two distinct objects are red. -/
theorem realize_atMostOneRed {M : Type*} [redLanguage.Structure M] :
    M ⊨ atMostOneRed ↔ ∀ x y : M, IsRed x → IsRed y → x = y := by
  rw [atMostOneRed, realize_uncafAxiom]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    UncafAtom.realize_toBoundedFormula, IsRed]
  constructor
  · intro h x y hx hy
    by_contra hxy
    exact h ![x, y] ⟨by simpa using hxy, by simpa [Function.comp_def] using hx,
      by simpa [Function.comp_def] using hy⟩
  · rintro h xs ⟨hne, h0, h1⟩
    exact hne (h _ _ (by simpa [Function.comp_def] using h0)
      (by simpa [Function.comp_def] using h1))

/-- The at-most-one-red axiom is an UNCAF axiom of "exactly one object is red". -/
theorem atMostOneRed_mem_uncaf : atMostOneRed ∈ exactlyOneRed.uncaf :=
  ⟨⟨2, _, rfl⟩, fun _ _ _ ⟨_, _, hu⟩ => realize_atMostOneRed.2 fun x y hx hy =>
    (hu x hx).trans (hu y hy).symm⟩

/-- `Bool` with both objects red. -/
noncomputable instance allRed : redLanguage.Structure Bool where
  funMap f := isEmptyElim f
  RelMap _ _ := True

/-- `Bool` with both objects red is not in the empirical content of "exactly one object is
red", by the main theorem: it violates the at-most-one-red axiom. -/
example : ¬ exactlyOneRed.empiricalContent Bool := by
  rw [empiricalContent_iff_model_uncaf, Theory.model_iff]
  intro h
  have := realize_atMostOneRed.1 (h _ atMostOneRed_mem_uncaf) true false trivial trivial
  exact Bool.noConfusion this

/-- `Fin 2` with only `0` red. -/
noncomputable instance oneRed : redLanguage.Structure (Fin 2) where
  funMap f := isEmptyElim f
  RelMap _ x := ∀ i, x i = 0

/-- A member of a theory is in its empirical content: here `Fin 2` with exactly one red
object. -/
example : exactlyOneRed.empiricalContent (Fin 2) := by
  intro D _ _ _ hD
  exact ⟨Fin 2, inferInstance, inferInstance,
    ⟨0, fun _ => rfl, fun y hy => hy 0⟩, hD⟩

end DomainsTest.Economics.RevealedPreference.EmpiricalContent
