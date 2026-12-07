/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.GroupTheory.PresentedGroup
public import CSLibExt.Computability.Decidability.Basic

/-! # Inverse monoid and inverse semigroup presentations -/

@[expose] public section

namespace MathlibExt.GroupTheory.InversePresentationsWanted

universe u v

/-- The inverse condition, used with a `Monoid` or a `Semigroup` structure. -/
def HasUniqueInverses (M : Type*) [Mul M] : Prop :=
  ∀ m : M, ∃! n : M, m * n * m = m ∧ n * m * n = n

/-- Signed letters are the disjoint copies `A ⊕ A`; inversion reverses and swaps them. -/
def wordInverse {A : Type*} (w : FreeMonoid (A ⊕ A)) : FreeMonoid (A ⊕ A) :=
  FreeMonoid.ofList (w.toList.reverse.map Sum.swap)

/-- Inversion of a nonempty word reverses its letters and exchanges their signs. -/
def semigroupWordInverse {A : Type*} (w : FreeSemigroup (A ⊕ A)) :
    FreeSemigroup (A ⊕ A) :=
  w.tail.foldl (fun r x => FreeSemigroup.of (Sum.swap x) * r)
    (FreeSemigroup.of (Sum.swap w.head))

/-- The two families of generating pairs for the Vagner congruence. -/
def vagnerPairs {W : Type*} [Mul W] (inv : W → W) (x y : W) : Prop :=
  (∃ w : W, x = w * inv w * w ∧ y = w) ∨
    ∃ w z : W, x = w * inv w * z * inv z ∧ y = z * inv z * w * inv w

/-- The least congruence containing the Vagner pairs on signed words. -/
def monoidVagner (A : Type*) : Con (FreeMonoid (A ⊕ A)) :=
  conGen (vagnerPairs wordInverse)

/-- The Vagner congruence on nonempty signed words. -/
def semigroupVagner (A : Type*) : Con (FreeSemigroup (A ⊕ A)) :=
  conGen (vagnerPairs semigroupWordInverse)

/-- The free inverse monoid on `A`. -/
abbrev freeInverseMonoid (A : Type*) := (monoidVagner A).Quotient

/-- The free inverse semigroup on `A`. -/
abbrev freeInverseSemigroup (A : Type*) := (semigroupVagner A).Quotient

/-- Add the indexed defining relations to the Vagner congruence. -/
def monoidPresentationCon {A I : Type*} (u v : I → FreeMonoid (A ⊕ A)) :
    Con (FreeMonoid (A ⊕ A)) :=
  monoidVagner A ⊔ conGen (fun x y => ∃ i : I, x = u i ∧ y = v i)

/-- The congruence of an inverse semigroup presentation uses nonempty words. -/
def semigroupPresentationCon {A I : Type*} (u v : I → FreeSemigroup (A ⊕ A)) :
    Con (FreeSemigroup (A ⊕ A)) :=
  semigroupVagner A ⊔ conGen (fun x y => ∃ i : I, x = u i ∧ y = v i)

/-- The inverse monoid `Inv⟨A | u i = v i⟩`. -/
abbrev presentedInverseMonoid {A I : Type*} (u v : I → FreeMonoid (A ⊕ A)) :=
  (monoidPresentationCon u v).Quotient

/-- The inverse semigroup `Inv⟨A | u i = v i⟩`. -/
abbrev presentedInverseSemigroup {A I : Type*} (u v : I → FreeSemigroup (A ⊕ A)) :=
  (semigroupPresentationCon u v).Quotient

/-- Both the generator set and the indexed relation family must be finite. -/
def finitePresentation (A I : Type*) : Prop := Finite A ∧ Finite I

/-- A special presentation has every defining relation of the form `u i = 1`. -/
def specialPresentation {A I : Type*} (v : I → FreeMonoid (A ⊕ A)) : Prop :=
  ∀ i : I, v i = 1

/-- A positive presentation is special and each left side is a nonempty positive word. -/
def positivePresentation {A I : Type*} (u v : I → FreeMonoid (A ⊕ A)) : Prop :=
  specialPresentation v ∧ ∀ i : I, ∃ r : FreeSemigroup A,
    u i = FreeMonoid.map Sum.inl (FreeSemigroup.toFreeMonoid r)

/-- The word problem asks whether the two input words have equal quotient images. -/
def wordProblem {A I : Type*} (u v : I → FreeMonoid (A ⊕ A))
    (p : List (A ⊕ A) × List (A ⊕ A)) : Prop :=
  (monoidPresentationCon u v).toQuotient (FreeMonoid.ofList p.1) =
    (monoidPresentationCon u v).toQuotient (FreeMonoid.ofList p.2)

/-- A finite alphabet is encoded as `Fin n`; solvability means multi-stack decidability.
This definition does not assert that the word problem is solvable. -/
def wordProblemSolvable {n : ℕ} {I : Type*}
    (u v : I → FreeMonoid (Fin n ⊕ Fin n)) : Prop :=
  Cslib.Decidability.TM2Decidable (wordProblem u v)

/-- The semigroup word problem compares nonempty words encoded by their head and tail. -/
def semigroupWordProblem {A I : Type*} (s t : I → FreeSemigroup (A ⊕ A))
    (p : ((A ⊕ A) × List (A ⊕ A)) × ((A ⊕ A) × List (A ⊕ A))) : Prop :=
  (semigroupPresentationCon s t).toQuotient ⟨p.1.1, p.1.2⟩ =
    (semigroupPresentationCon s t).toQuotient ⟨p.2.1, p.2.2⟩

/-- A finite alphabet is encoded as `Fin n`; solvability means multi-stack decidability.
This definition does not assert that the semigroup word problem is solvable. -/
def semigroupWordProblemSolvable {n : ℕ} {I : Type*}
    (s t : I → FreeSemigroup (Fin n ⊕ Fin n)) : Prop :=
  Cslib.Decidability.TM2Decidable (semigroupWordProblem s t)

/-- Evaluate a signed word in the free group on the same generators. -/
def wordToFreeGroup {A : Type*} : FreeMonoid (A ⊕ A) →* FreeGroup A :=
  FreeMonoid.lift (Sum.elim FreeGroup.of (fun a => (FreeGroup.of a)⁻¹))

/-- The group with the same generators and relations `u i = v i`. -/
abbrev groupImage {A I : Type*} (u v : I → FreeMonoid (A ⊕ A)) :=
  PresentedGroup (Set.range (fun i : I => wordToFreeGroup (u i) *
    (wordToFreeGroup (v i))⁻¹))

/-- Inverse monoid and inverse semigroup presentations are the indicated Vagner quotients.
The free quotients have the universal properties of free inverse monoids and semigroups;
adding indexed word relations still gives unique inverses. The maximal group image of the
monoid presentation is `Gp⟨A | u i = v i⟩`: its canonical surjection is universal for
homomorphisms to groups. The definitions above also specify finite, special and positive
presentations, the monoid word problem `wordProblem` and its solvability
`wordProblemSolvable`, and the semigroup word problem `semigroupWordProblem` and its
solvability `semigroupWordProblemSolvable`. Semigroup inputs are nonempty words encoded
by their head and tail. Finite alphabets are represented by `Fin n` when formulating
decidability using `Cslib.Decidability.TM2Decidable`.

Sources: R. D. Gray, "Undecidability of the word problem for one-relator inverse monoids via
right-angled Artin subgroups of one-relator groups", Invent. Math. 219 (2020), 987–1008,
§3, arXiv:1902.03822v3, https://doi.org/10.1007/s00222-019-00920-2;
E. Rodaro and P. V. Silva, "Amalgams of inverse semigroups and reversible two-counter
machines", J. Pure Appl. Algebra 217 (2013), 585–597, §2, arXiv:1105.1905v1,
https://doi.org/10.1016/j.jpaa.2012.08.012. -/
public theorem_wanted inversePresentations_spec (A I : Type u)
    (u v : I → FreeMonoid (A ⊕ A)) (s t : I → FreeSemigroup (A ⊕ A)) :
    HasUniqueInverses (freeInverseMonoid A) ∧
    (∀ (M : Type v) [Monoid M], HasUniqueInverses M → ∀ f : A → M,
      ∃! φ : freeInverseMonoid A →* M,
        ∀ a : A, φ ((monoidVagner A).toQuotient (FreeMonoid.of (Sum.inl a))) = f a) ∧
    HasUniqueInverses (freeInverseSemigroup A) ∧
    (∀ (S : Type v) [Semigroup S], HasUniqueInverses S → ∀ f : A → S,
      ∃! φ : freeInverseSemigroup A →ₙ* S,
        ∀ a : A, φ ((semigroupVagner A).toQuotient (FreeSemigroup.of (Sum.inl a))) = f a) ∧
    HasUniqueInverses (presentedInverseMonoid u v) ∧
    HasUniqueInverses (presentedInverseSemigroup s t) ∧
    ∃ q : presentedInverseMonoid u v →* groupImage u v,
      Function.Surjective q ∧
      (∀ w : FreeMonoid (A ⊕ A),
        q ((monoidPresentationCon u v).toQuotient w) =
          PresentedGroup.mk _ (wordToFreeGroup w)) ∧
      ∀ (G : Type v) [Group G] (f : presentedInverseMonoid u v →* G),
        ∃! g : groupImage u v →* G, g.comp q = f

end MathlibExt.GroupTheory.InversePresentationsWanted
