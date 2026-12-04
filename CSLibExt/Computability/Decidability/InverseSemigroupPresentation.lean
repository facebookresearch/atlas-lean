/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Algebra.Opposites

/-!
# Inverse monoid and inverse semigroup presentations

We use the Vagner relations on formal signed words. Adding specified relations and
then taking the generated multiplicative congruence presents an inverse monoid,
or an inverse semigroup when only nonempty words are used. The quotient has unique
inverses in the sense of the two sandwich identities; a formal inverse need not
cancel a letter to the identity. We express the word problem by equality in the
quotient and describe the canonical map to the group with the same relations.

## References

* R. D. Gray, *Undecidability of the word problem for one-relator inverse monoids via
  right-angled Artin subgroups of one-relator groups*, Invent. Math. 219 (2020), 987–1008,
  [arXiv:1902.03822v3](https://arxiv.org/abs/1902.03822v3), §3, pp. 8–10.
* E. Rodaro and P. V. Silva, *Amalgams of inverse semigroups and reversible two-counter
  machines*, J. Pure Appl. Algebra 217 (2013), 585–597,
  [arXiv:1105.1905v1](https://arxiv.org/abs/1105.1905v1), §2, pp. 3–4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.InverseSemigroupPresentation

variable {α : Type*}

/-- Signed words, with `true` for a generator and `false` for its formal inverse. -/
abbrev Word (α : Type*) := FreeMonoid (α × Bool)

/-- Nonempty signed words, for presentations which do not adjoin an identity. -/
abbrev NonemptyWord (α : Type*) := FreeSemigroup (α × Bool)

/-- Turn a word around and change every sign, without cancelling any letters. -/
def inverseWord (w : Word α) : Word α := FreeMonoid.ofList (FreeGroup.invRev w.toList)

/-- Reversing twice and changing each sign twice returns the original word. -/
@[simp] theorem inverseWord_inverseWord (w : Word α) : inverseWord (inverseWord w) = w := by
  simp [inverseWord, FreeGroup.invRev_invRev]

/-- Formal inversion reverses the order of a product of words. -/
theorem inverseWord_mul (u v : Word α) : inverseWord (u * v) = inverseWord v * inverseWord u := by
  simp [inverseWord, FreeGroup.invRev_append, FreeMonoid.ofList_append]

/-- Reverse a nonempty signed word and change every sign. This uses the free semigroup's
universal property with the opposite semigroup as codomain. -/
def inverseNonemptyWord (w : NonemptyWord α) : NonemptyWord α :=
  (FreeSemigroup.lift (fun a : α × Bool ↦
    MulOpposite.op (FreeSemigroup.of (a.1, !a.2))) w).unop

@[simp] private theorem inverseNonemptyWord_of (a : α × Bool) :
    inverseNonemptyWord (FreeSemigroup.of a) = FreeSemigroup.of (a.1, !a.2) := by
  simp [inverseNonemptyWord]

/-- Formal inversion of nonempty words reverses concatenation. -/
theorem inverseNonemptyWord_mul (u v : NonemptyWord α) :
    inverseNonemptyWord (u * v) = inverseNonemptyWord v * inverseNonemptyWord u := by
  simp [inverseNonemptyWord, map_mul]

/-- Formal inversion of nonempty words is involutive. -/
@[simp] theorem inverseNonemptyWord_inverseNonemptyWord (w : NonemptyWord α) :
    inverseNonemptyWord (inverseNonemptyWord w) = w := by
  refine FreeSemigroup.recOnMul w ?_ ?_
  · rintro ⟨a, b⟩
    simp
  · intro a v ha hv
    rw [inverseNonemptyWord_mul, inverseNonemptyWord_mul, ha, hv]

/-- The generating pairs for the Vagner congruence: a sandwich reduces to its outer word,
and products of a word with its formal inverse commute with one another. -/
inductive VagnerRel {W : Type*} [Mul W] (rev : W → W) : W → W → Prop
  | sandwich (w : W) : VagnerRel rev (w * rev w * w) w
  | commute (w v : W) : VagnerRel rev (w * rev w * (v * rev v)) (v * rev v * (w * rev w))

/-- Relations of a presentation before closing them under multiplicative congruence. -/
def relations {W : Type*} [Mul W] (rev : W → W) (rel : W → W → Prop) (u v : W) : Prop :=
  VagnerRel rev u v ∨ rel u v

/-- The monoid presented by signed words and the indicated extra relations.
The constantly false relation presents the free inverse monoid. -/
abbrev MonoidOf (rel : Word α → Word α → Prop) :=
  PresentedMonoid (relations inverseWord rel)

/-- The semigroup presented by nonempty signed words and the indicated extra relations.
The constantly false relation presents the free inverse semigroup. -/
abbrev SemigroupOf (rel : NonemptyWord α → NonemptyWord α → Prop) :=
  (conGen (relations inverseNonemptyWord rel)).Quotient

/-- The element represented by a word in an inverse monoid presentation. -/
def monoidWord (rel : Word α → Word α → Prop) : Word α →* MonoidOf rel :=
  PresentedMonoid.mk _

/-- The element represented by a nonempty word in an inverse semigroup presentation. -/
def semigroupWord (rel : NonemptyWord α → NonemptyWord α → Prop) :
    NonemptyWord α →ₙ* SemigroupOf rel :=
  (conGen (relations inverseNonemptyWord rel)).mkMulHom

/-- Two elements are mutual inverses if both sandwich identities hold. -/
def MutualInverse {S : Type*} [Mul S] (a b : S) : Prop :=
  a * b * a = a ∧ b * a * b = b

private theorem mutualInverse_unique {S : Type*} [Semigroup S]
    (comm : ∀ a b : S, a * a = a → b * b = b → a * b = b * a)
    {a b c : S} (hb : MutualInverse a b) (hc : MutualInverse a c) : b = c := by
  have idem {x y : S} (h : MutualInverse x y) : (x * y) * (x * y) = x * y := by
    rw [← mul_assoc, h.1]
  have left {x y : S} (hx : MutualInverse a x) (hy : MutualInverse a y) : x = y * a * x := by
    calc
      x = x * a * x := hx.2.symm
      _ = x * (a * y * a) * x := by rw [hy.1]
      _ = (x * a) * (y * a) * x := by simp only [mul_assoc]
      _ = (y * a) * (x * a) * x := by rw [comm _ _ (idem ⟨hx.2, hx.1⟩) (idem ⟨hy.2, hy.1⟩)]
      _ = y * a * (x * a * x) := by simp only [mul_assoc]
      _ = y * a * x := by rw [hx.2]
  have right {x y : S} (hx : MutualInverse a x) (hy : MutualInverse a y) : x = x * a * y := by
    calc
      x = x * a * x := hx.2.symm
      _ = x * (a * y * a) * x := by rw [hy.1]
      _ = x * ((a * y) * (a * x)) := by simp only [mul_assoc]
      _ = x * ((a * x) * (a * y)) := by rw [comm _ _ (idem hy) (idem hx)]
      _ = (x * a * x) * a * y := by simp only [mul_assoc]
      _ = x * a * y := by rw [hx.2]
  exact (left hb hc).trans (right hc hb).symm

private theorem idempotent_projection {S : Type*} [Semigroup S] {x y : S}
    (hx : x * x = x) (h : MutualInverse x y) (hc : (x * y) * (y * x) = (y * x) * (x * y)) :
    x * y = x := by
  have hy : y = x * (y * y) * x := by
    calc
      y = y * x * y := h.2.symm
      _ = (y * x) * (x * y) := by
        symm
        calc
          (y * x) * (x * y) = y * (x * x) * y := by simp only [mul_assoc]
          _ = y * x * y := by rw [hx]
      _ = (x * y) * (y * x) := hc.symm
      _ = x * (y * y) * x := by simp only [mul_assoc]
  have hxy : x * y = y := by
    calc
      x * y = x * (x * (y * y) * x) := congrArg (x * ·) hy
      _ = (x * x) * (y * y) * x := by simp only [mul_assoc]
      _ = y := by rw [hx, ← hy]
  have hyx : y * x = y := by
    calc
      y * x = (x * (y * y) * x) * x := congrArg (· * x) hy
      _ = x * (y * y) * (x * x) := by simp only [mul_assoc]
      _ = y := by rw [hx, ← hy]
  calc
    x * y = y := hxy
    _ = y * x := hyx.symm
    _ = x * y * x := congrArg (· * x) hxy.symm
    _ = x := h.1

private theorem inverse_presentation {W : Type*} [Semigroup W]
    {rev : W → W} (hinv : Function.Involutive rev) (rel : W → W → Prop)
    (x : (conGen (relations rev rel)).Quotient) : ∃! y, MutualInverse x y := by
  let C := conGen (relations rev rel)
  let q := C.mkMulHom
  have surj : Function.Surjective q := Quotient.mk_surjective
  have eqv {u v : W} (h : VagnerRel rev u v) : q u = q v :=
    C.eq.2 (ConGen.Rel.of u v (Or.inl h))
  have inv (w : W) : MutualInverse (q w) (q (rev w)) := by
    refine ⟨?_, ?_⟩
    · simpa only [map_mul] using eqv (.sandwich w)
    · simpa only [map_mul, hinv w] using eqv (.sandwich (rev w))
  have proj (w v : W) :
      (q w * q (rev w)) * (q v * q (rev v)) = (q v * q (rev v)) * (q w * q (rev w)) := by
    simpa only [map_mul] using eqv (.commute w v)
  have repr (y : C.Quotient) (hy : y * y = y) : ∃ w : W, q w * q (rev w) = y := by
    obtain ⟨w, rfl⟩ := surj y
    exact ⟨w, idempotent_projection hy (inv w) (by simpa only [hinv w] using proj w (rev w))⟩
  have comm (y z : C.Quotient) (hy : y * y = y) (hz : z * z = z) : y * z = z * y := by
    obtain ⟨u, hu⟩ := repr y hy
    obtain ⟨v, hv⟩ := repr z hz
    simpa only [hu, hv] using proj u v
  obtain ⟨w, rfl⟩ := surj x
  exact ⟨q (rev w), inv w, fun _ h ↦ mutualInverse_unique comm h (inv w)⟩

/-- Each element in the presented monoid has exactly one mutual inverse. -/
theorem monoid_existsUnique_inverse (rel : Word α → Word α → Prop) (x : MonoidOf rel) :
    ∃! y, MutualInverse x y := inverse_presentation inverseWord_inverseWord rel x

/-- Each element in the presented semigroup has exactly one mutual inverse,
without adjoining a unit. -/
theorem semigroup_existsUnique_inverse (rel : NonemptyWord α → NonemptyWord α → Prop)
    (x : SemigroupOf rel) : ∃! y, MutualInverse x y :=
  inverse_presentation inverseNonemptyWord_inverseNonemptyWord rel x

/-- A defining relation holds on the represented elements of the monoid. -/
theorem monoidWord_eq_of_rel {rel : Word α → Word α → Prop} {u v : Word α} (h : rel u v) :
    monoidWord rel u = monoidWord rel v := PresentedMonoid.mk_eq_mk_of_rel (Or.inr h)

/-- A defining relation holds on the represented elements of the semigroup. -/
theorem semigroupWord_eq_of_rel {rel : NonemptyWord α → NonemptyWord α → Prop}
    {u v : NonemptyWord α} (h : rel u v) : semigroupWord rel u = semigroupWord rel v :=
  (conGen (relations inverseNonemptyWord rel)).eq.2 (ConGen.Rel.of u v (Or.inr h))

/-- An inverse monoid presentation is finite if its alphabet and its set of displayed
relation pairs are both finite. The type of the relation determines the alphabet. -/
def IsFinitePresentation (rel : Word α → Word α → Prop) : Prop :=
  Finite α ∧ {p : Word α × Word α | rel p.1 p.2}.Finite

/-- An inverse semigroup presentation is finite if its alphabet and its set of displayed
relation pairs between nonempty words are both finite. -/
def IsFiniteSemigroupPresentation (rel : NonemptyWord α → NonemptyWord α → Prop) : Prop :=
  Finite α ∧ {p : NonemptyWord α × NonemptyWord α | rel p.1 p.2}.Finite

/-- A monoid presentation is special when all displayed right-hand sides are the empty word. -/
def IsSpecial (rel : Word α → Word α → Prop) : Prop := ∀ ⦃u v⦄, rel u v → v = 1

/-- A positive special presentation has only nonempty unsigned words on its left-hand sides. -/
def IsPositiveSpecial (rel : Word α → Word α → Prop) : Prop :=
  IsSpecial rel ∧ ∀ ⦃u v⦄, rel u v → u ≠ 1 ∧ ∀ a ∈ u.toList, a.2 = true

/-- The word problem asks whether two signed words represent the same monoid element. -/
def wordProblem (rel : Word α → Word α → Prop) (u v : Word α) : Prop :=
  monoidWord rel u = monoidWord rel v

/-- The inverse monoid word problem on two signed lists, allowing the empty word. -/
def EncodedWordProblem {n : ℕ} (rel : Word (Fin n) → Word (Fin n) → Prop)
    (p : List (Fin n × Bool) × List (Fin n × Bool)) : Prop :=
  wordProblem rel (FreeMonoid.ofList p.1) (FreeMonoid.ofList p.2)

/-- The word problem for a finite alphabet as a TM2 decision problem on pairs of lists.
This predicate does not assert that a decider exists for every presentation. -/
def HasDecidableWordProblem {n : ℕ} (rel : Word (Fin n) → Word (Fin n) → Prop) : Prop :=
  TM2Decidable (EncodedWordProblem rel)

/-- The inverse semigroup word problem compares the elements represented by two nonempty words. -/
def semigroupWordProblem (rel : NonemptyWord α → NonemptyWord α → Prop)
    (u v : NonemptyWord α) : Prop := semigroupWord rel u = semigroupWord rel v

/-- The inverse semigroup word problem on two first-letter and tail codes. The first letter
is retained even when its tail is empty. -/
def EncodedSemigroupWordProblem {n : ℕ}
    (rel : NonemptyWord (Fin n) → NonemptyWord (Fin n) → Prop)
    (p : ((Fin n × Bool) × List (Fin n × Bool)) × ((Fin n × Bool) × List (Fin n × Bool))) : Prop :=
  semigroupWordProblem rel ⟨p.1.1, p.1.2⟩ ⟨p.2.1, p.2.2⟩

/-- The inverse semigroup word problem on a finite alphabet is decidable if a TM2 machine
can test equality on pairs of nonempty words, each encoded by its first letter and tail. -/
def HasDecidableSemigroupWordProblem {n : ℕ}
    (rel : NonemptyWord (Fin n) → NonemptyWord (Fin n) → Prop) : Prop :=
  TM2Decidable (EncodedSemigroupWordProblem rel)

/-- Interpret signed words in the free group, now allowing inverse letters to cancel. -/
def toFreeGroup : Word α →* FreeGroup α where
  toFun w := FreeGroup.mk w.toList
  map_one' := FreeGroup.one_eq_mk.symm
  map_mul' _ _ := FreeGroup.mul_mk.symm

/-- The same relation pairs interpreted as relators in the free group. -/
def groupRelators (rel : Word α → Word α → Prop) : Set (FreeGroup α) :=
  {g | ∃ u v, rel u v ∧ g = toFreeGroup u * (toFreeGroup v)⁻¹}

/-- The group with the same generators and defining relations as the inverse monoid. -/
abbrev GroupOf (rel : Word α → Word α → Prop) := PresentedGroup (groupRelators rel)

/-- The canonical homomorphism to the group with the same presentation. -/
def toGroupOf (rel : Word α → Word α → Prop) : MonoidOf rel →* GroupOf rel := by
  let f := (PresentedGroup.mk (groupRelators rel)).comp (toFreeGroup : Word α →* FreeGroup α)
  refine (conGen (relations inverseWord rel)).lift f (Con.conGen_le.2 ?_)
  intro u v h
  change f u = f v
  have inv (w : Word α) : f (inverseWord w) = (f w)⁻¹ := by
    have e : toFreeGroup (inverseWord w) = (toFreeGroup w)⁻¹ := FreeGroup.inv_mk.symm
    change PresentedGroup.mk (groupRelators rel) (toFreeGroup (inverseWord w)) =
      (PresentedGroup.mk (groupRelators rel) (toFreeGroup w))⁻¹
    rw [e, map_inv]
  rcases h with h | h
  · cases h with
    | sandwich w => simp [map_mul, inv]
    | commute w v => simp [map_mul, inv]
  · exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨u, v, h, rfl⟩

/-- On a word, the canonical map first interprets the word in the free group and
then imposes the presented group relations. -/
theorem toGroupOf_monoidWord (rel : Word α → Word α → Prop) (w : Word α) :
    toGroupOf rel (monoidWord rel w) = PresentedGroup.mk (groupRelators rel) (toFreeGroup w) := rfl

/-- The canonical map from the inverse monoid onto the presented group is surjective. -/
theorem toGroupOf_surjective (rel : Word α → Word α → Prop) :
    Function.Surjective (toGroupOf rel) := by
  intro g
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective (groupRelators rel) g
  refine Quot.inductionOn x ?_
  intro w
  exact ⟨monoidWord rel (FreeMonoid.ofList w), rfl⟩

/-- Every group-valued homomorphism factors uniquely through the canonical group map.
Thus the group with the same presentation is the maximal group image. -/
theorem toGroupOf_universal {G : Type*} [Group G] (rel : Word α → Word α → Prop)
    (f : MonoidOf rel →* G) : ∃! g : GroupOf rel →* G, g.comp (toGroupOf rel) = f := by
  let eval := f.comp (monoidWord rel)
  let assign : α → G := fun a ↦ eval (FreeMonoid.of (a, true))
  let lifted := FreeGroup.lift assign
  have evalInverse (a : α) : eval (FreeMonoid.of (a, false)) = (assign a)⁻¹ := by
    let w : Word α := FreeMonoid.of (a, true)
    have hs : monoidWord rel (w * inverseWord w * w) = monoidWord rel w :=
      PresentedMonoid.mk_eq_mk_of_rel (Or.inl (VagnerRel.sandwich w))
    have he : eval (w * inverseWord w * w) = eval w := congrArg f hs
    have he' : eval w * eval (inverseWord w) * eval w = 1 * eval w := by
      simpa only [map_mul, one_mul] using he
    have hprod : eval w * eval (inverseWord w) = 1 := mul_right_cancel he'
    change eval (inverseWord w) = (eval w)⁻¹
    calc
      eval (inverseWord w) = (eval w)⁻¹ * (eval w * eval (inverseWord w)) := by
        rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ = (eval w)⁻¹ := by rw [hprod, mul_one]
  have hagree : lifted.comp toFreeGroup = eval := by
    apply FreeMonoid.hom_eq
    rintro ⟨a, b⟩
    cases b with
    | false =>
      change FreeGroup.lift assign (FreeGroup.mk [(a, false)]) =
        eval (FreeMonoid.of (a, false))
      rw [FreeGroup.mk_eq_inv_of, map_inv, FreeGroup.lift_apply_of, evalInverse]
    | true =>
      change FreeGroup.lift assign (FreeGroup.mk [(a, true)]) = eval (FreeMonoid.of (a, true))
      rw [FreeGroup.mk_eq_of, FreeGroup.lift_apply_of]
  have agree (w : Word α) : lifted (toFreeGroup w) = eval w := DFunLike.congr_fun hagree w
  have hrel : ∀ z ∈ groupRelators rel, lifted z = 1 := by
    rintro _ ⟨u, v, h, rfl⟩
    have he : eval u = eval v := congrArg f (monoidWord_eq_of_rel h)
    rw [map_mul, map_inv, agree, agree, he, mul_inv_cancel]
  let g : GroupOf rel →* G := PresentedGroup.toGroup hrel
  have factor : g.comp (toGroupOf rel) = f := by
    apply MonoidHom.ext
    intro x
    obtain ⟨w, rfl⟩ := PresentedMonoid.surjective_mk (rels := relations inverseWord rel) x
    change g (toGroupOf rel (monoidWord rel w)) = eval w
    rw [toGroupOf_monoidWord]
    exact agree w
  refine ⟨g, factor, ?_⟩
  intro k hk
  apply MonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := toGroupOf_surjective rel y
  exact (DFunLike.congr_fun hk x).trans (DFunLike.congr_fun factor x).symm

end Cslib.Decidability.InverseSemigroupPresentation
