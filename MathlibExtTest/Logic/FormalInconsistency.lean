/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.FormalInconsistency

namespace FormalInconsistencyTests

open MathlibExt.Logic.FormalInconsistency FirstOrder

private inductive Op : ℕ → Type
  | neg : Op 1
  | cons : Op 1
  | conj : Op 2

private abbrev sig : Language := ⟨Op, fun _ => Empty⟩
private abbrev negSym : sig.Functions 1 := Op.neg
private abbrev consSym : sig.Functions 1 := Op.cons
private abbrev atom (n : ℕ) : sig.Term ℕ := .var n
private abbrev consSchema : sig.Term Unit := consSym.apply₁ (.var ())

-- Even the set of *all* unary schemata cannot introduce an unrelated variable as a premise.
example (Δ : Set (sig.Term Unit)) : atom 1 ∉ schemaInstances Δ (atom 0) := by
  rintro ⟨s, _, hs⟩
  cases s with
  | var => cases hs
  | func => cases hs

private def val {V : Type*} (v : V → Fin 3) : sig.Term V → Fin 3
  | .var i => v i
  | .func .neg ts => val v (ts 0) + 1
  | .func .cons ts => val v (ts 0) + 2
  | .func .conj ts => max (val v (ts 0)) (val v (ts 1))

-- Here 0 and 1 are designated: conjunction is designated exactly when both inputs are.
example (v : ℕ → Fin 3) (a b : sig.Term ℕ) :
    val v (Language.Functions.apply₂ (L := sig) Op.conj a b) ≠ 2 ↔ val v a ≠ 2 ∧ val v b ≠ 2 := by
  have table : ∀ x y : Fin 3, max x y ≠ 2 ↔ x ≠ 2 ∧ y ≠ 2 := by decide
  exact table _ _

private def entails (Γ : Set (sig.Term ℕ)) (a : sig.Term ℕ) : Prop :=
  ∀ v : ℕ → Fin 3, (∀ b ∈ Γ, val v b ≠ 2) → val v a ≠ 2

private theorem only_cons (a : sig.Term ℕ) :
    schemaInstances {consSchema} a = {consSym.apply₁ a} := by
  rw [schemaInstances, Set.image_singleton]
  congr 1
  apply congrArg (Language.Term.func consSym)
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

-- Fix the value of atom 0 and make atom 1 undesignated. This lets both sides of the
-- nontriviality clause use the *same formula* but different valuations.
private def witness (k : Fin 3) (i : ℕ) : Fin 3 := if i = 0 then k else 2

private theorem cyclic_lfi : IsLFI negSym entails {consSchema} := by
  constructor
  · intro universal
    have closed := universal ∅ (atom 0) (atom 1)
    apply closed (witness 0) _ rfl
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · intro Γ
    constructor
    · refine ⟨atom 0, ?_, ?_⟩
      · rw [only_cons]
        intro ht
        apply ht (atom 1) (witness 1) _ rfl
        intro b hb
        rcases Set.mem_insert_iff.mp hb with rfl | h
        · decide
        · obtain rfl := Set.mem_singleton_iff.mp h
          decide
      · rw [only_cons]
        intro ht
        apply ht (atom 1) (witness 2) _ rfl
        intro b hb
        rcases Set.mem_insert_iff.mp hb with rfl | h
        · decide
        · obtain rfl := Set.mem_singleton_iff.mp h
          decide
    · intro a b v hv
      rw [only_cons] at hv
      have ha := hv a (by simp)
      have hn := hv (negSym.apply₁ a) (by simp)
      have hc := hv (consSym.apply₁ a) (by simp)
      change val v a + 1 ≠ 2 at hn
      change val v a + 2 ≠ 2 at hc
      have impossible : ∀ k : Fin 3, k ≠ 2 → k + 1 ≠ 2 → k + 2 ≠ 2 → False := by decide
      exact (impossible _ ha hn hc).elim

example : FinitelyGentlyExplosive negSym entails {consSchema} :=
  finitelyGentlyExplosive_of_singleton _ _ _ cyclic_lfi.2

-- Finiteness alone does not give gentle explosion: if everything follows, no signed
-- consistency context is nontrivial even when there are no consistency schemata.
example : ¬ FinitelyGentlyExplosive negSym (fun _ _ => True) ∅ := by
  rintro ⟨_, h⟩
  obtain ⟨a, ha, _⟩ := (h ∅).1
  exact ha (fun _ => trivial)

-- Positive preservation cannot be made vacuous by choosing an empty fragment: even
-- with no positive connectives, atom 0 is a positive conclusion at the empty context.
example {B : Language} (θ : B.Functions 1)
    (e : positiveLanguage sig negSym ≃ᴸ positiveLanguage B θ) :
    ¬ PositivelyPreserving negSym (fun _ _ => True) θ (fun _ _ => False) none e := by
  intro h
  exact (h ∅ (.var 0)).mp trivial

-- A nondesignated unary symbol remains available; declaring it the primitive consistency
-- connective removes it from the positive language.
example : ∃ c : (positiveLanguage sig negSym).Functions 1,
    (positiveInclusion negSym).onFunction c = consSym := by
  refine ⟨⟨consSym, ?_, ?_⟩, rfl⟩
  · intro h; cases h
  · simp

private abbrev extPos := positiveLanguage sig negSym (some consSym)

example (c : extPos.Functions 1) :
    (positiveInclusion negSym (some consSym)).onFunction c ≠ consSym := by
  intro heq
  exact c.property.2 _ rfl (congrArg (Sigma.mk 1) heq)

-- The base has conjunction and negation but no primitive consistency symbol. The positive
-- language still has a binary connective, so its formulas need not be just variables.
private inductive BaseOp : ℕ → Type
  | neg : BaseOp 1
  | conj : BaseOp 2

private abbrev baseSig : Language := ⟨BaseOp, fun _ => Empty⟩
private abbrev baseNeg : baseSig.Functions 1 := BaseOp.neg
private abbrev basePos := positiveLanguage baseSig baseNeg

private def extConj : extPos.Functions 2 := by
  refine ⟨Op.conj, ?_, ?_⟩
  · intro h; cases h
  · rintro c _ h; cases h

private def baseConj : basePos.Functions 2 := by
  refine ⟨BaseOp.conj, ?_, ?_⟩
  · intro h; cases h
  · simp

private def toBase {n : ℕ} (f : extPos.Functions n) : basePos.Functions n := by
  obtain ⟨f, hf, hc⟩ := f
  cases f with
  | neg => exact (hf rfl).elim
  | cons => exact (hc _ rfl rfl).elim
  | conj => exact baseConj

private def fromBase {n : ℕ} (f : basePos.Functions n) : extPos.Functions n := by
  obtain ⟨f, hf, _⟩ := f
  cases f with
  | neg => exact (hf rfl).elim
  | conj => exact extConj

private def basisEquiv : extPos ≃ᴸ basePos where
  toLHom := ⟨fun {_} f => toBase f, fun {_} r => nomatch r⟩
  invLHom := ⟨fun {_} f => fromBase f, fun {_} r => nomatch r⟩
  left_inv := by
    apply Language.LHom.funext
    · funext n f
      obtain ⟨f, hf, hc⟩ := f
      cases f with
      | neg => exact (hf rfl).elim
      | cons => exact (hc _ rfl rfl).elim
      | conj => rfl
    · funext n r; exact nomatch r
  right_inv := by
    apply Language.LHom.funext
    · funext n f
      obtain ⟨f, hf, _⟩ := f
      cases f with
      | neg => exact (hf rfl).elim
      | conj => rfl
    · funext n r; exact nomatch r

-- If only negation is removed from the extension, no language equivalence can exist:
-- the image of the consistency connective would have to be a positive unary base symbol.
example : ¬ Nonempty (positiveLanguage sig negSym ≃ᴸ basePos) := by
  rintro ⟨e⟩
  have c : (positiveLanguage sig negSym).Functions 1 := by
    refine ⟨consSym, ?_, ?_⟩
    · intro h; cases h
    · simp
  obtain ⟨op, h, _⟩ := e.toLHom.onFunction c
  cases op with
  | neg => exact h rfl

private def baseVal (v : ℕ → Fin 3) : baseSig.Term ℕ → Fin 3
  | .var n => v n
  | .func .neg ts => if baseVal v (ts 0) = 2 then 0 else 2
  | .func .conj ts => max (baseVal v (ts 0)) (baseVal v (ts 1))

private def baseEntails (Γ : Set (baseSig.Term ℕ)) (a : baseSig.Term ℕ) : Prop :=
  ∀ v : ℕ → Fin 3, (∀ b ∈ Γ, baseVal v b ≠ 2) → baseVal v a ≠ 2

private theorem same_positive (v : ℕ → Fin 3) (a : extPos.Term ℕ) :
    baseVal v ((positiveInclusion baseNeg).onTerm (basisEquiv.onTerm a)) =
      val v ((positiveInclusion negSym (some consSym)).onTerm a) := by
  induction a with
  | var => rfl
  | @func k f xs ih =>
    obtain ⟨op, h, hc⟩ := f
    cases op with
    | neg => exact (h rfl).elim
    | cons => exact (hc _ rfl rfl).elim
    | conj => exact congrArg₂ max (ih 0) (ih 1)

example : IsCSystemWithConsistencyOver negSym entails baseNeg baseEntails (some consSym)
    basisEquiv := by
  refine ⟨cyclic_lfi, ?_, ?_⟩
  · rintro ⟨Γ, ⟨a, ha, hn⟩, h⟩
    apply h
    intro b v hΓ
    have h₁ := ha v hΓ
    have h₂ := hn v hΓ
    change (if baseVal v a = 2 then 0 else 2) ≠ 2 at h₂
    simp [h₁] at h₂
  · intro Γ a
    simp only [entails, baseEntails, Set.forall_mem_image, Function.comp_apply]
    constructor
    · intro h v hv
      rw [same_positive v a]
      apply h v
      intro t ht
      rw [← same_positive v t]
      exact hv ht
    · intro h v hv
      rw [← same_positive v a]
      apply h v
      intro t ht
      rw [same_positive v t]
      exact hv ht

-- Pac has no unary consistency schemata that restore explosion. At the middle truth value,
-- negation and all three binary connectives preserve the middle value. Give atom 0 that
-- value and leave atom 1 false: every unary instance at atom 0 is designated, but atom 1 is not.
private inductive PacOp : ℕ → Type
  | neg : PacOp 1
  | conj : PacOp 2
  | disj : PacOp 2
  | imp : PacOp 2

private abbrev pac : Language := ⟨PacOp, fun _ => Empty⟩
private abbrev pacNeg : pac.Functions 1 := PacOp.neg

private def pacVal {V : Type*} (v : V → Fin 3) : pac.Term V → Fin 3
  | .var i => v i
  | .func .neg ts => 2 - pacVal v (ts 0)
  | .func .conj ts => min (pacVal v (ts 0)) (pacVal v (ts 1))
  | .func .disj ts => max (pacVal v (ts 0)) (pacVal v (ts 1))
  | .func .imp ts => if pacVal v (ts 0) = 0 then 2 else pacVal v (ts 1)

private def pacConsequence (Γ : Set (pac.Term ℕ)) (a : pac.Term ℕ) : Prop :=
  ∀ v : ℕ → Fin 3, (∀ b ∈ Γ, pacVal v b ≠ 0) → pacVal v a ≠ 0

private def middleAtZero (i : ℕ) : Fin 3 := if i = 0 then 1 else 0

private theorem unary_middle (s : pac.Term Unit) :
    pacVal middleAtZero (s.subst fun _ => .var 0) = 1 := by
  induction s with
  | var => rfl
  | @func k op ts ih =>
    cases op <;> simp [Language.Term.subst, pacVal, ih]

example (Δ : Set (pac.Term Unit)) : ¬ IsLFI pacNeg pacConsequence Δ := by
  intro h
  have exploded := (h.2 ∅).2 (.var 0) (.var 1)
  apply exploded middleAtZero _ rfl
  intro b hb
  simp only [Set.mem_insert_iff, Set.empty_union] at hb
  rcases hb with rfl | rfl | ⟨s, _, rfl⟩
  · decide
  · decide
  · rw [unary_middle]; decide

end FormalInconsistencyTests
