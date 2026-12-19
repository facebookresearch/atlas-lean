/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.FirstOrder.CraigInterpolation

/-!
# A shared unary predicate in an interpolant

The premise requires a witness for both `P` and `R`. The same element witnesses `R` or `Q`
in the conclusion, but the interpolant cannot mention either of the private predicates.
-/

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Logic.FOLCraigWanted

namespace CSLibExtTest.Logics.FirstOrder.CraigInterpolation

private inductive Rel : ℕ → Type
  | p : Rel 1
  | q : Rel 1
  | r : Rel 1

private def L : Language where
  Functions _ := Empty
  Relations := Rel

private def atom (symbol : Rel 1) : L.BoundedFormula Empty 1 :=
  .rel symbol (fun _ => .var (.inr 0))

private def premise : L.Sentence := (atom .p ⊓ atom .r).ex
private def conclusion : L.Sentence := (atom .r ⊔ atom .q).ex

private theorem entails (M : Type) [L.Structure M] (h : M ⊨ premise) : M ⊨ conclusion := by
  unfold Sentence.Realize Formula.Realize at h ⊢
  simp only [premise, conclusion, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup] at h ⊢
  obtain ⟨x, _, hr⟩ := h
  exact ⟨x, Or.inl hr⟩

private theorem shared : formulaSymbols premise ∩ formulaSymbols conclusion ⊆
    {Sum.inr ⟨1, Rel.r⟩} := by
  intro s hs
  change s ∈ formulaSymbols premise ∧ s ∈ formulaSymbols conclusion at hs
  have atomSym (symbol : Rel 1) : formulaSymbols (atom symbol) = {Sum.inr ⟨1, symbol⟩} := by
    simp [atom, formulaSymbols, termSymbols]
  have negSym {n : ℕ} (f : L.BoundedFormula Empty n) : formulaSymbols f.not = formulaSymbols f := by
    change formulaSymbols f ∪ ∅ = _
    simp
  have supSym {n : ℕ} (f g : L.BoundedFormula Empty n) :
      formulaSymbols (f ⊔ g) = formulaSymbols f ∪ formulaSymbols g := by
    change formulaSymbols f.not ∪ formulaSymbols g = _
    rw [negSym]
  have infSym {n : ℕ} (f g : L.BoundedFormula Empty n) :
      formulaSymbols (f ⊓ g) = formulaSymbols f ∪ formulaSymbols g := by
    change formulaSymbols (f.imp g.not).not = _
    rw [negSym]
    change formulaSymbols f ∪ formulaSymbols g.not = _
    rw [negSym]
  have exSym (f : L.BoundedFormula Empty 1) : formulaSymbols f.ex = formulaSymbols f := by
    change formulaSymbols f.not.all.not = _
    rw [negSym]
    exact negSym f
  simp only [premise, conclusion, exSym, infSym, supSym, atomSym, Set.mem_union,
    Set.mem_singleton_iff] at hs ⊢
  rcases hs with ⟨h | h, k | k⟩ <;> first | exact h | exact k | (cases h; cases k)

example : ∃ θ : L.Sentence,
    (∀ (M : Type) [L.Structure M], (M ⊨ premise) → (M ⊨ θ)) ∧
    (∀ (M : Type) [L.Structure M], (M ⊨ θ) → (M ⊨ conclusion)) ∧
    formulaSymbols θ ⊆ {Sum.inr ⟨1, Rel.r⟩} := by
  obtain ⟨θ, hp, hq, hs⟩ := fol_craig_interpolation
    (L := L) (φ := premise) (ψ := conclusion) (h := entails)
  exact ⟨θ, hp, hq, hs.trans shared⟩

@[instance_reducible]
private def onePoint (sharedHolds : Bool) : L.Structure Unit where
  funMap f _ := f.elim
  RelMap symbol _ := match symbol with
    | .p => True
    | .q => False
    | .r => sharedHolds = true

example : @Sentence.Realize L Unit (onePoint true) premise := by
  unfold Sentence.Realize Formula.Realize
  simp only [premise, BoundedFormula.realize_ex, BoundedFormula.realize_inf]
  exact ⟨(), True.intro, rfl⟩

example : ¬@Sentence.Realize L Unit (onePoint false) conclusion := by
  unfold Sentence.Realize Formula.Realize
  simp only [conclusion, BoundedFormula.realize_ex, BoundedFormula.realize_sup]
  rintro ⟨_, h | h⟩
  · exact Bool.false_ne_true h
  · exact h

-- The carrier alone does not determine the truth of a nullary predicate.
private def flags : Language where
  Functions _ := Empty
  Relations _ := Unit

@[instance_reducible]
private def emptyFlag (value : Bool) : flags.Structure Empty where
  funMap f _ := f.elim
  RelMap _ _ := value = true

private def flag : flags.Sentence := .rel () (fun i : Fin 0 => i.elim0)

example : ∃ θ : flags.Sentence, @Sentence.Realize flags Empty (emptyFlag true) θ ∧
    ¬@Sentence.Realize flags Empty (emptyFlag false) θ := by
  obtain ⟨θ, hp, hq, _⟩ := fol_craig_interpolation (L := flags) (φ := flag) (ψ := flag)
    (h := fun _ _ h => h)
  exact ⟨θ, @hp Empty (emptyFlag true) rfl,
    fun h => Bool.false_ne_true (@hq Empty (emptyFlag false) h)⟩

end CSLibExtTest.Logics.FirstOrder.CraigInterpolation
