/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import MathlibExt.RingTheory.ConductorResidue

@[expose] public section

noncomputable section

namespace MathlibExtTest.RingTheory.ConductorResidue

variable {O B : Type*} [CommRing O] [CommRing B] [Algebra O B]
variable (q : Ideal B) [q.IsMaximal] (c : Ideal B)
variable (hc : ¬ c ≤ q)
variable (hclear : ∀ x ∈ c, ∀ b : B, ∃ o : O, algebraMap O B o = x * b)

/-- The generic equivalence has the stated type. -/
example : O ⧸ q.comap (algebraMap O B) ≃+* B ⧸ q :=
  Ideal.quotient_coprime_residue_equiv q c hc hclear

/-- The generic `Nat.card` corollary. -/
example : Nat.card (O ⧸ q.comap (algebraMap O B)) = Nat.card (B ⧸ q) :=
  Nat.card_congr (Ideal.quotient_coprime_residue_equiv q c hc hclear).toEquiv

/-- The generic `Submodule.cardQuot` corollary. -/
example : Submodule.cardQuot (q.comap (algebraMap O B) : Submodule O O) =
    Submodule.cardQuot (q : Submodule B B) :=
  Ideal.cardQuot_coprime_residue_eq q c hc hclear

/-- The simp lemma computes the equivalence on residue classes. -/
example (o : O) :
    Ideal.quotient_coprime_residue_equiv q c hc hclear (Ideal.Quotient.mk _ o) =
      Ideal.Quotient.mk _ (algebraMap O B o) := by
  simp

section Identity

variable {R : Type*} [CommRing R] (p : Ideal R) [p.IsMaximal]

/-- For the identity algebra, the full ideal `⊤` is coprime to every maximal ideal. -/
theorem top_not_le_of_isMaximal : ¬(⊤ : Ideal R) ≤ p :=
  fun h => (inferInstance : p.IsMaximal).ne_top (top_le_iff.mp h)

/-- For the identity algebra, every element is cleared by the full ideal `⊤`. -/
theorem top_clears_identity :
    ∀ x ∈ (⊤ : Ideal R), ∀ b : R, ∃ o : R, algebraMap R R o = x * b := by
  intro x _ b
  exact ⟨x * b, by simp⟩

/-- Identity-algebra specialization of the residue equivalence. -/
example : Nonempty (R ⧸ p.comap (algebraMap R R) ≃+* R ⧸ p) :=
  ⟨Ideal.quotient_coprime_residue_equiv p ⊤ (top_not_le_of_isMaximal p)
    (top_clears_identity)⟩

/-- Identity-algebra specialization of the `Nat.card` corollary. -/
example : Nat.card (R ⧸ p.comap (algebraMap R R)) = Nat.card (R ⧸ p) :=
  Nat.card_congr (Ideal.quotient_coprime_residue_equiv p ⊤ (top_not_le_of_isMaximal p)
    (top_clears_identity)).toEquiv

end Identity

section Concrete

/-- Fully concrete instance: `ZMod 2` with `q = ⊥` and `c = ⊤` satisfies the
hypotheses, so the equivalence and both corollaries are non-vacuous. -/
example : Nonempty ((ZMod 2) ⧸ (⊥ : Ideal (ZMod 2)).comap (algebraMap (ZMod 2) _) ≃+*
    (ZMod 2) ⧸ (⊥ : Ideal (ZMod 2))) := by
  have _inst := Ideal.bot_isMaximal (K := ZMod 2)
  exact ⟨Ideal.quotient_coprime_residue_equiv ⊥ ⊤ (top_not_le_of_isMaximal ⊥)
    (top_clears_identity)⟩

example : Nat.card ((ZMod 2) ⧸ (⊥ : Ideal (ZMod 2)).comap (algebraMap (ZMod 2) _)) =
    Nat.card ((ZMod 2) ⧸ (⊥ : Ideal (ZMod 2))) := by
  have _inst := Ideal.bot_isMaximal (K := ZMod 2)
  exact Nat.card_congr (Ideal.quotient_coprime_residue_equiv ⊥ ⊤ (top_not_le_of_isMaximal ⊥)
    (top_clears_identity)).toEquiv

end Concrete

end MathlibExtTest.RingTheory.ConductorResidue
