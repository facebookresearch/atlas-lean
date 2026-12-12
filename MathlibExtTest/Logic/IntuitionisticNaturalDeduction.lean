/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.IntuitionisticNaturalDeduction

/-!
# Tests of intuitionistic natural deduction

Concrete derivations exercise every connective rule and falsum elimination. Further examples
apply `WantedExt.Logic.IntuitionisticNaturalDeductionWanted.naturalDeduction_holds` to leastness,
finite support, both encoding equivalences, proper weakening and compound substitutions.
-/

@[expose] public section

namespace MathlibExtTest.Logic.IntuitionisticNaturalDeduction

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction
open WantedExt.Logic.IntuitionisticNaturalDeductionWanted

private abbrev P : Proposition Nat := .atom 0
private abbrev Q : Proposition Nat := .atom 1
private abbrev R : Proposition Nat := .atom 2
private abbrev premises : Ctx Nat := {P, .imp P Q}

private theorem modusPonens : Derives premises Q := by
  classical
  have h := (naturalDeduction_holds Nat Bool).2.1
  exact h.2.2.2.2.2.2.2.2 _ P Q (h.1 _ _ (by simp [premises]))
    (h.1 _ _ (by simp [premises]))

example : (Proposition.and P Q).neg = Proposition.imp (.and P Q) .falsum :=
  (naturalDeduction_holds Nat Bool).1 _

example :
    Derives ({P, Q} : Ctx Nat) (.and P Q) ∧
    Derives ({.and P Q} : Ctx Nat) P ∧
    Derives ({.and P Q} : Ctx Nat) Q ∧
    Derives ({P} : Ctx Nat) (.or P Q) ∧
    Derives ({Q} : Ctx Nat) (.or P Q) ∧
    Derives ({.or P Q, .imp P R, .imp Q R} : Ctx Nat) R ∧
    Derives ({Q} : Ctx Nat) (.imp P Q) ∧
    Derives premises Q := by
  classical
  rcases (naturalDeduction_holds Nat Bool).2.1 with
    ⟨hAss, hAnd, hLeft, hRight, hOrLeft, hOrRight, hOr, hImp, hApp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, modusPonens⟩
  · exact hAnd _ _ _ (hAss _ _ (by simp)) (hAss _ _ (by simp))
  · exact hLeft _ P Q (hAss _ _ (by simp))
  · exact hRight _ P Q (hAss _ _ (by simp))
  · exact hOrLeft _ _ _ (hAss _ _ (by simp))
  · exact hOrRight _ _ _ (hAss _ _ (by simp))
  · apply hOr _ P Q R
    · exact hApp _ P R (hAss _ _ (by simp)) (hAss _ _ (by simp))
    · exact hApp _ Q R (hAss _ _ (by simp)) (hAss _ _ (by simp))
    · exact hAss _ _ (by simp)
  · exact hImp _ _ _ (hAss _ _ (by simp))

example : Derives ({.falsum, P} : Ctx Nat) Q := by
  classical
  apply (naturalDeduction_holds Nat Bool).2.2.1
  exact (naturalDeduction_holds Nat Bool).2.1.1 _ _ (by simp)

example : SetDerives (premises : Set (Proposition Nat)) Q := by
  classical
  have h := naturalDeduction_holds Nat Bool
  have hc := h.2.1
  have hf := h.2.2.2.2.2.1
  apply h.2.2.2.1 (fun Γ A => SetDerives (Γ : Set (Proposition Nat)) A) _ _
    premises Q modusPonens
  · rcases hc with ⟨ha, hi, hl, hr, hol, hor, hoe, hii, hie⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro Γ A hA
      exact (hf Γ A).mpr (ha Γ A hA)
    · intro Γ A B hA hB
      exact (hf Γ _).mpr (hi Γ A B ((hf Γ A).mp hA) ((hf Γ B).mp hB))
    · intro Γ A B hAB
      exact (hf Γ A).mpr (hl Γ A B ((hf Γ _).mp hAB))
    · intro Γ A B hAB
      exact (hf Γ B).mpr (hr Γ A B ((hf Γ _).mp hAB))
    · intro Γ A B hA
      exact (hf Γ _).mpr (hol Γ A B ((hf Γ A).mp hA))
    · intro Γ A B hB
      exact (hf Γ _).mpr (hor Γ A B ((hf Γ B).mp hB))
    · intro Γ A B C hA hB hAB
      exact (hf Γ C).mpr (hoe Γ A B C ((hf _ C).mp hA) ((hf _ C).mp hB)
        ((hf Γ _).mp hAB))
    · intro Γ A B hB
      exact (hf Γ _).mpr (hii Γ A B ((hf _ B).mp hB))
    · intro Γ A B hAB hA
      exact (hf Γ B).mpr (hie Γ A B ((hf Γ _).mp hAB) ((hf Γ A).mp hA))
  · intro Γ A hBot
    exact (hf Γ A).mpr (h.2.2.1 Γ A ((hf Γ _).mp hBot))

example : SetDerives {A : Proposition Nat | ∃ n, A = .atom n} (.and P Q) := by
  classical
  apply (naturalDeduction_holds Nat Bool).2.2.2.2.1 _ _ |>.mpr
  refine ⟨{P, Q}, ?_, ?_⟩
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · have hc := (naturalDeduction_holds Nat Bool).2.1
    exact hc.2.1 _ _ _ (hc.1 _ _ (by simp)) (hc.1 _ _ (by simp))

example : Derives premises Q := by
  apply (naturalDeduction_holds Nat Bool).2.2.2.2.2.1 premises Q |>.mp
  exact ⟨premises, Set.Subset.rfl, modusPonens⟩

example : MinimalDerives (encodeCtx premises) (.atom (some 1)) :=
  (naturalDeduction_holds Nat Bool).2.2.2.2.2.2.1 premises Q |>.mp modusPonens

example : MinimalSetDerives (encode '' (premises : Set (Proposition Nat)))
    (.atom (some 1)) := by
  apply (naturalDeduction_holds Nat Bool).2.2.2.2.2.2.2.1 _ Q |>.mp
  exact ⟨premises, Set.Subset.rfl, modusPonens⟩

example : Derives (insert R premises) Q := by
  classical
  exact (naturalDeduction_holds Nat Bool).2.2.2.2.2.2.2.2.1 premises _ Q
    (Finset.subset_insert _ _) modusPonens

example : SetDerives {A : Proposition Nat | A ∈ premises ∨ ∃ n, A = .atom (n + 2)} Q := by
  apply (naturalDeduction_holds Nat Bool).2.2.2.2.2.2.2.2.2.1
    (premises : Set (Proposition Nat)) _ Q
  · intro A hA
    exact Or.inl hA
  · exact ⟨premises, Set.Subset.rfl, modusPonens⟩

private def σ (n : Nat) : Proposition Bool :=
  if n = 0 then .and (.atom false) (.atom true) else .or (.atom false) (.atom true)

example : Derives (substCtx σ premises) (.or (.atom false) (.atom true)) := by
  change Derives (substCtx σ premises) (Q.subst σ)
  exact (naturalDeduction_holds Nat Bool).2.2.2.2.2.2.2.2.2.2.1 σ premises Q modusPonens

example : SetDerives ((fun B => B.subst σ) '' (premises : Set (Proposition Nat)))
    (.or (.atom false) (.atom true)) := by
  change SetDerives ((fun B => B.subst σ) '' (premises : Set (Proposition Nat))) (Q.subst σ)
  exact (naturalDeduction_holds Nat Bool).2.2.2.2.2.2.2.2.2.2.2 σ _ Q
    ⟨premises, Set.Subset.rfl, modusPonens⟩

end MathlibExtTest.Logic.IntuitionisticNaturalDeduction
