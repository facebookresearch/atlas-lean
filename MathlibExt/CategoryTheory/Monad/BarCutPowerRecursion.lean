/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarTensorPowerWords
public import MathlibExt.AlgebraicTopology.SimplexCategory.CanonicalCutWord

/-!
# Original tensor-unit words under the canonical retained-cut recursion

Retaining the last original cut tensors the complete preceding word with
the original monoid object. Discarding it composes the preceding word with
the literal last unit insertion. Both formulas keep the original target
cardinality transport. No symmetry, unit cofibrancy or model assumption is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace CategoryTheory.Monad.BarCutPowerRecursion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

open BarTensorPowerWords
open SimplexCategory.RezkSharpDegeneracy.CanonicalWord

/-- Retaining the original last cut tensors the whole preceding word with `M`. -/
theorem powerWordMap_extend (M : C) [MonObj M] {n k : ℕ}
    (w : SimplexCategory.EpiDegeneracyWord n k) :
    powerWordMap M (extendWord w) = powerWordMap M w ▷ M := by
  induction w with
  | nil n =>
      change 𝟙 (power M n ⊗ M) = (𝟙 (power M n)) ▷ M
      exact (id_whiskerRight (power M n) M).symm
  | @cons n k i tail ih =>
      change powerWordMap M (extendWord tail) ≫ insertion M i.castSucc.rev =
        (powerWordMap M tail ≫ insertion M i.rev) ▷ M
      rw [Fin.rev_castSucc, insertion_succ, ih]
      exact (comp_whiskerRight (powerWordMap M tail) (insertion M i.rev) M).symm

/-- An original target-degree cast becomes precisely the source-power cast
of the contravariant bar map. -/
theorem powerWordMap_targetCast (M : C) [MonObj M] {n k l : ℕ} (h : k = l)
    (w : SimplexCategory.EpiDegeneracyWord n k) :
    powerWordMap M (targetCast h w) =
      eqToHom (congrArg (power M) h.symm) ≫ powerWordMap M w := by
  cases h
  exact (Category.id_comp _).symm

/-- Discarding the original last cut inserts exactly the original last monoid unit. -/
theorem powerWordMap_cons_last (M : C) [MonObj M] {n k : ℕ}
    (w : SimplexCategory.EpiDegeneracyWord n k) :
    powerWordMap M (.cons (Fin.last n) w) =
      powerWordMap M w ≫ lastInsertion M (power M n) := by
  change powerWordMap M w ≫ insertion M (Fin.last n).rev = _
  rw [show (Fin.last n).rev = (0 : Fin (n + 1)) by simp, insertion_zero]
  rfl

/-- The original quotient word in the actual ordered tensor-power coordinates. -/
abbrev fill (M : C) [MonObj M] {n : ℕ} (S : Finset (Fin n)) :
    power M S.card ⟶ power M n := powerWordMap M (ofCut S)

/-- The upper subset case retains every original position and its actual cardinality cast. -/
theorem fill_of_last_mem (M : C) [MonObj M] {n : ℕ}
    (S : Finset (Fin (n + 1))) (h : Fin.last n ∈ S) :
    fill M S = eqToHom (congrArg (power M) (card_of_last_mem S h)) ≫
      (fill M («prefix» S) ▷ M) := by
  dsimp only [fill]
  rw [ofCut, dite_eq_left h]
  have hbase : powerWordMap M (extendWord (ofCut («prefix» S))) =
      (powerWordMap M (ofCut («prefix» S)) ▷ M) :=
    powerWordMap_extend M (ofCut («prefix» S))
  have hcast :
      powerWordMap M (targetCast (card_of_last_mem S h).symm
        (extendWord (ofCut («prefix» S)))) =
      eqToHom (congrArg (power M) (card_of_last_mem S h)) ≫
        powerWordMap M (extendWord (ofCut («prefix» S))) :=
    powerWordMap_targetCast M (card_of_last_mem S h).symm (extendWord (ofCut («prefix» S)))
  exact hcast.trans (congrArg
    (fun f : power M ((«prefix» S).card + 1) ⟶ power M (n + 1) =>
      eqToHom (congrArg (power M) (card_of_last_mem S h)) ≫ f) hbase)

/-- The lower subset case retains every original position and its actual cardinality cast. -/
theorem fill_of_last_notMem (M : C) [MonObj M] {n : ℕ}
    (S : Finset (Fin (n + 1))) (h : Fin.last n ∉ S) :
    fill M S = eqToHom (congrArg (power M) (card_of_last_notMem S h)) ≫
      (fill M («prefix» S) ≫ lastInsertion M (power M n)) := by
  dsimp only [fill]
  rw [ofCut, dite_eq_right h]
  have hbase : powerWordMap M (.cons (Fin.last n) (ofCut («prefix» S))) =
      powerWordMap M (ofCut («prefix» S)) ≫ lastInsertion M (power M n) :=
    powerWordMap_cons_last M (ofCut («prefix» S))
  have hcast :
      powerWordMap M (targetCast (card_of_last_notMem S h).symm
        (.cons (Fin.last n) (ofCut («prefix» S)))) =
      eqToHom (congrArg (power M) (card_of_last_notMem S h)) ≫
        powerWordMap M (.cons (Fin.last n) (ofCut («prefix» S))) :=
    powerWordMap_targetCast M (card_of_last_notMem S h).symm
      (.cons (Fin.last n) (ofCut («prefix» S)))
  exact hcast.trans (congrArg
    (fun f : power M («prefix» S).card ⟶ power M (n + 1) =>
      eqToHom (congrArg (power M) (card_of_last_notMem S h)) ≫ f) hbase)

end CategoryTheory.Monad.BarCutPowerRecursion
