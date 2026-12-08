/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.MaxSAT.ThreeWise
meta import CSLibExt.Algorithms.SAT.MaxSAT.ThreeWise

namespace Cslib.Algorithms.SAT.MaxSAT.ThreeWise.Tests

-- At one variable the seed consists entirely of the intercept.
#guard (enumerate 1).length == 2
#guard (enumerate 1).countP (fun x => x 0) == 1

-- The first seed bit is the intercept; non-power-of-two sizes still round up.
#guard (enumerate 3).map (fun x => [x 0, x 1, x 2]) ==
  [[false, false, false], [true, true, true], [false, true, false], [true, false, true],
   [false, false, true], [true, true, false], [false, true, true], [true, false, false]]
#guard (enumerate 5).length == 16
#guard (assignments 1).card == 2
#guard (assignments 4).card == 8

private def patterns : List (Fin 3 → Bool) := do
  let a ← [false, true]
  let b ← [false, true]
  let c ← [false, true]
  pure fun i => if i = 0 then a else if i = 1 then b else c

-- On every triple of coordinates of the four-variable family, each pattern occurs once.
-- In particular this checks triples using the nontrivial fourth coefficient row.
#guard (enumerate 4).length == 8
#guard (List.finRange 4).all fun j => patterns.all fun b =>
  (enumerate 4).countP (fun x => decide ((fun i => x (j.succAbove i)) = b)) == 1

private def evenWord (b : Fin 3 → Bool) : Fin 4 → Bool :=
  Fin.snoc b (Bool.xor (Bool.xor (b 0) (b 1)) (b 2))

-- Falsification patterns for eight different width-four clauses. Exactly one such clause is
-- false on each listed assignment, whereas an odd-parity word satisfies every clause.
private def satExcluding (x : Fin 4 → Bool) (b : Fin 3 → Bool) : Bool :=
  (List.finRange 4).any (fun i => x i != evenWord b i)

private def total (x : Fin 4 → Bool) : ℕ := patterns.countP (satExcluding x)

#guard (enumerate 4).all (fun x => total x == 7)
#guard total (fun i => i == 3) == 8

private def exclusionClause (b : Fin 3 → Bool) : Finset (Lit 4) :=
  Finset.univ.image (fun i => (i, !evenWord b i))

example (b : Fin 3 → Bool) : (exclusionClause b).card = 4 := by
  rw [exclusionClause, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fin]

example (x : Fin 4 → Bool) (b : Fin 3 → Bool) :
    clauseSat x (exclusionClause b) ↔ satExcluding x b = true := by
  simp only [clauseSat, exclusionClause, Finset.mem_image, Finset.mem_univ, true_and,
    satExcluding, List.any_eq_true, List.mem_finRange, bne_iff_ne]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, he⟩
    refine ⟨i, ?_⟩
    rw [he]
    change (!evenWord b i) ≠ evenWord b i
    cases evenWord b i <;> decide
  · rintro ⟨i, hi⟩
    refine ⟨(i, !evenWord b i), ⟨i, rfl⟩, ?_⟩
    cases h : x i <;> cases hb : evenWord b i <;> simp_all

-- An indexed formula can count a repeated clause, including a tautological one. Signed-literal
-- width three only requires two variables in this example.
private def taut : Finset (Lit 2) := {(0, false), (0, true), (1, true)}

example : ∃ x ∈ assignments 2,
    7 * (Finset.univ : Finset (Fin 3)).card ≤
      8 * ((Finset.univ : Finset (Fin 3)).filter (fun _ => clauseSat x taut)).card := by
  apply exists_assignment_seven_eighths (F := fun _ => taut)
  intro _ _
  decide +kernel

end Cslib.Algorithms.SAT.MaxSAT.ThreeWise.Tests
