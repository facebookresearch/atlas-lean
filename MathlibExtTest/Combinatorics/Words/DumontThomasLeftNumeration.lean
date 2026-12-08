/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.DumontThomasLeftNumeration
import Mathlib.Order.Filter.AtTopBot.Basic

open MetaMathlibExt Filter

private def twice : Unit → List Unit := fun _ => [(), ()]
private def constantLeft : ℕ → Unit := fun _ => ()

private theorem twice_span (k : ℕ) : (morphIterate twice k [()]).length = 2 ^ k := by
  induction k with
  | zero => simp [morphIterate_zero]
  | succ k ih =>
      rw [show k + 1 = 1 + k by omega, morphIterate_add]
      change (morphIterate twice k ([()] ++ [()])).length = 2 ^ (1 + k)
      rw [morphIterate_append, List.length_append, ih, pow_add, pow_one]
      omega

private theorem twice_grows :
    Tendsto (fun k => (morphIterate twice k [()]).length) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => ?_⟩
  rw [twice_span]
  exact hk.trans (show k < 2 ^ k from Nat.lt_two_pow_self).le

private theorem twice_substitution : IsSubstitution twice :=
  IsSubstitution.of_nonempty_images (fun _ => by simp [twice]) twice_grows

private theorem constantLeft_periodic (m i : ℕ)
    (hi : i < (morphIterate twice 2 ((List.range m).reverse.map constantLeft)).length) :
    (morphIterate twice 2 ((List.range m).reverse.map constantLeft))[
      (morphIterate twice 2 ((List.range m).reverse.map constantLeft)).length - 1 - i]'(by omega) =
      constantLeft i :=
  Subsingleton.elim _ _

-- With period two, the depths are even. At magnitude five the depth jumps from two to four.
example : (morphIterate twice 2 [()]).length = 4 := by decide

private def atFive (i : ℕ) : List Unit × Unit := (if i = 2 then [] else [()], ())

-- At depth four, the prefix before position −5 has length eleven and binary digits 1011.
-- Check the exact admissibility and the non-final first block without using the theorem.
private theorem atFive_valid :
    (2 ∣ 4) ∧ 5 ≤ (morphIterate twice 4 [()]).length ∧
      IsLetterAdmissibleSequence twice () atFive (4 - 1) ∧
      ((List.range 2).map fun t => morphIterate twice (2 - 1 - t) (atFive (4 - 1 - t)).1).flatten ++
        [(atFive (4 - 2)).2] ≠ morphIterate twice 2 [()] ∧
      (List.range ((morphIterate twice 4 [()]).length - 5)).map
        (fun t => constantLeft ((morphIterate twice 4 [()]).length - 1 - t)) =
        ((List.range 4).reverse.map fun j => morphIterate twice j (atFive j).1).flatten := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  refine ⟨fun i _ => ?_, by decide⟩
  change (if i = 2 then [] else [()]) ++ [()] <+: [(), ()]
  split
  · exact ⟨[()], rfl⟩
  · exact ⟨[], rfl⟩

-- The theorem identifies this independently checked expansion, including its depth.
example : ∃ (k : ℕ) (s : ℕ → List Unit × Unit), k = 4 ∧
    IsLetterAdmissibleSequence twice () s (k - 1) ∧
    (List.range k).reverse.map (fun i => (s i).1.length) = [1, 0, 1, 1] := by
  obtain ⟨k, s, ⟨_, _, hs, _, _⟩, huniq⟩ :=
    dumontThomas_numeration_leftPeriodic (η := twice) twice_substitution () twice_grows
      constantLeft rfl 2 (by decide) constantLeft_periodic 5 (by decide)
  obtain ⟨hk, he⟩ := huniq 4 atFive atFive_valid
  subst k
  refine ⟨4, s, rfl, hs, ?_⟩
  change [(s 3).1.length, (s 2).1.length, (s 1).1.length, (s 0).1.length] = [1, 0, 1, 1]
  simpa only [← he 3 (by decide), ← he 2 (by decide), ← he 1 (by decide), ← he 0 (by decide)]
    using (show [(atFive 3).1.length, (atFive 2).1.length, (atFive 1).1.length,
      (atFive 0).1.length] = [1, 0, 1, 1] by decide)
