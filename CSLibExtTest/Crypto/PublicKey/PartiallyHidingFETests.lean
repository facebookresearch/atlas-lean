/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.PartiallyHidingFE

/-!
# Tests for partially hiding functional encryption

A scheme that sends the private input in the clear satisfies the syntax and correctness of
`Scheme` (it is of course not simulation secure), and a function with one quadratic and one
public-input term has degree at most two in the private input.
-/

namespace Cslib.Crypto.PartiallyHidingFE

/-- A correct but insecure scheme: the ciphertext is the private input and the functional key
is the function description itself. -/
private noncomputable def clear {X Y Z F : Type} (eval : F → X → Y → Z) :
    Scheme X Y Z F Unit Unit Y F eval where
  ppgen := PMF.pure ()
  setup _ := PMF.pure ()
  enc _ m := PMF.pure m.2
  keygen _ f := PMF.pure f
  dec f c := some (eval f c.1 c.2)
  correct := by
    intro _ _ _ _ x y ct hct f sk hsk
    rw [PMF.support_pure, Set.mem_singleton_iff] at hct hsk
    subst hct hsk
    rfl

-- With no further messages and no keys, the real distribution is the image of `ppgen`, `setup`
-- and the challenge encryption.
example {X Y Z F : Type} (eval : F → X → Y → Z) (m : X × Y) :
    real (clear eval) m [] [] = PMF.pure ((), m.2, [], []) := by
  simp only [real, clear, PMF.pure_bind, List.mapM_nil]
  exact (PMF.pure_bind _ _).trans (PMF.pure_map _ _)

-- `y₀ y₁ + x₀` over `ZMod 5` has degree at most two in the private input, with every
-- coefficient function allowed.
example : DegreeTwo (p := 5) (a := 1) (b := 2) (m := 1) Set.univ
    (fun x y _ => y 0 * y 1 + x 0) := by
  intro _
  refine ⟨fun i j _ => if i = 0 ∧ j = 1 then 1 else 0, fun _ _ => 0, fun x => x 0,
    fun _ _ => trivial, fun _ => trivial, trivial, ?_⟩
  intro x y
  simp [Fin.sum_univ_two]

end Cslib.Crypto.PartiallyHidingFE
