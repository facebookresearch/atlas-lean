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

/-- The clear-text scheme for a constant functionality of one private bit. -/
private noncomputable def clearBit : Scheme Unit Bool Unit Unit Unit Unit Bool Unit
    (fun _ _ _ => ()) where
  ppgen := PMF.pure ()
  setup _ := PMF.pure ()
  enc _ m := PMF.pure m.2
  keygen _ _ := PMF.pure ()
  dec _ _ := some ()
  correct := by intros; rfl

open Cslib.Crypto.Framework in
-- Against all distinguishers the clear-text scheme is not simulation secure: the simulator,
-- fixed before the messages, encrypts the challenge from its public input alone.
example : ¬ SimSecure (X := fun _ _ => Unit) (Y := fun _ _ => Bool) (Z := fun _ _ => Unit)
    (F := fun _ _ => Unit) (CRS := fun _ _ => Unit) (MSK := fun _ _ => Unit)
    (CT := fun _ _ => Bool) (SK := fun _ _ => Unit)
    (fun _ _ _ _ _ => ()) (fun _ _ => clearBit) (fun _ _ => True) := by
  rintro ⟨MSK', sim, h⟩
  have h1 : ∀ k, 0 < (1 : Polynomial ℕ).eval k := fun _ => by simp
  let D : (k : ℕ) → Unit × Bool × List Bool × List Unit → PMF Bool := fun _ o => PMF.pure o.2.1
  have hb : ∀ b : Bool, NegligibleAdv fun k =>
      advantage ((real clearBit ((), b) (List.ofFn fun (_ : Fin ((1 : Polynomial ℕ).eval k)) =>
          ((), false)) (List.ofFn fun (_ : Fin ((1 : Polynomial ℕ).eval k)) => ())).bind (D k))
        ((ideal clearBit (sim k ((1 : Polynomial ℕ).eval k)) ((), b)
          (List.ofFn fun (_ : Fin ((1 : Polynomial ℕ).eval k)) => ((), false))
          (List.ofFn fun (_ : Fin ((1 : Polynomial ℕ).eval k)) => ())).bind (D k)) := fun b =>
    h 1 1 1 h1 h1 h1 (fun _ => ((), b)) (fun _ _ => ((), false)) (fun _ _ => ()) D trivial
  have hreal : ∀ b k, (real clearBit ((), b) (List.ofFn fun (_ : Fin ((1 : Polynomial ℕ).eval k)) =>
      ((), false)) (List.ofFn fun (_ : Fin ((1 : Polynomial ℕ).eval k)) => ())).bind (D k) =
      PMF.pure b := by
    intro b k
    simp only [real, clearBit, D, PMF.pure_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    simp only [PMF.bind_const]
  have hsum := (hb true).add (hb false)
  refine not_negligibleAdv_const one_pos (hsum.mono fun k => ?_)
  simp only [Pi.add_apply, hreal, advantage, winProb, PMF.pure_apply]
  set w := ((ideal clearBit (sim k ((1 : Polynomial ℕ).eval k)) ((), false)
      (List.ofFn fun (_ : Fin ((1 : Polynomial ℕ).eval k)) => ((), false))
      (List.ofFn fun (_ : Fin ((1 : Polynomial ℕ).eval k)) => ())).bind (D k) true).toReal
  simp only [Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_zero]
  calc (1 : ℝ) = |(1 - w) + (w - 0)| := by norm_num
    _ ≤ |1 - w| + |w - 0| := abs_add_le _ _
    _ = |1 - w| + |0 - w| := by rw [abs_sub_comm w 0]

end Cslib.Crypto.PartiallyHidingFE
