/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.ShoupComposition

/-!
# Tests for Shoup's XOR-masking composition theorem

The base family is the truncation compression `trunc`, which keeps the masked chaining value and
drops the message block, with parameters `k n = n`, `b n = n + 1`, `s n = 1` and `t n = n + 1`.
The admissible step adversaries are those with negligible advantage, and the admissible cascade
adversaries are those whose reduction is admissible, so every hypothesis of `shoupComposition`
holds; the nonempty cascade class is witnessed by the adversary `echo` that answers its own
target, against which the reduction never wins.

* The step bound and the step recursion at the last step of a four-step cascade.
* The input, output and key lengths for `n = 3`: `8`, `4` and `3 + 4 * (⌊log₂ 4⌋ + 1)` bits.
* The advantage bound, twice: `echo` has cascade advantage `0`, and the adversary `flip`, which
  changes the first message block, breaks the truncation cascade with advantage `1`, so the
  reduction built from it finds a compression collision with probability at least `1 / (n + 1)`.
* Target collision resistance of the cascade, applied to `echo`.
-/

namespace CSLibExtTest.TheoryOfComputation.ShoupComposition

open Cslib.Crypto.Framework Cslib.Crypto.ShoupComposition

/-- The truncation compression: it keeps the first `b` bits and drops the message block. -/
noncomputable def trunc (k b s : ℕ) : HashFamily (Bits k) (Bits (b + s)) (Bits b) where
  gen := PMF.pure fun _ => false
  hash _ z := fun j => z (Fin.castAdd s j)

/-- The cascade adversary that commits to the all-zero input and answers it. -/
noncomputable def echo (k b s t : ℕ) : TCRAdversary (Bits k × Masks b t) (Input b s t) Unit where
  coins := PMF.pure ()
  commit _ := (fun _ => false, fun _ _ => false)
  find _ _ := (fun _ => false, fun _ _ => false)

/-- The cascade adversary that commits to the all-zero input and answers it with the first
message block set to `1`. -/
noncomputable def flip (k b t : ℕ) [NeZero t] : TCRAdversary (Bits k × Masks b t) (Input b 1 t) Unit where
  coins := PMF.pure ()
  commit _ := (fun _ => false, fun _ _ => false)
  find _ _ := (fun _ => false, fun j _ => decide (j = 0))

theorem winProb_bind_map_const {α β : Type*} (μ : PMF α) (ν : PMF β) (f : α → β → Bool)
    (c : Bool) (h : ∀ a b, f a b = c) :
    winProb (μ.bind fun a => ν.map (f a)) = if c then 1 else 0 := by
  have hf : (fun a => ν.map (f a)) = fun _ => PMF.pure c := funext fun a => by
    rw [show f a = Function.const β c from funext (h a), PMF.map_const]
  rw [hf, PMF.bind_const, winProb_pure]

/-- Two truncation inputs with the same message block collide only if they are equal. -/
theorem trunc_not_collision {k b s : ℕ} (key : Bits k) (L L' : Bits b) (m : Bits s) :
    ¬ IsCollision ((trunc k b s).hash key) (Fin.append L m, Fin.append L' m) := by
  rintro ⟨hne, heq⟩
  apply hne
  have hL : L = L' := funext fun j => by simpa [trunc] using congrFun heq j
  rw [hL]

/-- The reduction built from `echo` never wins against the truncation compression. -/
theorem tcrAdvantage_reduction_echo (k b s t : ℕ) [NeZero t] :
    tcrAdvantage (trunc k b s) (reduction (trunc k b s) (echo k b s t)) = 0 := by
  rw [tcrAdvantage, tcrGame, winProb_bind_map_const _ _ _ false fun key ρ => decide_eq_false ?_]
  · rfl
  exact trunc_not_collision key _ _ _

/-- The truncation cascade does not depend on the message blocks. -/
theorem segment_trunc {k b s t : ℕ} (key : Bits k) (κ : Masks b t) (x y : Input b s t)
    (start len : ℕ) (h : Bits b) :
    segment (trunc k b s) key κ x start len h = segment (trunc k b s) key κ y start len h := by
  simp only [Cslib.Crypto.ShoupComposition.segment, trunc, Fin.append_left]

/-- `flip` breaks the truncation cascade with advantage `1`. -/
theorem tcrAdvantage_cascade_flip (k b t : ℕ) [NeZero t] :
    tcrAdvantage (cascade (trunc k b 1)) (flip k b t) = 1 := by
  rw [tcrAdvantage, tcrGame, winProb_bind_map_const _ _ _ true fun key ρ => decide_eq_true ?_]
  · rfl
  refine ⟨fun h => ?_, segment_trunc _ _ _ _ _ _ _⟩
  have h0 := congrFun (congrFun (congrArg Prod.snd h) 0) 0
  simp [flip] at h0

/-- Step adversaries against the truncation family with negligible advantage. -/
def AdmStep (B : (n : ℕ) → TCRAdversary (Bits n) (Bits (n + 1 + 1))
    (ReductionCoins Unit (n + 1) (n + 1))) : Prop :=
  NegligibleAdv fun n => tcrAdvantage (trunc n (n + 1) 1) (B n)

/-- Cascade adversaries whose reduction is an admissible step adversary. -/
def AdmCascade (A : (n : ℕ) → TCRAdversary (Bits n × Masks (n + 1) (n + 1))
    (Input (n + 1) 1 (n + 1)) Unit) : Prop :=
  AdmStep fun n => reduction (trunc n (n + 1) 1) (A n)

theorem admCascade_echo : AdmCascade fun n => echo n (n + 1) 1 (n + 1) := by
  unfold AdmCascade AdmStep
  simp only [tcrAdvantage_reduction_echo]
  exact negligibleAdv_zero

-- `shoupComposition` for the truncation family, with every hypothesis discharged.
local macro "truncShoup" : term =>
  `(shoupComposition (fun n => n) (fun n => n + 1) (fun _ => 1) (fun n => n + 1)
    (fun _ => le_rfl) ⟨Polynomial.X + 1, fun n => by simp⟩ (fun n => trunc n (n + 1) 1)
    (fun _ => Unit) AdmCascade AdmStep ⟨_, admCascade_echo⟩ (fun _ h => h) (fun _ h => h))

/-- A key for `n = 3`: the zero compression key and all-one masks. -/
def key₃ : Bits 3 × Masks 4 4 := (fun _ => false, fun _ _ => true)

/-- An input for `n = 3`: an all-one initial chaining value and zero message blocks. -/
def x₃ : Input 4 1 4 := (fun _ => true, fun _ _ => false)

/-! ### The step bound and the step recursion -/

example : padicValNat 2 (3 + 1) < Nat.log 2 4 + 1 :=
  (truncShoup.1 3 key₃ x₃ ⟨3, by decide⟩).1

example : segment (trunc 3 4 1) key₃.1 key₃.2 x₃ 0 4 x₃.1 =
    (trunc 3 4 1).hash key₃.1 (Fin.append
      (xor (segment (trunc 3 4 1) key₃.1 key₃.2 x₃ 0 3 x₃.1)
        (maskAt key₃.2 (padicValNat 2 4))) (x₃.2 3)) :=
  (truncShoup.1 3 key₃ x₃ ⟨3, by decide⟩).2

/-! ### Lengths -/

example : (encodeInput x₃).length = 8 := by
  rw [(truncShoup.2.1 3 key₃ x₃).1]

example : 4 < (encodeInput x₃).length :=
  (truncShoup.2.1 3 key₃ x₃).2.1

example : (List.ofFn ((cascade (trunc 3 4 1)).hash key₃ x₃)).length = 4 :=
  (truncShoup.2.1 3 key₃ x₃).2.2.1

example : (encodeKey key₃).length = 3 + 4 * (Nat.log 2 4 + 1) :=
  (truncShoup.2.1 3 key₃ x₃).2.2.2

/-! ### The advantage bound -/

/-- `echo` has cascade advantage `0`, since its reduction has advantage `0`. -/
example (n : ℕ) : tcrAdvantage (cascade (trunc n (n + 1) 1)) (echo n (n + 1) 1 (n + 1)) = 0 := by
  have h := truncShoup.2.2.1 n (echo n (n + 1) 1 (n + 1))
  rw [tcrAdvantage_reduction_echo] at h
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h0 := winProb_nonneg (tcrGame (cascade (trunc n (n + 1) 1)) (echo n (n + 1) 1 (n + 1)))
  rw [div_le_iff₀ hpos, zero_mul] at h
  exact le_antisymm h h0

/-- The reduction built from `flip` finds a compression collision with probability at least
`1 / (n + 1)`. -/
example (n : ℕ) : 1 / ((n + 1 : ℕ) : ℝ) ≤
    tcrAdvantage (trunc n (n + 1) 1) (reduction (trunc n (n + 1) 1) (flip n (n + 1) (n + 1))) := by
  have h := truncShoup.2.2.1 n (flip n (n + 1) (n + 1))
  rwa [tcrAdvantage_cascade_flip] at h

/-! ### Target collision resistance -/

example : NegligibleAdv fun n =>
    tcrAdvantage (cascade (trunc n (n + 1) 1)) (echo n (n + 1) 1 (n + 1)) :=
  truncShoup.2.2.2 _ admCascade_echo

end CSLibExtTest.TheoryOfComputation.ShoupComposition
