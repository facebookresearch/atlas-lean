/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.DiscreteLogHash
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for collision-resistant hashing from the discrete logarithm

**A group of prime order.** In `ZMod 5` written multiplicatively, with generator `g = ofAdd 1`
and `q = 5`:
* the key `h = g ^ 2` has the collision `(0, 1) ≠ (2, 0)`, and the formula recovers the discrete
  logarithm `2 = (0 - 2) / (0 - 1)` of the key;
* `finder`, which reads the discrete logarithm `α` of the key off `h` and outputs
  `((0, 1), (α, 0))`, finds a collision for every key: its collision advantage is `1`, so the
  discrete-logarithm algorithm made from it has advantage `1`, and it outputs `α` on every key;
* `constFinder`, which outputs `((0, 0), (0, 0))`, never finds a collision, while the algorithm
  made from it outputs `0` and so wins on the key `1`: advantage `1/5`, so the bound can be strict.

**A group that `g` does not generate.** In `(ZMod 11)ˣ`, of order `10`, the element `3` has order
`5`; the key `3 ^ 3` has the collision `(1, 1) ≠ (4, 0)`, from which the formula recovers `3`.

**A family.** With the classes of families whose collision finders draw uniform coins and whose
discrete-logarithm algorithms have negligible advantage, the asymptotic clause of
`collision_resistant_of_dlog` applies to the constant family `n ↦ ZMod 5`, and its hypotheses can
all hold: `wrongFinder`, from which the algorithm computes the discrete logarithm plus `1`, gives an
admissible family.
-/

@[expose] public section

namespace Cslib.Crypto.DiscreteLogHashTests

open Finset Cslib.Crypto.Framework Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.Assumptions
  Cslib.Crypto.DiscreteLogHash
open Cslib.Probability.PMF (uniformOfFintype)

/-! ### A group of prime order -/

/-- The group `ZMod 5`, written multiplicatively. -/
abbrev G5 := Multiplicative (ZMod 5)

/-- The generator `ofAdd 1`. -/
abbrev g : G5 := Multiplicative.ofAdd 1

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem hg : g ^ 5 = 1 := by decide

theorem hg1 : g ≠ 1 := by decide

/-- The key `g ^ 2` has the collision `(0, 1) ≠ (2, 0)`. -/
theorem isCollision_key_two :
    IsCollision ((hashFamily 5 g).hash (gpow g (2 : ZMod 5))) ((0, 1), (2, 0)) := by
  decide

/-- The formula recovers the discrete logarithm `2` of the key from the collision. -/
theorem recovered_key_two : (2 : ZMod 5) = (0 - 2) / (0 - 1) :=
  (isCollision_spec hg hg1 isCollision_key_two).2

example : ((0 : ZMod 5) - 2) / (0 - 1) = 2 := by
  rw [div_eq_iff (by decide)]
  decide

/-- A collision finder that reads the discrete logarithm `α` of the key off `h` and outputs
`((0, 1), (α, 0))`. -/
noncomputable def finder : CollisionFinder G5 (ZMod 5 × ZMod 5) Unit where
  coins := uniformOfFintype Unit
  find h _ := ((0, 1), (Multiplicative.toAdd h, 0))

theorem finder_isCollision (h : G5) (u : Unit) :
    IsCollision ((hashFamily 5 g).hash h) (finder.find h u) := by
  revert h u
  decide

theorem collAdvantage_finder : collAdvantage (hashFamily 5 g) finder = 1 :=
  collAdvantage_eq_one_of_forall _ _ finder_isCollision

/-- The discrete-logarithm algorithm made from `finder` has advantage `1`. -/
theorem dlogGame_solver_finder : winProb (dlogGame 5 g (solver finder)) = 1 :=
  le_antisymm (winProb_le_one _)
    (collAdvantage_finder ▸ collAdvantage_le_dlogGame hg hg1 finder rfl)

/-- It outputs the discrete logarithm of every key. -/
example (h : G5) : solver finder h () = Multiplicative.toAdd h := by
  have hlog : ∀ h : G5, gpow g (Multiplicative.toAdd h) = h := by decide
  have := solver_eq_of_isCollision hg hg1 finder (α := Multiplicative.toAdd h) (s := ())
    (finder_isCollision _ ())
  rwa [hlog] at this

/-- A collision finder that outputs `((0, 0), (0, 0))`. -/
noncomputable def constFinder : CollisionFinder G5 (ZMod 5 × ZMod 5) Unit where
  coins := uniformOfFintype Unit
  find _ _ := ((0, 0), (0, 0))

theorem collAdvantage_constFinder : collAdvantage (hashFamily 5 g) constFinder = 0 := by
  rw [collAdvantage, collGame]
  have : (fun s : G5 => constFinder.coins.map fun r =>
      decide (IsCollision ((hashFamily 5 g).hash s) (constFinder.find s r))) =
      fun _ => PMF.pure false := by
    funext s
    rw [← PMF.map_const constFinder.coins false]
    congr 1
  rw [this, PMF.bind_const, winProb_pure]
  rfl

/-- The algorithm made from `constFinder` outputs `0`, which is right on the key `1` only: its
advantage `1/5` exceeds the collision advantage `0`. -/
theorem dlogGame_solver_constFinder : winProb (dlogGame 5 g (solver constFinder)) = 1 / 5 := by
  have hsolver : solver constFinder = fun _ _ => 0 := by
    funext h s
    simp [solver, constFinder, Cslib.Crypto.Protocols.Commitment.Pedersen.extract]
  rw [dlogGame, winProb_map_uniform, hsolver]
  have : (univ.filter fun ω : ZMod 5 × Unit =>
      decide (gpow g (0 : ZMod 5) = gpow g ω.1) = true).card = 1 := by
    decide
  rw [this]
  simp

/-! ### A group that `g` does not generate -/

/-- The unit `3` of `ZMod 11`, of order `5`. -/
def g11 : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩

theorem hg11 : g11 ^ 5 = 1 := by decide

theorem hg11_ne : g11 ≠ 1 := by decide

/-- `3` does not generate `(ZMod 11)ˣ`: `2` is not one of its powers. -/
example : ∀ a : ZMod 5, gpow g11 a ≠ ⟨2, 6, by decide, by decide⟩ := by decide

/-- The key `3 ^ 3` has the collision `(1, 1) ≠ (4, 0)`. -/
theorem isCollision_key_three :
    IsCollision ((hashFamily 5 g11).hash (gpow g11 (3 : ZMod 5))) ((1, 1), (4, 0)) := by
  decide

/-- The formula recovers the discrete logarithm `3` of the key from the collision. -/
example : (3 : ZMod 5) = (1 - 4) / (0 - 1) :=
  (isCollision_spec hg11 hg11_ne isCollision_key_three).2

/-! ### A family -/

/-- For the constant family `n ↦ ZMod 5`, a family of collision finders with uniform coins whose
discrete-logarithm algorithms have negligible advantage has negligible collision advantage. -/
theorem negligibleAdv_collAdvantage (A : ℕ → CollisionFinder G5 (ZMod 5 × ZMod 5) Unit)
    (hcoins : ∀ n, (A n).coins = uniformOfFintype Unit)
    (hA : NegligibleAdv fun n => winProb (dlogGame 5 g (solver (A n)))) :
    NegligibleAdv fun n => collAdvantage (hashFamily 5 g) (A n) :=
  (collision_resistant_of_dlog (G := fun _ => G5) (q := fun _ => 5) (g := fun _ => g)
    (fun _ => hg) (fun _ => hg1) (fun _ => Unit)).2.2
    (fun A => (∀ n, (A n).coins = uniformOfFintype Unit) ∧
      NegligibleAdv fun n => winProb (dlogGame 5 g (solver (A n))))
    (fun B => NegligibleAdv fun n => winProb (dlogGame 5 g (B n)))
    (fun _ h => h.1) (fun _ h => h.2) (fun _ h => h) A ⟨hcoins, hA⟩

/-- A collision finder whose discrete-logarithm algorithm is always wrong: for the discrete
logarithm `α` of the key it outputs `((α + 1, 0), (0, 1))`, from which the algorithm computes
`α + 1`. -/
noncomputable def wrongFinder : CollisionFinder G5 (ZMod 5 × ZMod 5) Unit where
  coins := uniformOfFintype Unit
  find h _ := ((Multiplicative.toAdd h + 1, 0), (0, 1))

theorem dlogGame_solver_wrongFinder : winProb (dlogGame 5 g (solver wrongFinder)) = 0 := by
  have hsolver : solver wrongFinder = fun h _ => Multiplicative.toAdd h + 1 := by
    funext h s
    simp [solver, wrongFinder, Cslib.Crypto.Protocols.Commitment.Pedersen.extract]
  rw [dlogGame, winProb_map_uniform, hsolver]
  have : (univ.filter fun ω : ZMod 5 × Unit =>
      decide (gpow g (Multiplicative.toAdd (gpow g ω.1) + 1) = gpow g ω.1) = true).card = 0 := by
    decide
  rw [this]
  simp

/-- The hypotheses of the asymptotic clause can hold together: the constant family of
`wrongFinder` draws uniform coins and its algorithms have advantage `0`. -/
example : NegligibleAdv fun _ : ℕ => collAdvantage (hashFamily 5 g) wrongFinder :=
  negligibleAdv_collAdvantage (fun _ => wrongFinder) (fun _ => rfl)
    (by simpa [dlogGame_solver_wrongFinder] using negligibleAdv_zero)

end Cslib.Crypto.DiscreteLogHashTests
