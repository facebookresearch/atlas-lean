/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.PlanarDiscriminant
import Mathlib.Tactic

noncomputable section

open RootWinding Equiv

namespace PlanarDiscriminantTest

-- For the actual pair {-1,1}, changing the ordering reverses the root and not the discriminant.
private abbrev pair := moving 0 0

private lemma pair_root : (vandermondeUnit pair : ℂ) = 2 := by
  rw [vandermonde_value, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  simp [pair, moving_left, Fin.prod_Ioi_succ]
  change (moving 0 0).val (Fin.succ (0 : Fin 1)) + 1 = 2
  rw [moving_right]; norm_num

example : (discriminant (forget pair) : ℂ) = 4 := by
  rw [disc_forget, Units.val_pow_eq_pow_val, pair_root]; norm_num

private abbrev swap := Equiv.swap (0 : Fin 2) 1

example : ((rootHomeomorph (oriented (swap • pair))).snd : ℂ) = -2 := by
  change ((rootHomeomorph (oriented (swap • pair))).val.2 : ℂ) = _
  rw [show (rootHomeomorph (oriented (swap • pair))).val.2 = _ from
    congrArg Prod.snd (root_coordinates (swap • pair)), vandermonde_relabel]
  change (↑((Perm.sign swap : ℤˣ) : ℤ) : ℂ) * (vandermondeUnit pair : ℂ) = _
  rw [Perm.sign_swap (by decide), pair_root]; norm_num

-- Opposite half-twists have the same endpoint permutation but opposite signed windings.
example (k : ℕ) : (winding _ ((halfClass k)⁻¹)).toAdd = -1 ∧
    permutation _ ((halfClass k)⁻¹) = permutation _ (halfClass k) := by
  constructor
  · rw [map_inv]; change -(winding _ (halfClass k)).toAdd = _; rw [half_winding]
  · rw [map_inv, half_permutation]; exact Equiv.symm_swap ..

-- For three points the full rotation and the square of a pair half-twist are both pure.
-- Their distinct windings (6 versus 2) distinguish their loop classes.
example : fullTwist (moving 1 0) ≠ halfClass 1 ^ 2 := by
  intro e; have h := congrArg (fun g ↦ (winding (forget (moving 1 0)) g).toAdd) e
  change (winding _ (fullTwist _)).toAdd = (winding _ (halfClass 1 ^ 2)).toAdd at h
  rw [full_winding, (square_pure 1).2] at h; norm_num at h

-- Prescribe a particular transposition, not just the parity. Negative odd winding works;
-- even winding at that same transposition cannot occur.
example (u : Ordered 3) :
    (∃ g, permutation u g = Equiv.swap 0 2 ∧ (winding _ g).toAdd = -3) ∧
    ¬ (∃ g, permutation u g = Equiv.swap 0 2 ∧ (winding _ g).toAdd = 4) := by
  rw [joint_image 1, joint_image 1, Perm.sign_swap (by decide)]; decide

example : (∃ f : C(Base 1, ℂˣ), ∀ b, f b ^ 2 = discriminant b) ∧
    ¬ (∃ f : C(Base 2, ℂˣ), ∀ b, f b ^ 2 = discriminant b) := by
  rw [square_root_iff, square_root_iff]; decide

-- The orientation projection is a cover even in degrees zero and one. It has just one
-- orientation there; only for at least two points does it give both discriminant roots.
example {n : ℕ} : IsCoveringMap (orientationProjection (n := n)) := orientation_cover
example (a : Base 0) (b : Base 1) (c : Base 2) :
    Nat.card (orientationProjection ⁻¹' {a}) = 1 ∧ Nat.card (orientationProjection ⁻¹' {b}) = 1 ∧
    Nat.card (orientationProjection ⁻¹' {c}) = 2 :=
  ⟨orientation_card_of_subsingleton a, orientation_card_of_subsingleton b, orientation_card c⟩

end PlanarDiscriminantTest
