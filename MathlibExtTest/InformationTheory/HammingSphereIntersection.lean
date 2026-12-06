/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HammingSphereIntersection

open Finset

-- In a binary alphabet there is no letter distinct from both centers at their mismatch.
example : (univ.filter fun b : Fin 1 → Bool =>
    hammingDist (fun _ => false) b = 1 ∧ hammingDist (fun _ => true) b = 1).card = 0 := by
  rw [Hamming.card_sphere_intersection]
  decide

-- The first radius may be larger than the second.
example : (univ.filter fun b : Fin 3 → Bool =>
    hammingDist (fun _ => false) b = 2 ∧ hammingDist (fun i => i == 0) b = 1).card = 2 := by
  rw [Hamming.card_sphere_intersection]
  decide

-- Both nontrivial letter-choice factors contribute at these radii: 2 · 2 · 3 = 12.
example : (univ.filter fun b : Fin 3 → Fin 4 =>
    hammingDist (fun _ => 0) b = 2 ∧ hammingDist (fun i => if i = 0 then 0 else 1) b = 3).card =
    12 := by
  rw [Hamming.card_sphere_intersection]
  decide

-- The empty word is the unique word at distance zero from both centers.
example : (univ.filter fun b : Fin 0 → Bool =>
    hammingDist (fun _ => false) b = 0 ∧ hammingDist (fun _ => true) b = 0).card = 1 := by
  rw [Hamming.card_sphere_intersection]
  decide

-- An out-of-range radius gives an empty intersection.
example : (univ.filter fun b : Fin 0 → Bool =>
    hammingDist (fun _ => false) b = 0 ∧ hammingDist (fun _ => true) b = 1).card = 0 := by
  rw [Hamming.card_sphere_intersection]
  decide
