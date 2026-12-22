/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OneHitTripleBlindDensity
import Mathlib.Tactic

open InformationTheory

-- On the same seven names as the hidden-pair example, dropping the budget to three
-- makes the inclusion count of the designated pair recoverable from the audits.
example {J : Type} [Fintype J] (E F : J → Fin 7 → Bool) :
    let b := fun x : Bool => if x then (1:ℤ) else 0
    let one := fun x y z : Bool => if b x+b y+b z=1 then (1:ℤ) else 0
    (∀ t,(∑ i,b (E t i))=3 ∧ (∑ i,b (F t i))=3) → (∀ i,(∑ t,b (E t i))=∑ t,b (F t i)) →
    (∀ i j l, i≠j → i≠l → j≠l → (∑ t,one (E t i) (E t j) (E t l))=
      ∑ t,one (F t i) (F t j) (F t l)) → (∑ t,b (E t 0)*b (E t 2))=∑ t,b (F t 0)*b (F t 2) := by
  dsimp only; intro rows names triples
  rcases (one_hit_triple_blind_density E F 3).1 rows names triples 0 2 (by decide) with eq|eq
  · norm_num at eq
  · exact eq
