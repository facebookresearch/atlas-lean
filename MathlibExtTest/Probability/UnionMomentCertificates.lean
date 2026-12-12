/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnionMomentCertificates
import Mathlib.Tactic

/-! # Tables with identical overlap moments but different covered masses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §2.3.3, pp. 29–30, considers clause occurrences. These finite weighted tables and their sharp certificates are calculated here. -/

open MathlibExt.Probability.UnionMomentCertificates Finset
namespace UnionMomentCertificatesTest

-- Points indexed by the number of clauses they satisfy. Both tables have total weight 4,
-- singleton moment 6 and ordered-pair moment 6. The union has weight 3 in the extremizer,
-- whereas all four units are covered in the other table.
example : let z := fun i : Fin 4 ↦ i.val
    let u : Fin 4 → ℝ := ![1,0,3,0]
    let w : Fin 4 → ℝ := ![0,3,0,1]
    moments u z = (6,6) ∧ moments w z = (6,6) ∧ covered u z = 3 ∧ covered w z = 4 := by
  norm_num [moments,covered,Fin.sum_univ_succ]

-- In this family, two sites share two events and the final site has all three.
-- The one-step Bonferroni correction gives only 2; the k=2 bound is 3 and is attained.
private def events : Fin 3 → Finset (Fin 3) := ![∅,{0,1},univ]
private def hits (i : Fin 3) : ℕ := (events i).card
private noncomputable def mass : Fin 3 → ℝ := ![1,2,1]

example : moments mass hits = (7,10) ∧ covered mass hits = 3 := by
  have hn : (univ : Finset (Fin 3)) ≠ ∅ := by decide
  norm_num [moments,covered,hits,mass,events,Fin.sum_univ_succ,hn]

example {Y : Type} [Fintype Y] (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (z : Y → ℕ)
    (h : moments w z = (7,10)) : 3 ≤ covered w z := by
  have H := certificate w hw z 2
  rw [h] at H; norm_num at H; linarith

end UnionMomentCertificatesTest
