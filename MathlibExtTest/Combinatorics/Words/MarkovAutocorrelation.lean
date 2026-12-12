/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Words.MarkovAutocorrelation
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Combinatorics.Words.MarkovAutocorrelation

open MathlibExt.Combinatorics.Words.PatternOccurrenceMoments

private def patFT : Fin 2 → Bool := ![false, true]
private def patFF : Fin 2 → Bool := ![false, false]
private def patFTF : Fin 3 → Bool := ![false, true, false]

private lemma overlapsFT : autocorrSet patFT = {2} := by decide
private lemma overlapsFF : autocorrSet patFF = {1, 2} := by decide
private lemma overlapsFTF : autocorrSet patFTF = {1, 3} := by decide

private noncomputable def transition : Bool → Bool → ℝ
  | false, false => 1 / 4
  | false, true => 3 / 4
  | true, false => 1 / 2
  | true, true => 1 / 2

-- With no proper overlap, only the full overlap contributes, even with zero transition weights.
example : markovAutocorrelation (fun _ _ => 0) patFT = 1 := by
  norm_num [markovAutocorrelation, overlapsFT, Polynomial.monomial_zero_left]

-- With fair independent bits, 00 has autocorrelation polynomial 1 + z/2.
example : (markovAutocorrelation (fun _ _ => 1 / 2) patFF).coeff 1 = 1 / 2 := by
  norm_num [markovAutocorrelation, overlapsFF, Finset.sum_insert,
    Polynomial.coeff_monomial_apply, Polynomial.coeff_one]

-- The shift by two must use both transitions, including the edge out of the overlap.
example : (markovAutocorrelation transition patFTF).coeff 2 = 3 / 8 := by
  rw [markovAutocorrelation, overlapsFTF]
  norm_num [Finset.sum_insert, Polynomial.coeff_monomial_apply, Polynomial.coeff_one,
    patFTF, transition, Fin.prod_univ_two]

-- A shift by two is allowed, but a shift by one is not.
example : (markovAutocorrelation transition patFTF).coeff 1 = 0 := by
  norm_num [markovAutocorrelation, overlapsFTF, Finset.sum_insert,
    Polynomial.coeff_monomial_apply, Polynomial.coeff_one]

private def pat0120 : Fin 4 → Fin 3 := ![0, 1, 2, 0]

private lemma overlaps0120 : autocorrSet pat0120 = {1, 4} := by decide

-- The only positive weights point around the cycle 0 → 1 → 2 → 0.
private noncomputable def rotate : Fin 3 → Fin 3 → ℝ := fun i j => if j = i + 1 then 1 else 0

-- The two orientations give different weights to the overlap of length one.
example : (markovAutocorrelation rotate pat0120).coeff 3 = 1 := by
  rw [markovAutocorrelation, overlaps0120]
  norm_num [Finset.sum_insert, Polynomial.coeff_monomial_apply, Polynomial.coeff_one,
    pat0120, rotate, Fin.prod_univ_three]

example : (markovAutocorrelation (fun i j => rotate j i) pat0120).coeff 3 = 0 := by
  rw [markovAutocorrelation, overlaps0120]
  norm_num [Finset.sum_insert, Polynomial.coeff_monomial_apply, Polynomial.coeff_one,
    pat0120, rotate, Fin.prod_univ_three]

end MathlibExtTest.Combinatorics.Words.MarkovAutocorrelation
