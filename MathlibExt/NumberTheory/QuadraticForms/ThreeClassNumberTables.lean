/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber

/-!
# Compute the reduced forms of discriminants −20, −56 and −260

## References

* F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §4.2, Lemmas 4.2–4.4 and the worked examples, pp. 60–62.
-/

namespace MetaMathlibExt

/-- **Three tables of reduced forms.** The primitive positive class numbers at discriminants
$-20,-56,-260$ are respectively $2,4,8$. The displayed triples are the complete reduced
representatives, including both signs of an interior nonzero middle coefficient.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf), Bilkent, 10 May 2006, §4.2, Lemmas 4.2–4.4 and the worked examples, pp. 60–62. The table for $-56$ is derived here by the same bounded enumeration. -/
public theorem reducedForms_neg20_neg56_neg260 :
    reducedFormsOfDiscriminant (-20) = {(1, 0, 5), (2, 2, 3)} ∧
    reducedFormsOfDiscriminant (-56) = {(1, 0, 14), (2, 0, 7), (3, 2, 5), (3, -2, 5)} ∧
    reducedFormsOfDiscriminant (-260) = {(1, 0, 65), (2, 2, 33), (3, 2, 22), (3, -2, 22),
      (5, 0, 13), (6, 2, 11), (6, -2, 11), (9, 8, 9)} ∧
    gaussClassNumber (-20) = 2 ∧ gaussClassNumber (-56) = 4 ∧ gaussClassNumber (-260) = 8 := by
  decide +kernel

end MetaMathlibExt
