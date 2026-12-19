/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.StabilizerOfTheNonprincipalMinusFiveCusp

open Matrix MetaMathlibExt

example (J : Ideal (Zsqrtd (-5))) (a b : Zsqrtd (-5)) :
    let s : Zsqrtd (-5) := ⟨0, 1⟩
    let N : Matrix (Fin 2) (Fin 2) (Zsqrtd (-5)) := !![-1 - s, 2; 2 - s, 1 + s]
    let U (c : Zsqrtd (-5)) := 1 + c • N
    (∀ i j, Ideal.Quotient.mk J (U a i j) = Ideal.Quotient.mk J (U b i j)) ↔
      Ideal.Quotient.mk J a = Ideal.Quotient.mk J b :=
  nonprincipal_minus_five_cusp_stabilizer.2.2 J a b
