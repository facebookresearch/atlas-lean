/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.QueryComplexity.IndependentBlockCertificateCost
public meta import CSLibExt.Computability.QueryComplexity.IndependentBlockCertificateCost

open BlockCert Cslib Cslib.QueryComplexity
private def inner (i : Fin 2) : BooleanFunction 1 := fun b => if i=0 then true else b 0
private def x (_ : Fin 2) : BitString 1 := fun _ => false
example : 0 ∈ fixed inner x (fun _ => ∅) := by decide
example : 1 ∉ fixed inner x (fun _ => ∅) := by decide
private def outer : BooleanFunction 2 := fun b => b 0 && b 1
example : Forces outer inner x (fun i => if i=1 then {0} else ∅) := by
  rw [(composition outer inner x).1]; decide
example : ¬Forces outer inner x (fun _ => ∅) := by
  rw [(composition outer inner x).1]; decide
