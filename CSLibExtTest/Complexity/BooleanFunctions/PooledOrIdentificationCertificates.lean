/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PooledOrIdentificationCertificates
public meta import CSLibExt.Complexity.BooleanFunctions.PooledOrIdentificationCertificates

open PoolCert
private def pools (j : Fin 3) : Finset Bool := if j=0 then {false} else {true}
example : Cert pools {true} {0,1} := by
  apply ((factor pools {true}).1 _).2; constructor
  · intro x no; cases x <;> simp_all [pools]
  · intro x yes; have e : x=true := Finset.mem_singleton.mp yes; subst x
    exact ⟨1,by decide,by decide⟩

example : Cert pools {true} {0,2} := by
  apply ((factor pools {true}).1 _).2; constructor
  · intro x no; cases x <;> simp_all [pools]
  · intro x yes; obtain rfl := Finset.mem_singleton.mp yes; exact ⟨2,by decide,by decide⟩
