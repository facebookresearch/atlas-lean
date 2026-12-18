/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CuspOriginLocalMaximalIdealNonprincipal

open Polynomial MetaMathlibExt

example (k : Type*) [Field k] :
    let A := Algebra.adjoin k ({X ^ 2, X ^ 3} : Set k[X])
    ¬ (RingHom.ker ((evalRingHom (0 : k)).comp A.val.toRingHom)).IsPrincipal :=
  (cusp_origin_local_maximal_ideal_nonprincipal k).2.2.1
