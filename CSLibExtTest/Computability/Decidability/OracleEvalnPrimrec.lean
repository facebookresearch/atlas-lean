/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.OracleEvalnPrimrec

open Cslib.Decidability Cslib.OracleEvalnPrimrecWanted

-- A query can fail: the total numerical function still returns a coded option.
example : Primrec fun z : (ℕ × OracleCode) × ℕ =>
    oracleEvaln (fun _ => none) z.1.1 z.1.2 z.2 :=
  oracleEvaln_primrec (Primrec.const none)
