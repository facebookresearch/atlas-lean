/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.LambdaIntegralHecke

open MetaMathlibExt.DeligneSerre67

/-- The recurrences at `2` and `3` commute on any sequence. -/
example (e e' : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    heckeSeq 2 e (heckeSeq 3 e' c) n = heckeSeq 3 e' (heckeSeq 2 e c) n :=
  heckeSeq_comm (by norm_num) (by norm_num) (by norm_num) e e' c n
