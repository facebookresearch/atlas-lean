/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofCountEqWitnesses

/-!
# Tests for explicit witnesses of unordered Hofstadter letter counts

These examples exercise both strict count inequalities for the interior instance `i = 4`,
`k = 6`.

Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Proposition 27 (`jis-2026-26.3.3-prop-27`).
-/

namespace MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofCountEqWitnesses

open MetaMathlibExt

example : hofCount 6 (· = 4) (4 + (hofL 6)^[14] 1) <
    hofCount 7 (· = 4) (4 + (hofL 6)^[14] 1) :=
  (hofCount_eq_witnesses (i := 4) (k := 6) (by decide) (by decide)).1

example : hofCount 7 (· = 4) (4 + (hofL 7)^[10] 1) <
    hofCount 6 (· = 4) (4 + (hofL 7)^[10] 1) :=
  (hofCount_eq_witnesses (i := 4) (k := 6) (by decide) (by decide)).2

end MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofCountEqWitnesses
