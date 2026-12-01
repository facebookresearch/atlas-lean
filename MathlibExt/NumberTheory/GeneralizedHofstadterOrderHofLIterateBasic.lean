/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder

/-!
# Basic properties of the iterates of the Hofstadter image length

This module re-exports `hofL_iterate_basic` from `GeneralizedHofstadterOrder`. The theorem
gives the substitution-length identity, successor formula, initial values, recurrence, and
strict growth properties of the iterates of `hofL`.

Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3
(arXiv:2410.00529; TeX source read for the definitions), Proposition 2.3.
-/
