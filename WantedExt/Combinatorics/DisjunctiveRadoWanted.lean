/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Bounds.Defs
public import MathlibExt.Combinatorics.DisjunctiveRado
public import MathlibExt.Combinatorics.DisjunctiveRadoMultiples
public import MathlibExt.Combinatorics.DisjunctiveRadoNegative
public import MathlibExt.Combinatorics.DisjunctiveRadoPair
public import MathlibExt.Combinatorics.DisjunctiveRadoParity
public import MathlibExt.Combinatorics.DisjunctiveRadoSingleton

/-!
# Two-color disjunctive Rado numbers

Statements from Srashti Dwivedi and Amitabha Tripathi, "On the Two-Color Disjunctive Rado
Number for the Equations `∑_{i=1}^{m-2} x_i + a x_{m-1} - x_m = c_j`, `j = 1, 2`",
*INTEGERS* 25 (2025), Article A108. All of them are now proved, in the modules this file imports.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.DisjunctiveRadoWanted

end MathlibExt.Combinatorics.DisjunctiveRadoWanted
