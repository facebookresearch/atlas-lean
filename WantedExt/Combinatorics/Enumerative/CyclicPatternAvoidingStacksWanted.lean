/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ConsecutiveCyclicStackCount
public import MathlibExt.Combinatorics.Enumerative.CyclicSortingMachine123Iterates
public import MathlibExt.Combinatorics.Enumerative.CyclicSortingMachineSuperimpose
public import MathlibExt.Combinatorics.Enumerative.CyclicPatternAvoidingStacksCyclicSortingMachine321IdentityOrbitPeriod

/-!
# Cyclic-pattern-avoiding stacks

This module re-exports the proved theorem
`MetaMathlibExt.cyclicSortingMachine_321_identity_orbit_period`,
along with its other imports `MathlibExt.Combinatorics.Enumerative.ConsecutiveCyclicStackCount`,
`MathlibExt.Combinatorics.Enumerative.CyclicSortingMachine123Iterates`, and
`MathlibExt.Combinatorics.Enumerative.CyclicSortingMachineSuperimpose`. The statement comes from
Alex Zhan and Stella Bie, *Cyclic-Pattern-Avoiding Stacks*, INTEGERS 26 (2026),
Article A15.

Permutations of `[n]` are lists `π` with `π ~ [1, …, n]` (`List.range' 1 n`, which is also the
identity `id_n`). A stack is a list whose head is its top. A restricted stack-sorting map
(Berlow's `s_T`) reads the input from left to right; before pushing the next entry `x` it pops the
minimum number of entries from the top so that the stack with `x` on top, read from top to
bottom, is not "bad"; popped entries go to the output in order of removal, and at the end the
stack is emptied from top to bottom onto the output. West's map `s` forbids the pattern `21`, the
cyclic map `s_[σ]` forbids every rotation of `σ` as a pattern, and the consecutive cyclic map
`s^[σ]` forbids every rotation of `σ` as a consecutive pattern. `SC_[σ] = s ∘ s_[σ]`.
-/
