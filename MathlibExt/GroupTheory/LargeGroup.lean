/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Index

/-! # Large groups -/

@[expose] public section

namespace Group

/-- A group is **large** if some subgroup of finite index surjects onto a nonabelian free group.
It suffices to use `FreeGroup (Fin 2)`: a free group on at least two generators surjects onto
this group by keeping two chosen generators and sending all others to the identity.

Source: M. R. Bridson and H. Wilton, *The triviality problem for profinite completions*,
[arXiv:1401.2273v3](https://arxiv.org/abs/1401.2273v3), Section 1, p. 3. -/
def IsLarge (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* FreeGroup (Fin 2), Function.Surjective f

end Group
