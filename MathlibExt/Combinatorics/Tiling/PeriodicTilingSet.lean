/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A counterexample to the periodic tiling conjecture

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Combinatorics.PeriodicTilingConjecture` —
annals_periodic_tiling_conjecture (manifest
`manifests/problems/annals_periodic_tiling_conjecture.toml`, rev 1, submitter David Ledvinka,
status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Combinatorics.PeriodicTilingConjectureWanted`
namespace. Mathematical
statements are unchanged. Source: R. Greenfeld and T. Tao, `A counterexample to the periodic tiling conjecture`, Annals of Math, 200 (1) 2024. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2024-200-1-PeriodicTilingConjecture.lean
-/

/-
In this file, the definition `IsPeriodicTilingSet` is the code taken under the notice above,
unchanged; the theorem `isPeriodicTilingSet_iff_exists_forall_vadd_eq` is original.
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel

/-!
# Periodic sets in an abelian group

A subset of an abelian group is periodic when it is the union of finitely many cosets of one
subgroup of finite index.

## Main definitions

* `IsPeriodicTilingSet A`: the set `A` is `s + H` for a finite set `s` and a subgroup `H` of
  finite index.

## Main statements

* `isPeriodicTilingSet_iff_exists_forall_vadd_eq`: a set is periodic exactly when a subgroup of
  finite index leaves it invariant under translation.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTilingConjectureWanted

set_option autoImplicit false

namespace PeriodicTilingConjecture

open scoped Pointwise

variable {G : Type*} [AddCommGroup G]

/-- **Periodic tiling set.** A subset $A$ of an abelian group $G$ is periodic if there exist a
subgroup $H$ of $G$ of finite index and a finite set $S \subseteq G$ such that $A = S + H$, that
is, $A$ is the union of finitely many cosets of $H$. -/
def IsPeriodicTilingSet (A : Set G) : Prop :=
  ∃ H : AddSubgroup G, H.FiniteIndex ∧ ∃ s : Finset G, A = s + H

-- A set is periodic exactly when a subgroup of finite index leaves it invariant under
-- translation: a union of finitely many cosets of `H` is `H`-invariant, and an `H`-invariant set
-- is the union of the cosets of `H` it meets, of which there are finitely many.
theorem isPeriodicTilingSet_iff_exists_forall_vadd_eq {A : Set G} :
    IsPeriodicTilingSet A ↔ ∃ H : AddSubgroup G, H.FiniteIndex ∧ ∀ h ∈ H, h +ᵥ A = A := by
  constructor
  · rintro ⟨H, hH, s, rfl⟩
    refine ⟨H, hH, fun h hh => ?_⟩
    ext x
    simp only [Set.mem_vadd_set, Set.mem_add, vadd_eq_add, SetLike.mem_coe]
    constructor
    · rintro ⟨y, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, h + b, H.add_mem hh hb, by abel⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a + (-h + b), ⟨a, ha, -h + b, H.add_mem (H.neg_mem hh) hb, rfl⟩, by abel⟩
  · rintro ⟨H, hH, hA⟩
    classical
    have hfin : ((QuotientAddGroup.mk : G → G ⧸ H) '' A).Finite := Set.toFinite _
    refine ⟨H, hH, hfin.toFinset.image (Function.invFunOn QuotientAddGroup.mk A), ?_⟩
    ext x
    simp only [Set.mem_add, Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image,
      SetLike.mem_coe]
    constructor
    · intro hx
      have hc : ∃ a ∈ A, (a : G ⧸ H) = x := ⟨x, hx, rfl⟩
      refine ⟨Function.invFunOn QuotientAddGroup.mk A (x : G ⧸ H), ⟨x, ⟨x, hx, rfl⟩, rfl⟩,
        -Function.invFunOn QuotientAddGroup.mk A (x : G ⧸ H) + x, ?_, by abel⟩
      exact QuotientAddGroup.eq.mp (Function.invFunOn_eq hc)
    · rintro ⟨a, ⟨c, ⟨y, hy, rfl⟩, rfl⟩, b, hb, rfl⟩
      have hmem : Function.invFunOn QuotientAddGroup.mk A (y : G ⧸ H) ∈ A :=
        Function.invFunOn_mem ⟨y, hy, rfl⟩
      have hb' : b +ᵥ Function.invFunOn QuotientAddGroup.mk A (y : G ⧸ H) ∈ b +ᵥ A :=
        Set.vadd_mem_vadd_set hmem
      rw [hA b hb, vadd_eq_add, add_comm] at hb'
      exact hb'

end PeriodicTilingConjecture

end MathlibExt.Combinatorics.PeriodicTilingConjectureWanted
