/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Definitions/Def_NumberField_LevelArithmeticModP.lean`,
`Theorems/Thm_NumberField_LevelArith_nonempty_repTorsionP_iso_repModP.lean`,
`Theorems/Thm_Representation_nonempty_equiv_torsionBy_quotient_of_coprime.lean`,
`P2M/Sol/S_NumberField_LevelArith_nonempty_repTorsionP_iso_repModP.lean`
and
`P2M/Sol/S_Representation_nonempty_equiv_torsionBy_quotient_of_coprime.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

-- Author: @toskua (module extraction; existing definitions and upstream attribution retained)
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RepresentationTheory.Basic

/-!
# Residue-ring scalar reconstruction for representations

Let k be a commutative ring in universe u, G a group in universe v, and M an additive
commutative group in universe w carrying both k-module and ZMod p-module structures.
Each action endomorphism of a k-linear G-representation is additive, hence ZMod p-linear
for the given residue-ring module structure. `Rep.toZMod` retains the carrier and every
action value. Every p is allowed, including p=0, where ZMod 0 is the integer ring.

These existing definitions are extracted from
`MathlibExt.RepresentationTheory.TorsionModP` without changing their terms or names.
The torsion and quotient constructions and integral restriction share this small module.
-/

@[expose] public section

universe u v w

namespace Rep

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- Let k be a commutative ring in u, G a group in v, and M an additive commutative group in w
carrying k-module and ZMod p-module structures. A k-linear G-representation σ gives a
ZMod p-linear G-representation on the same carrier with the same action endomorphisms.
Every p is allowed, including zero. This uses the supplied residue-ring module structure. -/
def toZMod (p : ℕ) {M : Type w} [AddCommGroup M] [Module (ZMod p) M] {inst : Module k M} (σ :
  Representation k G M) :
    Representation (ZMod p) G M where
  toFun g := (σ g).toAddMonoidHom.toZModLinearMap p
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

/-- For a commutative ring k in u, a group G in v, and an additive commutative group M in w
with k-module and ZMod p-module structures, scalar reconstruction of a k-linear action σ
keeps every value: the reconstructed action at g∈G sends m∈M to σ(g)(m), for every p. -/
@[simp] theorem toZMod_apply (p : ℕ) {M : Type w} [AddCommGroup M] [Module (ZMod p) M] {inst :
  Module k M}
    (σ : Representation k G M) (g : G) (m : M) : toZMod p σ g m = σ g m := rfl

end Rep
