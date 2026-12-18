/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.ArtinSchreierRootTranslates

open Polynomial IntermediateField

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- In characteristic `2`, if `α` is a root of `X ^ 2 - X - a`, so is `α + 1`. -/
example {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP K 2] (a : K) {α : L}
    (hα : α ^ 2 - α - algebraMap K L a = 0) :
    (α + 1) ^ 2 - (α + 1) - algebraMap K L a = 0 :=
  ((artinSchreier_roots_and_isSplittingField 2 a hα).1 (α + 1)).mpr ⟨1, one_mem _, rfl⟩

/-- Adjoining one root gives a splitting field. -/
example {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) {α : L} (hα : α ^ p - α - algebraMap K L a = 0) :
    IsSplittingField K K⟮α⟯ (X ^ p - X - C a) :=
  (artinSchreier_roots_and_isSplittingField p a hα).2.2
