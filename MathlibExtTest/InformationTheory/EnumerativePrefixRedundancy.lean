/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EnumerativePrefixRedundancy

open InformationTheory Finset MathlibExt.InformationTheory

-- Six-bit words need three header bits. Exactly two ones select one of fifteen words,
-- so four further bits suffice, whereas an all-zero word uses only the header.
example : ∃ c : Finset (Fin 6) → List Bool, IsPrefixFree c ∧
    (c ∅).length = 3 ∧ ∀ S, S.card = 2 → (c S).length = 7 := by
  obtain ⟨c,hf,len,empty,_⟩ := enumerative_prefix_redundancy 6
  refine ⟨c,hf,empty.trans (by decide),?_⟩
  intro S h
  rw [len,h];decide
