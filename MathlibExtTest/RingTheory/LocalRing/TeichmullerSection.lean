/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.TeichmullerSection

@[expose] public section

open IsLocalRing

universe u

-- `@exactSource` consumer: the theorem with its original binders.
example (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (p : ℕ) (hp : 0 < p)
    [CharP (ResidueField O) p] [PerfectRing (ResidueField O) p] :
    ∃! s : ResidueField O → O,
      (∀ a b, s (a * b) = s a * s b) ∧ ∀ a, residue O (s a) = a :=
  IsDiscreteValuationRing.existsUnique_multiplicative_section_residue O p hp

-- Higher-universe consumer: the same statement over `Type u`, with the prime given as a `Fact`.
example (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (p : ℕ) [hp : Fact p.Prime]
    [CharP (ResidueField O) p] [PerfectRing (ResidueField O) p] :
    ∃! s : ResidueField O → O,
      (∀ a b, s (a * b) = s a * s b) ∧ ∀ a, residue O (s a) = a :=
  IsDiscreteValuationRing.existsUnique_multiplicative_section_residue O p hp.out.pos

-- Uniqueness in use: two multiplicative sections of the reduction map agree.
example (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (p : ℕ) (hp : 0 < p)
    [CharP (ResidueField O) p] [PerfectRing (ResidueField O) p]
    (s t : ResidueField O → O)
    (hs : (∀ a b, s (a * b) = s a * s b) ∧ ∀ a, residue O (s a) = a)
    (ht : (∀ a b, t (a * b) = t a * t b) ∧ ∀ a, residue O (t a) = a) :
    s = t :=
  (IsDiscreteValuationRing.existsUnique_multiplicative_section_residue O p hp).unique hs ht
