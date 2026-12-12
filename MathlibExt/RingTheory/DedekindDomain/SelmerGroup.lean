/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic

import MathlibExt.RingTheory.DedekindDomain.SelmerGroupFinite

/-!
# Finiteness of Selmer groups over number fields

For every finite set `S` of height-one primes of the ring of integers and
every `0 < n`, the `S`-Selmer group is finite, by the general Dedekind-domain
finiteness result.
-/

@[expose] public section

namespace MathlibExt.RingTheory.DedekindDomain.SelmerGroup

open scoped nonZeroDivisors NumberField

/-- Finiteness of finite-set Selmer groups over a number field: for every
finite set `S` of height-one primes of the ring of integers and every
`0 < n`, the `S`-Selmer group `selmerGroup S n` is finite. -/
theorem finite_selmerGroup
    {F : Type*} [Field F] [NumberField F]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (n : ℕ) (hn : 0 < n) :
    Finite (@IsDedekindDomain.selmerGroup (𝓞 F) _ _ F _ _ _ S n) := by
  haveI : Fact (0 < n) := ⟨hn⟩
  haveI : Fintype S := hS.fintype
  haveI : Finite S := Finite.of_fintype _
  exact
    IsDedekindDomain.selmerGroup.finite_of_finite_classGroup_of_fg_units

end MathlibExt.RingTheory.DedekindDomain.SelmerGroup
