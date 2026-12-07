/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kourovka Notebook 21, Problem 117(a): simple group of non-uniform exponential growth
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka21Problem117aWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-21.117`), CC BY 4.0, part (a). -/

/-- Word ball of radius `n` in the symmetric closure of `S`; see
[KOU-21.117]. -/
def wordBall (G : Type*) [Group G] (S : Set G) (n : ℕ) : Set G :=
  { g | ∃ l : List G, l.length ≤ n ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = g }

/-- Growth function counting the word ball; see [KOU-21.117]. -/
noncomputable def growthFun (G : Type*) [Group G] (S : Set G) (n : ℕ) : ℕ :=
  Set.ncard (wordBall G S n)

/-- Finite generating set of a group; see [KOU-21.117]. -/
def IsFiniteGeneratingSet (G : Type*) [Group G] (S : Set G) : Prop :=
  Set.Finite S ∧ Subgroup.closure S = ⊤

/-- Exponential growth: some finite generating set admits an exponential
lower bound frequently along the growth function; see [KOU-21.117]. -/
def HasExponentialGrowth (G : Type*) [Group G] : Prop :=
  ∃ S : Set G, IsFiniteGeneratingSet G S ∧ ∃ c : ℝ, 1 < c ∧
    ∃ᶠ n in Filter.atTop, c ^ n ≤ (growthFun G S n : ℝ)

/-- Uniformly exponential growth: one exponential base works frequently for
every finite generating set; see [KOU-21.117]. -/
def HasUniformlyExponentialGrowth (G : Type*) [Group G] : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ S : Set G, IsFiniteGeneratingSet G S →
    ∃ᶠ n in Filter.atTop, c ^ n ≤ (growthFun G S n : ℝ)

/-- Part (a) of [KOU-21.117]: existence of a finitely generated simple group
of exponential growth that is not of uniformly exponential growth. -/
def conjecture : Prop :=
  ∃ (G : Type) (hG : Group G),
    @Group.FG G hG ∧ @IsSimpleGroup G hG ∧
      @HasExponentialGrowth G hG ∧ ¬ @HasUniformlyExponentialGrowth G hG

-- Carried source audit `KOU-21.117` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Kourovka Notebook v49 (20 Oct 2026) marks 21.117 solved: 'Yes, Thompson's group V
provides an affirmative answer to both questions (Sauer-Schesler 2026)'. Sauer-Schesler (v2, 14
Sep 2026): V is the first simple group of non-uniform exponential growth. V is finitely
generated (finitely presented) and simple. The Lean predicates (exponential growth for some
finite generating set; not uniform means for every c > 1 some generating set has growth rate <=
c) are the standard notions. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: R. Sauer, E. Schesler, Non-uniform exponential
growth and the decay of growth rates in growing dimensions, arXiv:2605.30163v2 (14 Sep 2026),
Theorem A, https://arxiv.org/abs/2605.30163; E. I. Khukhro, V. D. Mazurov (eds.), The Kourovka
Notebook, arXiv:1401.0300v49 (20 Oct 2026), Problem 21.117, https://arxiv.org/abs/1401.0300v49.
Moved from `OpenConjectures/GroupTheory/Kourovka21Problem117a`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.Kourovka21Problem117aWanted
