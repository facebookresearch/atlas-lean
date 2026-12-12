/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Combinatorics.PeriodicTilingConjecture`,
problem `annals_periodic_tiling_conjecture` (submitter David Ledvinka), whose statement is taken
from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
`AnnalsChallenge/AnnalsOfMathematics/2024-200-1-PeriodicTilingConjecture.lean`.
Licensed under the Apache License, Version 2.0 (the "License"); you may not use these
portions except in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
either express or implied. See the License for the specific language governing permissions
and limitations under the License. lean-eval ships no `NOTICE` file.

Modification notice (Apache License 2.0, Section 4). ATLAS placed the definitions in the present
namespace. They moved here from `WantedExt` with unchanged names, statements and docstrings when
the main results were proved.
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Definitions for the periodic tiling conjecture

Translational tilings of an abelian group and of Euclidean space, and their periodicity, as used
in R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*, Ann. of Math.
200 (2024), 301–363.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTilingConjectureWanted

set_option autoImplicit false

namespace PeriodicTilingConjecture

open Filter Bornology MeasureTheory

open scoped Pointwise

variable {G : Type*} [AddCommGroup G]

/-- **Tiling of an abelian group by translates.** Let $G$ be an abelian group and let
$F, A \subseteq G$. Then $F$ tiles $G$ with tiling set $A$ if the map $A \times F \to G$,
$(a, f) \mapsto a + f$, is a bijection; equivalently, every element of $G$ lies in $a + F$ for
exactly one $a \in A$. -/
abbrev IsTiling (F A : Set G) : Prop := AddSubgroup.IsComplement A F

/-- **Periodic tiling set.** A subset $A$ of an abelian group $G$ is periodic if there exist a
subgroup $H$ of $G$ of finite index and a finite set $S \subseteq G$ such that $A = S + H$, that
is, $A$ is the union of finitely many cosets of $H$. -/
def IsPeriodicTilingSet (A : Set G) : Prop :=
  ∃ H : AddSubgroup G, H.FiniteIndex ∧ ∃ s : Finset G, A = s + H

/-- **Aperiodic tiling equation.** Let $G$ be an abelian group. A set $F \subseteq G$ forms an
aperiodic tiling equation if $F$ tiles $G$ with some tiling set $A \subseteq G$, and no tiling
set $A \subseteq G$ with which $F$ tiles $G$ is periodic. -/
structure IsAperiodicTilingEquation (F : Set G) where
  solvable : ∃ A, IsTiling F A
  aperiodic : ∀ A, IsTiling F A → ¬ IsPeriodicTilingSet A

variable {d : ℕ}

/-- **Continuous tiling of Euclidean space.** For $d \in \mathbb{N}$, a set
$\sigma \subseteq \mathbb{R}^d$ continuously tiles $\mathbb{R}^d$ with tiling set
$\Lambda \subseteq \mathbb{R}^d$ if for almost every $x \in \mathbb{R}^d$ (with respect to
Lebesgue measure) there is exactly one $v \in \Lambda$ with $x \in v + \sigma$. -/
def IsContinuousTiling (σ Λ : Set (Fin d → ℝ)) : Prop := ∀ᵐ x, ∃! v ∈ Λ, x ∈ (v +ᵥ σ)

/-- **Periodic continuous tiling set.** For $d \in \mathbb{N}$, a set
$\Lambda \subseteq \mathbb{R}^d$ is periodic if there exist a lattice $L \subseteq \mathbb{R}^d$,
that is, a discrete additive subgroup that spans $\mathbb{R}^d$ over $\mathbb{R}$, and a finite
set $S \subseteq \mathbb{R}^d$ such that $\Lambda = S + L$, so that $\Lambda$ is the union of
finitely many cosets of $L$. -/
def IsPeriodicContinuousTilingSet (Λ : Set (Fin d → ℝ)) : Prop :=
    ∃ (L : Submodule ℤ (Fin d → ℝ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ∃ s : Finset (Fin d → ℝ), Λ = s + L

/-- **Aperiodic continuous tiling equation.** For $d \in \mathbb{N}$, a set
$\sigma \subseteq \mathbb{R}^d$ forms an aperiodic continuous tiling equation if $\sigma$
continuously tiles $\mathbb{R}^d$ with some tiling set $\Lambda \subseteq \mathbb{R}^d$, and no
tiling set $\Lambda$ with which $\sigma$ continuously tiles $\mathbb{R}^d$ is periodic. -/
structure IsAperiodicContinuousTilingEquation (σ : Set (Fin d → ℝ)) where
  solvable : ∃ Λ, IsContinuousTiling σ Λ
  aperiodic : ∀ Λ, IsContinuousTiling σ Λ → ¬ IsPeriodicContinuousTilingSet Λ

end PeriodicTilingConjecture

end MathlibExt.Combinatorics.PeriodicTilingConjectureWanted
