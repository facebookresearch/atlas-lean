/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Stream.Defs
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section

namespace MathlibExt.GroupTheory.BrinThompsonGroupWanted

/-- Infinite binary sequences, with the product topology of the discrete topology on `Bool`. -/
abbrev CantorSpace : Type := ℕ → Bool

/-- The product of `n` copies of Cantor space, with its product topology. -/
abbrev CantorPower (n : ℕ) : Type := Fin n → CantorSpace

/-- The cylinder consisting of all infinite binary sequences with finite prefix `α`. -/
def dyadicCylinder (α : List Bool) : Set CantorSpace :=
  Set.range (Stream'.appendStream' α)

/-- A dyadic box, specified by one finite binary prefix in each coordinate. -/
def dyadicBox (n : ℕ) (α : Fin n → List Bool) : Set (CantorPower n) :=
  {x | ∀ i, x i ∈ dyadicCylinder (α i)}

/-- A homeomorphism admitting a finite disjoint covering partition into dyadic boxes, on each
of which it replaces coordinate prefixes while preserving every infinite tail. -/
def IsPiecewisePrefixReplacement (n : ℕ) (f : CantorPower n ≃ₜ CantorPower n) : Prop :=
  ∃ (m : ℕ) (α β : Fin m → Fin n → List Bool),
    (∀ x : CantorPower n, ∃ j : Fin m, x ∈ dyadicBox n (α j)) ∧
    (∀ j k : Fin m, j ≠ k → Disjoint (dyadicBox n (α j)) (dyadicBox n (α k))) ∧
    ∀ (j : Fin m) (ψ : CantorPower n),
      f (fun i => Stream'.appendStream' (α j i) (ψ i)) =
        fun i => Stream'.appendStream' (β j i) (ψ i)

/-- **The Brin–Thompson group `nV`.** For each `n ≥ 1`, request the subgroup of homeomorphisms
of `C^n` consisting exactly of finite piecewise coordinate-prefix replacements. The subgroup
inherits composition and inverse from `Homeomorph`. Source and target prefixes may have
unequal lengths. Under the identification of `C^1` with `C`, the case `n = 1` is Thompson's
standard Cantor-space prefix-replacement group `V`.

Sources: M. G. Brin, "Higher dimensional Thompson groups", Geometriae Dedicata 108 (2004),
163–192, arXiv:math/0406046v1, Sections 2 and 4.1, https://doi.org/10.1007/s10711-004-8122-9;
J. Belk and C. Bleak, "Some undecidability results for asynchronous transducers and the
Brin–Thompson group 2V", Transactions of the American Mathematical Society 369 (2017),
3157–3172, arXiv:1405.0982v1, Section 3, https://doi.org/10.1090/tran/6963. -/
def_wanted brinThompsonGroup (n : ℕ) (_hn : 1 ≤ n) :
    {G : Subgroup (CantorPower n ≃ₜ CantorPower n) //
      ∀ f : CantorPower n ≃ₜ CantorPower n, f ∈ G ↔ IsPiecewisePrefixReplacement n f}

end MathlibExt.GroupTheory.BrinThompsonGroupWanted
