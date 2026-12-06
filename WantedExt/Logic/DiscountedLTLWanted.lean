/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.LTL.Syntax
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.UnitInterval

@[expose] public section

namespace Cslib.LTL.DiscountedLTLWanted

open Filter

universe u

noncomputable local instance : CompleteLattice unitInterval := Set.Icc.completeLattice

/-- A strictly decreasing sequence of weights in `[0,1]` converging to zero. -/
structure Discount where
  weight : ℕ → unitInterval
  decreasing : StrictAnti weight
  tendsto_zero : Tendsto (fun i => (weight i : ℝ)) atTop (nhds 0)

/-- Discounted LTL with averaging, over atoms `AP` and a fixed set `D` of discounts. -/
inductive Formula (AP : Type u) (D : Set Discount) : Type u where
  | top : Formula AP D
  | atom : AP → Formula AP D
  | neg : Formula AP D → Formula AP D
  | disj : Formula AP D → Formula AP D → Formula AP D
  | next : Formula AP D → Formula AP D
  | until : Formula AP D → Formula AP D → Formula AP D
  | discountUntil : D → Formula AP D → Formula AP D → Formula AP D
  | avg : Formula AP D → Formula AP D → Formula AP D

/-- The original discounted logic excludes averaging at every depth. -/
def Formula.WithoutAverage {AP : Type u} {D : Set Discount} : Formula AP D → Prop
  | .top | .atom _ => True
  | .neg φ | .next φ => WithoutAverage φ
  | .disj φ ψ | .until φ ψ | .discountUntil _ φ ψ =>
      WithoutAverage φ ∧ WithoutAverage ψ
  | .avg _ _ => False

/-- Embed the prerequisite LTL syntax, expressing conjunction by De Morgan's law. -/
def Formula.ofLTL {AP : Type u} {D : Set Discount} : Cslib.LTL.Formula AP → Formula AP D
  | .top => .top
  | .atom p => .atom p
  | .not φ => .neg (ofLTL φ)
  | .and φ ψ => .neg (.disj (.neg (ofLTL φ)) (.neg (ofLTL ψ)))
  | .next φ => .next (ofLTL φ)
  | .until φ ψ => .until (ofLTL φ) (ofLTL ψ)

/-- The suffix of an infinite computation starting at position `i`. -/
def suffix {AP : Type u} (π : ℕ → Set AP) (i : ℕ) : ℕ → Set AP :=
  fun j => π (i + j)

/-- Minimum over strictly earlier delays; the empty prefix has value one. -/
noncomputable def prefixMin (f : ℕ → unitInterval) (i : ℕ) : unitInterval :=
  ⨅ j : Fin i, f j

/-- The minimum of the empty prefix is the top of the unit interval. -/
theorem prefixMin_zero (f : ℕ → unitInterval) : prefixMin f 0 = 1 := by
  rw [prefixMin, iInf_of_isEmpty, sInf_empty]
  rfl

open Classical in
/-- A unit-interval evaluator satisfying every semantic clause of discounted LTL with
averaging. Temporal weights are measured relative to the computation being evaluated. -/
structure Semantics (AP : Type u) (D : Set Discount) where
  value : (ℕ → Set AP) → Formula AP D → unitInterval
  top_eq : ∀ (π : ℕ → Set AP), value π .top = 1
  atom_eq : ∀ (π : ℕ → Set AP) (p : AP),
    value π (.atom p) = if p ∈ π 0 then 1 else 0
  neg_eq : ∀ (π : ℕ → Set AP) (φ : Formula AP D),
    value π (.neg φ) = unitInterval.symm (value π φ)
  disj_eq : ∀ (π : ℕ → Set AP) (φ ψ : Formula AP D),
    value π (.disj φ ψ) = max (value π φ) (value π ψ)
  next_eq : ∀ (π : ℕ → Set AP) (φ : Formula AP D),
    value π (.next φ) = value (suffix π 1) φ
  until_eq : ∀ (π : ℕ → Set AP) (φ ψ : Formula AP D),
    value π (.until φ ψ) =
      ⨆ i : ℕ, min (value (suffix π i) ψ)
        (prefixMin (fun j => value (suffix π j) φ) i)
  discountUntil_eq : ∀ (π : ℕ → Set AP) (η : D) (φ ψ : Formula AP D),
    value π (.discountUntil η φ ψ) =
      ⨆ i : ℕ, min (η.val.weight i * value (suffix π i) ψ)
        (prefixMin (fun j => η.val.weight j * value (suffix π j) φ) i)
  avg_eq : ∀ (π : ℕ → Set AP) (φ ψ : Formula AP D),
    (value π (.avg φ ψ) : ℝ) = ((value π φ : ℝ) + (value π ψ : ℝ)) / 2

/-- Validity uses a rational threshold in `[0,1]` and strict comparison on every computation. -/
def Semantics.ValidAbove {AP : Type u} {D : Set Discount} (S : Semantics AP D)
    (φ : Formula AP D) (v : Set.Icc (0 : ℚ) 1) : Prop :=
  ∀ π : ℕ → Set AP, (v.val : ℝ) < (S.value π φ : ℝ)

/-- **Discounted LTL and its averaging extension.** For every set `AP` of atomic propositions
and fixed set `D` of strictly decreasing unit-interval discounting functions tending to zero,
construct satisfaction values in `[0,1]` satisfying the truth, atom, negation, disjunction,
next, ordinary-until, discounted-until, and arithmetic-average equations in `Semantics`.
The base logic is the `Formula.WithoutAverage` fragment; validity at a rational threshold
`v ∈ [0,1]` is `Semantics.ValidAbove`, requiring strict inequality on every computation.
No normalization of the initial discount weight is imposed.

Source: S. Almagor, U. Boker and O. Kupferman, "Discounting in LTL", TACAS 2014,
LNCS 8413, pp. 424–439, doi:10.1007/978-3-642-54862-8_37,
https://arxiv.org/abs/1406.4249v2, Section 2 and "Adding the Average Operator". -/
public def_wanted discountedLTL (AP : Type u) (D : Set Discount) : Semantics AP D

end Cslib.LTL.DiscountedLTLWanted
