/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.PFun

@[expose] public section

namespace Cslib.Lenses

/-- A partial get and a partial putback; putback takes the edited view first. -/
def PartialLens (V : Type*) := (V →. V) × ((V × V) →. V)

/-- The classes of well-behaved, very well-behaved, and total well-behaved lenses. -/
def LensClasses (V : Type*) :=
  Set (PartialLens V) × Set (PartialLens V) × Set (PartialLens V)

/-- GetPut and PutGet for total functions with separate source and view types. -/
def TotalWellBehaved {S V : Type*} (get : S → V) (put : S → V → S) : Prop :=
  (∀ s : S, put s (get s) = s) ∧ (∀ (s : S) (v : V), get (put s v) = v)

/-- Very well-behaved total functions additionally satisfy PutPut. -/
def TotalVeryWellBehaved {S V : Type*} (get : S → V) (put : S → V → S) : Prop :=
  TotalWellBehaved get put ∧
    ∀ (s : S) (v' v : V), put (put s v') v = put s v

/-- **Well-behaved and very well-behaved lenses.** For source and view sets `C` and `A`
in an ambient type `V`, specify the three classes of partial lenses: well-behaved lenses
preserve these sets and satisfy GetPut and PutGet; very well-behaved lenses additionally
satisfy PutPut; total well-behaved lenses have get defined on `C` and putback defined on
`A × C`. Totality and PutPut are independent refinements of well-behavedness.

The order on `Part` expresses refinement: every defined value on the left must be a value
on the right. In particular, comparison with `Part.some x` permits an undefined result or
one equal to `x`. Nested partial evaluation uses `Part.bind`.

Source: J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt,
"Combinators for bidirectional tree transformations: a linguistic approach to the
view-update problem", ACM TOPLAS 29(3), Article 17 (2007), §3, Definitions 3.1–3.3
and the PutPut law, https://doi.org/10.1145/1232420.1232424.
The total-function laws in `TotalWellBehaved` and `TotalVeryWellBehaved` follow
S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)",
MPC 2015, LNCS 9129, pp. 215–223, §1,
https://doi.org/10.1007/978-3-319-19797-5_10. -/
def_wanted wellBehavedLensClasses {V : Type*} (C A : Set V) :
    { classes : LensClasses V // ∀ l : PartialLens V,
      (l ∈ classes.1 ↔
        l.1.image C ⊆ A ∧
        l.2.image (A ×ˢ C) ⊆ C ∧
        (∀ c ∈ C, (l.1 c).bind (fun a => l.2 (a, c)) ≤ Part.some c) ∧
        (∀ a ∈ A, ∀ c ∈ C, (l.2 (a, c)).bind l.1 ≤ Part.some a)) ∧
      (l ∈ classes.2.1 ↔
        l ∈ classes.1 ∧
        ∀ a ∈ A, ∀ a' ∈ A, ∀ c ∈ C,
          (l.2 (a, c)).bind (fun c' => l.2 (a', c')) ≤ l.2 (a', c)) ∧
      (l ∈ classes.2.2 ↔
        l ∈ classes.1 ∧ C ⊆ l.1.Dom ∧ A ×ˢ C ⊆ l.2.Dom) }

end Cslib.Lenses
