/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace MathlibExt.Economics.MonetaryRiskMeasureWanted

def constantPosition (Ω : Type*) (H : Submodule ℝ (Ω → ℝ))
    (hH : ∀ m : ℝ, (fun _ : Ω ↦ m) ∈ H) (m : ℝ) : H :=
  ⟨fun _ ↦ m, hH m⟩

structure RiskMeasureDefinitions (Ω : Type*) (H : Submodule ℝ (Ω → ℝ)) where
  monetary : Set (H → EReal)
  normalized : monetary → Prop
  acceptanceSet : monetary → Set H
  convex : monetary → Prop
  coherent : monetary → Prop
  subadditive : monetary → Prop

/-- **Monetary and convex risk measures.** For a real linear space `H` of functions on `Ω`
containing every constant function, this definition package specifies the class `D.monetary`
of maps `ρ : H → EReal` by the following equivalence: `ρ ∈ D.monetary` if and only if
`ρ X ≠ ⊥` for every `X : H`, `ρ 0 < ⊤`, `Y ≤ X → ρ X ≤ ρ Y` for every `X Y : H`, and
`ρ (X + m) = ρ X - m` for every `X : H` and `m : ℝ`. The order is pointwise and `m` in
`X + m` denotes the constant function. Thus the codomain is `(-∞, ∞]`.

For every member `ρ` of this class, the package specifies these exact definitions:
`D.normalized ρ ↔ ρ 0 = 0`; `D.acceptanceSet ρ = {X : H | ρ X ≤ 0}`;
`D.convex ρ ↔ ∀ X Y : H, ∀ a : ℝ, 0 < a → a < 1 →
ρ (a • X + (1 - a) • Y) ≤ a * ρ X + (1 - a) * ρ Y`;
`D.coherent ρ ↔ D.convex ρ ∧ ∀ X : H, ∀ a : ℝ, 0 ≤ a → ρ (a • X) = a * ρ X`;
and `D.subadditive ρ ↔ ∀ X Y : H, ρ (X + Y) ≤ ρ X + ρ Y`.
Real coefficients are coerced to `EReal`, whose multiplication convention is `0 * x = 0`,
including `0 * ⊤ = 0`. The package defines a class and its refinements; it allows the class
of monetary risk measures to be empty.

Sources: H. Föllmer and S. Weber, *The axiomatic approach to risk measures for capital
determination*, Annual Review of Financial Economics 7 (2015), 301–337,
https://doi.org/10.1146/annurev-financial-111914-042031, §2.1 (Definition 2.1 and acceptance
set (2)) and §2.2 (Definition 2.4 and Remark 2.5); H. Föllmer and A. Schied, *Convex and
coherent risk measures*, Encyclopedia of Quantitative Finance survey (2008), §2 (Definitions
2.1–2.3); H. Föllmer and A. Schied, *Convex measures of risk and trading constraints*, Finance
and Stochastics 6(4) (2002), 429–447, https://doi.org/10.1007/s007800200072. -/
public def_wanted MonetaryRiskMeasure (Ω : Type*) (H : Submodule ℝ (Ω → ℝ))
    (hH : ∀ m : ℝ, (fun _ : Ω ↦ m) ∈ H) :
    {D : RiskMeasureDefinitions Ω H //
      (∀ ρ : H → EReal, ρ ∈ D.monetary ↔
        (∀ X : H, ρ X ≠ ⊥) ∧ ρ 0 < ⊤ ∧
        (∀ X Y : H, Y ≤ X → ρ X ≤ ρ Y) ∧
        ∀ (X : H) (m : ℝ), ρ (X + constantPosition Ω H hH m) = ρ X - (m : EReal)) ∧
      (∀ ρ : D.monetary, D.normalized ρ ↔ ρ.val 0 = 0) ∧
      (∀ ρ : D.monetary, D.acceptanceSet ρ = {X : H | ρ.val X ≤ 0}) ∧
      (∀ ρ : D.monetary, D.convex ρ ↔
        ∀ (X Y : H) (a : ℝ), 0 < a → a < 1 →
          ρ.val (a • X + (1 - a) • Y) ≤
            (a : EReal) * ρ.val X + ((1 - a : ℝ) : EReal) * ρ.val Y) ∧
      (∀ ρ : D.monetary, D.coherent ρ ↔ D.convex ρ ∧
        ∀ (X : H) (a : ℝ), 0 ≤ a → ρ.val (a • X) = (a : EReal) * ρ.val X) ∧
      (∀ ρ : D.monetary, D.subadditive ρ ↔
        ∀ X Y : H, ρ.val (X + Y) ≤ ρ.val X + ρ.val Y)}

end MathlibExt.Economics.MonetaryRiskMeasureWanted
