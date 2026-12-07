/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.PTS.Typing
public import CSLibExt.Languages.LambdaCalculus.FOmega.TypeNormalization

/-! # Strong normalization of Fω and its type constructors -/

public section

namespace Cslib.Languages.LambdaCalculus.PTS

/-- System Fω as the pure type system λω: sorts `star` and `box`, axiom
`star : box`, and rule pairs `(star, star)`, `(box, star)`, `(box, box)`.
As in the λ-cube, the third sort of each rule is its second sort.
Source: Barendregt, *Introduction to generalized type systems* (1991), Definition 2.1. -/
def lambdaOmega : Spec CubeSort where
  IsSort _ := True
  Axiom c s := c = .star ∧ s = .box
  Rule s₁ s₂ s₃ := s₃ = s₂ ∧ (s₁ = .box ∨ s₂ = .star)
  axiom_isSort _ := trivial
  rule_isSort _ := ⟨trivial, trivial, trivial⟩

/-- **Strong normalization of Fω, with constructor normal forms.** For every derivable
judgment `Γ ⊢ A : B` in λω, both `A` and `B` are strongly normalizing under full β-reduction,
including reduction inside binder annotations. In particular, every intrinsically kinded
constructor, at every kind and in every kind context, is strongly normalizing under type-level
β-reduction and reaches a unique β-normal form. Two such constructors are β-convertible exactly
when their β-normal forms agree. Bound variables use de Bruijn indices, so equality of normal
forms expresses agreement up to renaming bound variables. No closedness assumption is needed.

Source: H. P. Barendregt, *Introduction to generalized type systems*, Journal of Functional
Programming 1(2):125–154 (1991), Definitions 2.1–2.2 and Theorem 2.5. The normal-form consequences
combine strong normalization with the Church–Rosser property `FOmega.Ty.Conv.join`. -/
theorem_wanted lambdaOmega_strong_normalization :
    (∀ (n : ℕ) (Γ : Ctx CubeSort n) (A B : Tm CubeSort n),
      Typing lambdaOmega Γ A B → Relation.SN Step A ∧ Relation.SN Step B) ∧
    (∀ (Δ : List FOmega.Kind) (κ : FOmega.Kind) (A : FOmega.Ty Δ κ),
      Relation.SN FOmega.Ty.Step A ∧
      (∃! N : FOmega.Ty Δ κ,
        FOmega.Ty.Steps A N ∧ Relation.Normal FOmega.Ty.Step N) ∧
      (∀ (B N M : FOmega.Ty Δ κ),
        FOmega.Ty.Steps A N → Relation.Normal FOmega.Ty.Step N →
        FOmega.Ty.Steps B M → Relation.Normal FOmega.Ty.Step M →
        (FOmega.Ty.Conv A B ↔ N = M)))

end Cslib.Languages.LambdaCalculus.PTS
