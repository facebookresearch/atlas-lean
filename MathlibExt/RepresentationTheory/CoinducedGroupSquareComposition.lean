/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.CoinducedGroupSquare

/-!
# **Composition of the actual group-square coinduction maps**

Two commuting group squares compose to the same commuting square on
group homomorphisms. Their coinduction maps compose by the original
function precomposition and coefficient composition, with no change
of coinduced objects or choice of representatives.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace Rep

universe u v
variable {k H₀ H₁ H₂ G₀ G₁ G₂ : Type u} [CommRing k]
  [Group H₀] [Group H₁] [Group H₂] [Group G₀] [Group G₁] [Group G₂]

/-- **The given monoid-homomorphism squares compose.** If
\(\beta_{01}u_0=u_1\alpha_{01}\) and \(\beta_{12}u_1=u_2\alpha_{12}\),
then \(\beta_{12}\beta_{01}u_0=u_2\alpha_{12}\alpha_{01}\).

Source: derived here.
-/
theorem coinducedGroupSquare_composite_comm
    (u₀ : H₀ →* G₀) (u₁ : H₁ →* G₁) (u₂ : H₂ →* G₂)
    (α₀₁ : H₀ →* H₁) (α₁₂ : H₁ →* H₂) (β₀₁ : G₀ →* G₁) (β₁₂ : G₁ →* G₂)
    (h₀₁ : β₀₁.comp u₀ = u₁.comp α₀₁) (h₁₂ : β₁₂.comp u₁ = u₂.comp α₁₂) :
    (β₁₂.comp β₀₁).comp u₀ = u₂.comp (α₁₂.comp α₀₁) := by
  ext h
  change β₁₂ (β₀₁ (u₀ h)) = u₂ (α₁₂ (α₀₁ h))
  rw [congrArg (fun f : H₀ →* G₁ => f h) h₀₁,
    congrArg (fun f : H₁ →* G₂ => f (α₀₁ h)) h₁₂]

/-- **Actual coinduction maps compose with their group squares.** For
\(\psi_{01}:\alpha_{01}^*B_1\to B_0\) and
\(\psi_{12}:\alpha_{12}^*B_2\to B_1\), the two maps are
\(F\mapsto(g\mapsto\psi_{01}(\psi_{12}(F(\beta_{12}\beta_{01}g))))\).

Source: derived here.
-/
theorem coinducedGroupSquare_comp
    (u₀ : H₀ →* G₀) (u₁ : H₁ →* G₁) (u₂ : H₂ →* G₂)
    (α₀₁ : H₀ →* H₁) (α₁₂ : H₁ →* H₂) (β₀₁ : G₀ →* G₁) (β₁₂ : G₁ →* G₂)
    (h₀₁ : β₀₁.comp u₀ = u₁.comp α₀₁) (h₁₂ : β₁₂.comp u₁ = u₂.comp α₁₂)
    {B₀ : Rep.{max u v} k H₀} {B₁ : Rep.{max u v} k H₁} {B₂ : Rep.{max u v} k H₂}
    (ψ₀₁ : res α₀₁ B₁ ⟶ B₀) (ψ₁₂ : res α₁₂ B₂ ⟶ B₁) :
    (resFunctor β₀₁).map (coinducedGroupSquare.{u, v} u₁ u₂ α₁₂ β₁₂ h₁₂ ψ₁₂) ≫
        coinducedGroupSquare.{u, v} u₀ u₁ α₀₁ β₀₁ h₀₁ ψ₀₁ =
      coinducedGroupSquare.{u, v} u₀ u₂ (α₁₂.comp α₀₁) (β₁₂.comp β₀₁)
        (coinducedGroupSquare_composite_comm u₀ u₁ u₂ α₀₁ α₁₂ β₀₁ β₁₂ h₀₁ h₁₂)
        ((resFunctor α₀₁).map ψ₁₂ ≫ ψ₀₁) := by
  ext F g
  change ((coinducedGroupSquare.{u, v} u₀ u₁ α₀₁ β₀₁ h₀₁ ψ₀₁).hom
      ((coinducedGroupSquare.{u, v} u₁ u₂ α₁₂ β₁₂ h₁₂ ψ₁₂).hom F)).1 g =
    ((coinducedGroupSquare.{u, v} u₀ u₂ (α₁₂.comp α₀₁) (β₁₂.comp β₀₁)
      (coinducedGroupSquare_composite_comm u₀ u₁ u₂ α₀₁ α₁₂ β₀₁ β₁₂ h₀₁ h₁₂)
      ((resFunctor α₀₁).map ψ₁₂ ≫ ψ₀₁)).hom F).1 g
  rw [coinducedGroupSquare_apply, coinducedGroupSquare_apply, coinducedGroupSquare_apply]

end Rep
