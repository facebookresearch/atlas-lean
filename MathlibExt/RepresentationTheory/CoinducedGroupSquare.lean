/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Coinduced

/-!
# **Coinduction maps from actual commuting group squares**

For a commuting square \(\beta u=u'\alpha\), a coefficient map
\(\psi:\alpha^*B'\to B\) induces
\(\beta^*\operatorname{Coind}_{u'}B'\to\operatorname{Coind}_u B\).
It is the adjoint of the original evaluation-at-one map and has the
function reader \(F\mapsto(g\mapsto\psi(F(\beta g)))\).
Identity and composition use the given group and coefficient maps.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace Rep

universe u v
variable {k H H' G G' : Type u} [CommRing k]
  [Group H] [Group H'] [Group G] [Group G']

/-- **The commuting square makes evaluation a coefficient intertwiner.**
For \(\beta u=u'\alpha\), the map
\(u^*(\beta^*\operatorname{Coind}_{u'}B')\to B\) sends \(F\) to \(\psi(F(1))\).

Source: derived here.
-/
def coinducedGroupSquareEvaluation.{u, v} (u : H →* G) (u' : H' →* G')
    (α : H →* H') (β : G →* G') (hsq : β.comp u = u'.comp α)
    {B : Rep.{max u v} k H} {B' : Rep.{max u v} k H'} (ψ : res α B' ⟶ B) :
    res u (res β (coind u' B')) ⟶ B :=
  Rep.ofHom
    { toFun := fun F => ψ.hom (F.1 1)
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun _ _ => map_smul _ _ _
      isIntertwining' := fun h => by
        ext F
        change ψ.hom (F.1 (1 * β (u h))) = B.ρ h (ψ.hom (F.1 1))
        rw [one_mul]
        have hs : β (u h) = u' (α h) := congrArg (fun f : H →* G' => f h) hsq
        rw [hs]
        have hf : F.1 (u' (α h)) = B'.ρ (α h) (F.1 1) := by
          simpa only [mul_one] using F.2 (α h) 1
        rw [hf]
        exact hom_comm_apply ψ h _ }

/-- **The group-square coinduction map reuses the original adjunction.**
Its value is the adjunct of \(F\mapsto\psi(F(1))\), with source
\(\beta^*\operatorname{Coind}_{u'}B'\) and target \(\operatorname{Coind}_u B\).

Source: derived here.
-/
def coinducedGroupSquare.{u, v} (u : H →* G) (u' : H' →* G')
    (α : H →* H') (β : G →* G') (hsq : β.comp u = u'.comp α)
    {B : Rep.{max u v} k H} {B' : Rep.{max u v} k H'} (ψ : res α B' ⟶ B) :
    res β (coind u' B') ⟶ coind u B :=
  (resCoindHomEquiv.{v, u, u, u} u _ _) (coinducedGroupSquareEvaluation.{u, v} u u' α β hsq ψ)

/-- **The original function reader gives the actual precomposition map.**
For \(F\in\operatorname{Coind}_{u'}B'\) and \(g\in G\),
\((\operatorname{CoindSquare}F)(g)=\psi(F(\beta g))\).

Source: derived here.
-/
@[simp]
theorem coinducedGroupSquare_apply (u : H →* G) (u' : H' →* G')
    (α : H →* H') (β : G →* G') (hsq : β.comp u = u'.comp α)
    {B : Rep.{max u v} k H} {B' : Rep.{max u v} k H'} (ψ : res α B' ⟶ B)
    (F : coind u' B') (g : G) :
    ((coinducedGroupSquare.{u, v} u u' α β hsq ψ).hom F).1 g = ψ.hom (F.1 (β g)) := by
  change ψ.hom (F.1 (1 * β g)) = _
  rw [one_mul]

/-- **The identity square gives the identity coinduction map.** With
\(\alpha=1\), \(\beta=1\), and \(\psi=1_B\), the given map is \(1\).

Source: derived here.
-/
theorem coinducedGroupSquare_id (u : H →* G) (B : Rep.{max u v} k H) :
    coinducedGroupSquare.{u, v} u u (MonoidHom.id H) (MonoidHom.id G) rfl (𝟙 B) =
      𝟙 (coind u B) := by
  ext F g
  rw [coinducedGroupSquare_apply]
  rfl

/-- **Changing the proof of the same commuting square changes no function map.**
For the same \(u,u',\alpha,\beta,\psi\), both proof choices give the same map.

Source: derived here.
-/
theorem coinducedGroupSquare_proof_irrel (u : H →* G) (u' : H' →* G')
    (α : H →* H') (β : G →* G') (h₁ h₂ : β.comp u = u'.comp α)
    {B : Rep.{max u v} k H} {B' : Rep.{max u v} k H'} (ψ : res α B' ⟶ B) :
    coinducedGroupSquare.{u, v} u u' α β h₁ ψ = coinducedGroupSquare.{u, v} u u' α β h₂ ψ := by
  cases Subsingleton.elim h₁ h₂
  rfl

/-- **A coefficient square gives the actual coinduction naturality square.**
If \(\psi;\theta=\alpha^*(\theta');\psi'\), the two maps from
\(\beta^*\operatorname{Coind}_{u'}B'\) to \(\operatorname{Coind}_u C\) agree.

Source: derived here.
-/
theorem coinducedGroupSquare_coefficient (u : H →* G) (u' : H' →* G')
    (α : H →* H') (β : G →* G') (hsq : β.comp u = u'.comp α)
    {B C : Rep.{max u v} k H} {B' C' : Rep.{max u v} k H'}
    (ψ : res α B' ⟶ B) (ψ' : res α C' ⟶ C) (θ : B ⟶ C) (θ' : B' ⟶ C')
    (hψ : ψ ≫ θ = (resFunctor α).map θ' ≫ ψ') :
    coinducedGroupSquare.{u, v} u u' α β hsq ψ ≫ coindMap u θ =
      (resFunctor β).map (coindMap u' θ') ≫ coinducedGroupSquare.{u, v} u u' α β hsq ψ' := by
  ext F g
  change θ.hom (((coinducedGroupSquare.{u, v} u u' α β hsq ψ).hom F).1 g) =
    ((coinducedGroupSquare.{u, v} u u' α β hsq ψ').hom ((coindMap u' θ').hom F)).1 g
  rw [coinducedGroupSquare_apply, coinducedGroupSquare_apply]
  change θ.hom (ψ.hom (F.1 (β g))) = ψ'.hom (θ'.hom (F.1 (β g)))
  exact congrArg (fun f => f.hom (F.1 (β g))) hψ

end Rep
