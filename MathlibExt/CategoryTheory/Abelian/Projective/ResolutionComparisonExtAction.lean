/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCochainBaseRing
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionHomotopyExtAction

/-!
# Ext actions under augmented resolution comparisons

Let $P_\bullet\to X$ and $Q_\bullet\to X$ be projective resolutions in an abelian category.
Given augmented maps $\phi:P\to Q$ and $\psi:Q\to P$ over $1_X$, transport a chain
endomorphism $u$ by $c(u)=\phi u\psi$. Its action on $\operatorname{Ext}^n(X,Y)$ agrees
with the action of $u$. The comparison maps need only preserve augmentation: their
inverse identities hold up to chain homotopy.

The same equality holds for $c(u)^k$ and for products of transported endomorphisms.
It commutes with target maps and Yoneda composition. In particular, all these Ext
actions are independent of the two augmentation-preserving comparison representatives.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {X Y Z : C} (P Q : ProjectiveResolution X)

/-- Let $P,Q\to X$ be projective resolutions, $\phi:P\to Q$ and $\psi:Q\to P$
augmented over $1_X$, and $u$ a chain endomorphism of $P$. Transport $c(u)=\phi u\psi$
has the same action as $u$ on every $\xi\in\operatorname{Ext}^n(X,Y)$.

Source: derived here.
-/
theorem comparisonConjugateEndOfHoms_chainExtAction
    (φ : ProjectiveResolution.Hom P Q (𝟙 X)) (ψ : ProjectiveResolution.Hom Q P (𝟙 X))
    (u : End P.complex) (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction Q Q (comparisonConjugateEndOfHoms P Q φ ψ u).asHom Y n ξ =
      chainExtAction P P u.asHom Y n ξ := by
  let a := homOfChainMap P P u.asHom
  let b : ProjectiveResolution.Hom Q Q (chainBaseMap P P u.asHom) :=
    ((ψ.comp a).comp φ).cast (by simp only [Category.id_comp, Category.comp_id])
  have hb : b.hom = ψ.hom ≫ u.asHom ≫ φ.hom := by
    change (ψ.hom ≫ u.asHom) ≫ φ.hom = ψ.hom ≫ u.asHom ≫ φ.hom
    exact Category.assoc _ _ _
  change chainExtAction Q Q (ψ.hom ≫ u.asHom ≫ φ.hom) Y n ξ = _
  rw [← hb, chainExtAction_of_hom Q Q b]
  exact (chainExtAction_of_hom P P a n ξ).symm

/-- For projective resolutions $P,Q\to X$ and augmented comparisons $\phi,\psi$ over
$1_X$, put $c(u)=\phi u\psi$. Every natural power satisfies $(c(u)^k)^*\xi=(u^k)^*\xi$
for $\xi\in\operatorname{Ext}^n(X,Y)$; multiplication on chain endomorphisms is composition.

Source: derived here.
-/
theorem comparisonConjugateEndOfHoms_pow_chainExtAction
    (φ : ProjectiveResolution.Hom P Q (𝟙 X)) (ψ : ProjectiveResolution.Hom Q P (𝟙 X))
    (u : End P.complex) (k n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction Q Q ((comparisonConjugateEndOfHoms P Q φ ψ u) ^ k).asHom Y n ξ =
      chainExtAction P P (u ^ k).asHom Y n ξ := by
  calc
    _ = chainExtAction Q Q (comparisonConjugateEndOfHoms P Q φ ψ (u ^ k)).asHom Y n ξ :=
      chainExtAction_homotopy Q Q
        (comparisonConjugateEndOfHoms_powHomotopy P Q φ ψ u k).symm n ξ
    _ = _ := comparisonConjugateEndOfHoms_chainExtAction P Q φ ψ (u ^ k) n ξ

/-- Let $P,Q\to X$ be projective resolutions and $c(u)=\phi u\psi$ transport through
augmented maps over $1_X$. The product $c(u)c(v)$ and the transported product $c(uv)$
induce the same action on every $\operatorname{Ext}^n(X,Y)$.

Source: derived here.
-/
theorem comparisonConjugateEndOfHoms_mul_chainExtAction
    (φ : ProjectiveResolution.Hom P Q (𝟙 X)) (ψ : ProjectiveResolution.Hom Q P (𝟙 X))
    (u v : End P.complex) (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction Q Q
        (comparisonConjugateEndOfHoms P Q φ ψ u * comparisonConjugateEndOfHoms P Q φ ψ v).asHom
        Y n ξ = chainExtAction P P (u * v).asHom Y n ξ := by
  calc
    _ = chainExtAction Q Q (comparisonConjugateEndOfHoms P Q φ ψ (u * v)).asHom Y n ξ :=
      chainExtAction_homotopy Q Q
        (comparisonConjugateEndOfHoms_mulHomotopy P Q φ ψ u v).symm n ξ
    _ = _ := comparisonConjugateEndOfHoms_chainExtAction P Q φ ψ (u * v) n ξ

/-- For a projective resolution $P\to X$ and a chain endomorphism $u$, the source Ext
action of $u^{k+1}$ is the action of $u$ after that of $u^k$, in every degree and target.

Source: derived here.
-/
theorem chainExtAction_end_pow_succ (u : End P.complex) (k n : ℕ)
    (ξ : Ext.{w} X Y n) :
    chainExtAction P P (u ^ (k + 1)).asHom Y n ξ =
      chainExtAction P P u.asHom Y n (chainExtAction P P (u ^ k).asHom Y n ξ) := by
  rw [pow_succ, End.mul_asHom, chainExtAction_comp]

/-- Given projective resolutions $P,Q\to X$, augmented comparisons $\phi,\psi$ and
$c(u)=\phi u\psi$, the action of $c(u)^k$ commutes with an object map $f:Y\to Z$ on
the target of $\xi\in\operatorname{Ext}^n(X,Y)$.

Source: derived here.
-/
theorem comparisonConjugateEndOfHoms_pow_coefficient
    (φ : ProjectiveResolution.Hom P Q (𝟙 X)) (ψ : ProjectiveResolution.Hom Q P (𝟙 X))
    (u : End P.complex) (k n : ℕ) (ξ : Ext.{w} X Y n) (f : Y ⟶ Z) :
    chainExtAction Q Q ((comparisonConjugateEndOfHoms P Q φ ψ u) ^ k).asHom Z n
        (ξ.comp (Ext.mk₀ f) (add_zero n)) =
      (chainExtAction P P (u ^ k).asHom Y n ξ).comp (Ext.mk₀ f) (add_zero n) := by
  rw [comparisonConjugateEndOfHoms_pow_chainExtAction]
  exact chainExtAction_coefficient P P (u ^ k).asHom n ξ f

/-- For projective resolutions $P,Q\to X$, augmented comparisons over $1_X$, and
$c(u)=\phi u\psi$, source action on a Yoneda product is
$(c(u)^k)^*(\beta\circ\alpha)=\beta\circ((u^k)^*\alpha)$ for
$\alpha\in\operatorname{Ext}^p(X,Y)$ and $\beta\in\operatorname{Ext}^q(Y,Z)$.

Source: derived here.
-/
theorem comparisonConjugateEndOfHoms_pow_product
    (φ : ProjectiveResolution.Hom P Q (𝟙 X)) (ψ : ProjectiveResolution.Hom Q P (𝟙 X))
    (u : End P.complex) (k p q t : ℕ) (h : p + q = t)
    (α : Ext.{w} X Y p) (β : Ext.{w} Y Z q) :
    chainExtAction Q Q ((comparisonConjugateEndOfHoms P Q φ ψ u) ^ k).asHom Z t
        (α.comp β h) = (chainExtAction P P (u ^ k).asHom Y p α).comp β h := by
  rw [comparisonConjugateEndOfHoms_pow_chainExtAction]
  exact chainExtAction_product P P (u ^ k).asHom p q t h α β

/-- Let $P,Q\to X$ be projective resolutions and $u$ a chain endomorphism of $P$.
Any two pairs of augmentation-preserving comparisons over $1_X$ give the same
transported $k$th-power action on $\operatorname{Ext}^n(X,Y)$.

Source: derived here.
-/
theorem comparisonConjugateEndOfHoms_pow_independent
    (φ₁ φ₂ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ₁ ψ₂ : ProjectiveResolution.Hom Q P (𝟙 X)) (u : End P.complex) (k n : ℕ)
    (ξ : Ext.{w} X Y n) :
    chainExtAction Q Q ((comparisonConjugateEndOfHoms P Q φ₁ ψ₁ u) ^ k).asHom Y n ξ =
      chainExtAction Q Q ((comparisonConjugateEndOfHoms P Q φ₂ ψ₂ u) ^ k).asHom Y n ξ := by
  rw [comparisonConjugateEndOfHoms_pow_chainExtAction,
    comparisonConjugateEndOfHoms_pow_chainExtAction]

/-- For projective resolutions $P,Q\to X$ and augmented comparisons over $1_X$, set
$c(u)=\phi u\psi$ and $d(v)=\psi v\phi$. Transport to $Q$ and back to $P$ retains
the source Ext action of $u$ in every degree and target.

Source: derived here.
-/
theorem comparisonConjugateEndOfHoms_roundTrip_chainExtAction
    (φ : ProjectiveResolution.Hom P Q (𝟙 X)) (ψ : ProjectiveResolution.Hom Q P (𝟙 X))
    (u : End P.complex) (n : ℕ) (ξ : Ext.{w} X Y n) :
    chainExtAction P P
        (comparisonConjugateEndOfHoms Q P ψ φ (comparisonConjugateEndOfHoms P Q φ ψ u)).asHom
        Y n ξ = chainExtAction P P u.asHom Y n ξ := by
  rw [comparisonConjugateEndOfHoms_chainExtAction,
    comparisonConjugateEndOfHoms_chainExtAction]

end CategoryTheory.ProjectiveResolution
