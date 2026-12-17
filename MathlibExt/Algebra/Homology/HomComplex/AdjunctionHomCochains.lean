/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
**Termwise additive adjunction on Hom cochains with an arbitrary target complex.**

Let $F:C\to D$ be additive between preadditive categories and let $F\dashv G$.
For integer cochain complexes $K$ in $C$ and $L$ in $D$, a degree-$n$ Hom
cochain consists of maps $F(K^p)\to L^q$ for $p+n=q$. The Hom adjunction
sends each coefficient to $K^p\to G(L^q)$ and gives an additive bijection
of these product groups.

The two Hom naturalities intertwine both differential terms. At degree
$n\to m=n+1$, the differential is
$d_L\circ z+(-1)^m z\circ d_K$ in ordinary mathematical composition.
The original sign is retained. No preservation of products or exactness of
either functor is assumed; the product is a product of Hom groups.

Additivity of $G$ is earned by the existing right-adjoint additivity theorem
and supplied explicitly in both the result types and proof bodies.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  (adj : F ⊣ G) (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)

/-- **Additive coefficientwise Hom adjunction for arbitrary target cochains.**

For $K,L$ as above and $n\in\mathbb Z$, each coefficient
$z^{p,q}:F(K^p)\to L^q$ with $p+n=q$ is sent by the Hom adjunction to
$K^p\to G(L^q)$. The inverse uses the inverse Hom adjunction coefficientwise.
The right-adjoint additive instance is derived from $F\dashv G$ and additivity of $F$.

Source: derived here.
-/
def adjunctionHomCochainAddEquiv (n : ℤ) :
    letI : G.Additive := adj.right_adjoint_additive
    Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n ≃+
      Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj L) n := by
  letI : G.Additive := adj.right_adjoint_additive
  exact
    { toFun := fun z => Cochain.mk (fun p q hpq => adj.homEquiv (K.X p) (L.X q) (z.v p q hpq))
      invFun := fun z => Cochain.mk (fun p q hpq =>
        (adj.homEquiv (K.X p) (L.X q)).symm (z.v p q hpq))
      left_inv := fun z => by
        ext p q hpq
        exact (adj.homEquiv (K.X p) (L.X q)).symm_apply_apply (z.v p q hpq)
      right_inv := fun z => by
        ext p q hpq
        exact (adj.homEquiv (K.X p) (L.X q)).apply_symm_apply (z.v p q hpq)
      map_add' := fun z z' => by
        ext p q hpq
        exact (adj.homAddEquiv (K.X p) (L.X q)).map_add (z.v p q hpq) (z'.v p q hpq) }

/-- **Coefficient of the Hom cochain adjunction.**

For $p+n=q$, the coefficient of the adjoint Hom cochain is precisely the
Hom-adjoint map of the original coefficient $z^{p,q}:F(K^p)\to L^q$.

Source: derived here.
-/
theorem adjunctionHomCochainAddEquiv_v (n p q : ℤ) (hpq : p + n = q)
    (z : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    (adjunctionHomCochainAddEquiv adj K L n z).v p q hpq =
      adj.homEquiv (K.X p) (L.X q) (z.v p q hpq) := rfl

/-- **Inverse coefficient of the Hom cochain adjunction.**

For $p+n=q$, the inverse coefficient map is the inverse Hom adjunction
on $z^{p,q}:K^p\to G(L^q)$. The additive structure on $G$ is the earned one.

Source: derived here.
-/
theorem adjunctionHomCochainAddEquiv_symm_v (n p q : ℤ) (hpq : p + n = q) :
    letI : G.Additive := adj.right_adjoint_additive
    ∀ z : Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj L) n,
      ((adjunctionHomCochainAddEquiv adj K L n).symm z).v p q hpq =
        (adj.homEquiv (K.X p) (L.X q)).symm (z.v p q hpq) := by
  letI : G.Additive := adj.right_adjoint_additive
  intro z
  rfl

/-- **The Hom cochain adjunction preserves the signed Hom differential.**

For every integer pair $n,m$, the coefficientwise adjunction intertwines
the native Hom differential $\delta^{n,m}$. When $m=n+1$, the two terms
are $d_L\circ z$ and $(-1)^m z\circ F(d_K)$; their Hom adjoints are
$G(d_L)\circ\widehat z$ and $(-1)^m\widehat z\circ d_K$.
For other pairs the native shape condition gives zero on both sides.

Source: derived here.
-/
theorem adjunctionHomCochainAddEquiv_δ (n m : ℤ)
    (z : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    adjunctionHomCochainAddEquiv adj K L m (δ n m z) =
      δ n m (adjunctionHomCochainAddEquiv adj K L n z) := by
  letI : G.Additive := adj.right_adjoint_additive
  ext p q hpq
  change adj.homEquiv (K.X p) (L.X q)
      (z.v p (p + n) rfl ≫ L.d (p + n) q +
        m.negOnePow • (F.map (K.d p (p + m - n)) ≫
          z.v (p + m - n) q (by rw [hpq, sub_add_cancel]))) =
    adj.homEquiv (K.X p) (L.X (p + n)) (z.v p (p + n) rfl) ≫ G.map (L.d (p + n) q) +
      m.negOnePow • (K.d p (p + m - n) ≫
        adj.homEquiv (K.X (p + m - n)) (L.X q)
          (z.v (p + m - n) q (by rw [hpq, sub_add_cancel])))
  have hs (r : ℤ) (f : F.obj (K.X p) ⟶ L.X q) :
      adj.homEquiv (K.X p) (L.X q) (r • f) = r • adj.homEquiv (K.X p) (L.X q) f :=
    map_zsmul (adj.homAddEquiv (K.X p) (L.X q)) r f
  rw [adj.homAddEquiv_add, Units.smul_def, hs, Units.smul_def,
    adj.homEquiv_naturality_right, adj.homEquiv_naturality_left]

/-- **The inverse Hom cochain adjunction preserves the signed differential.**

For every integer pair $n,m$ and cochain $z:K\to G(L)$ of degree $n$,
the inverse coefficientwise Hom adjunction intertwines $\delta^{n,m}$.
This follows by the injectivity of the forward coefficientwise bijection.

Source: derived here.
-/
theorem adjunctionHomCochainAddEquiv_symm_δ (n m : ℤ) :
    letI : G.Additive := adj.right_adjoint_additive
    ∀ z : Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj L) n,
      (adjunctionHomCochainAddEquiv adj K L m).symm (δ n m z) =
        δ n m ((adjunctionHomCochainAddEquiv adj K L n).symm z) := by
  letI : G.Additive := adj.right_adjoint_additive
  intro z
  apply (adjunctionHomCochainAddEquiv adj K L m).injective
  rw [adjunctionHomCochainAddEquiv_δ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end CochainComplex.HomComplex
