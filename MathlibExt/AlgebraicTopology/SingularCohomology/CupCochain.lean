/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.Basic
public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney

/-!
# The cup product on singular cochains

The product uses the front and back faces of each singular simplex and extends the resulting
value additively to integral singular chains.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  p. 206. Page numbers here are those of that edition.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace AlgebraicTopology

variable {R : Type u} [CommRing R] {X : TopCat.{u}} {p q : ℕ}

/-- **Cup product of singular cochains.** For a space $X$, a commutative ring $R$ with unit,
and singular cochains $a$ and $b$ with coefficients in $R$ in degrees $p$ and $q$, their cup
product is the degree-$(p+q)$ cochain obtained as follows: evaluate $a$ on the first $p+1$
vertices of a singular simplex and $b$ on the last $q+1$, then multiply the two values in $R$
in that order. The two faces share vertex $p$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, definition before Lemma 3.6, p. 206. -/
def singularCochainCup (a : (singularIntegralChainFunctor.obj X).X p ⟶ AddCommGrpCat.of R)
    (b : (singularIntegralChainFunctor.obj X).X q ⟶ AddCommGrpCat.of R) :
    (singularIntegralChainFunctor.obj X).X (p + q) ⟶ AddCommGrpCat.of R := by
  let S := TopCat.toSSet.obj X
  let val (n : ℕ) (c : (singularIntegralChainFunctor.obj X).X n ⟶ AddCommGrpCat.of R)
      (σ : S _⦋n⦌) : R :=
    c ((S.ιChainComplex (R := singularIntegralCoefficients) σ) (ULift.up (1 : ℤ)))
  let u (σ : S _⦋p + q⦌) : R :=
    val p a (AlexanderWhitney.frontFace S (q := q) rfl σ) *
      val q b (AlexanderWhitney.backFace S (p := p) rfl σ)
  exact (S.isColimitChainComplexXCofan singularIntegralCoefficients (p + q)).desc
    (Cofan.mk _ fun σ => AddCommGrpCat.ofHom ((zmultiplesHom R (u σ)).comp
      AddEquiv.ulift.toAddMonoidHom))

lemma singularCochainCup_apply_simplex
    (a : (singularIntegralChainFunctor.obj X).X p ⟶ AddCommGrpCat.of R)
    (b : (singularIntegralChainFunctor.obj X).X q ⟶ AddCommGrpCat.of R)
    (σ : (TopCat.toSSet.obj X) _⦋p + q⦌) :
    let S := TopCat.toSSet.obj X
    let gen := fun {n : ℕ} (s : S _⦋n⦌) =>
      S.ιChainComplex (R := singularIntegralCoefficients) s (ULift.up (1 : ℤ))
    singularCochainCup a b (gen σ) =
      a (gen (AlexanderWhitney.frontFace S (q := q) rfl σ)) *
        b (gen (AlexanderWhitney.backFace S (p := p) rfl σ)) := by
  intro S gen
  change ((Sigma.ι (fun _ : S _⦋p + q⦌ => singularIntegralCoefficients) σ ≫
    Sigma.desc (P := AddCommGrpCat.of R) _) : singularIntegralCoefficients ⟶ AddCommGrpCat.of R)
      (ULift.up (1 : ℤ)) = _
  rw [Sigma.ι_comp_desc]
  have h₁ : AddEquiv.ulift (ULift.up (1 : ℤ) : ULift.{u} ℤ) = (1 : ℤ) := rfl
  simp [h₁, gen, S]

end AlgebraicTopology
