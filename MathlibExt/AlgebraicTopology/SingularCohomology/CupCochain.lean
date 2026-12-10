/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import MathlibExt.AlgebraicTopology.SingularCohomology.Basic
public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney
import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.FaceComposition
import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.Crossover

/-!
# The cup product on singular cochains

The product uses the front and back faces of each singular simplex and extends the resulting
value additively to integral singular chains. Its coboundary satisfies the signed Leibniz rule.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  definition preceding Lemma 3.6 and Lemma 3.6, p. 206. Page numbers here are those of that edition.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace AlgebraicTopology

open AlexanderWhitney

variable {R : Type u} [NonUnitalRing R] {X : TopCat.{u}} {p q n : ℕ}

private abbrev gen (σ : (TopCat.toSSet.obj X) _⦋n⦌) :=
  (TopCat.toSSet.obj X).ιChainComplex (R := singularIntegralCoefficients) σ (ULift.up (1 : ℤ))

/-- **Cup product of singular cochains.** For a space $X$, an associative ring $R$ (not
necessarily unital), and singular cochains $a$ and $b$ with coefficients in $R$ in degrees $p$
and $q$, their cup product has degree $p+q$. On a singular $(p+q)$-simplex, evaluate $a$ on
the face spanned by the first $p+1$ vertices and $b$ on the face spanned by the last $q+1$,
then multiply those values in that order. The two faces share vertex $p$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, definition before Lemma 3.6, p. 206. -/
def singularCochainCup (a : (singularIntegralChainFunctor.obj X).X p ⟶ AddCommGrpCat.of R)
    (b : (singularIntegralChainFunctor.obj X).X q ⟶ AddCommGrpCat.of R) :
    (singularIntegralChainFunctor.obj X).X (p + q) ⟶ AddCommGrpCat.of R :=
  let S := TopCat.toSSet.obj X
  let gen {n : ℕ} (s : S _⦋n⦌) :=
    S.ιChainComplex (R := singularIntegralCoefficients) s (ULift.up (1 : ℤ))
  (S.isColimitChainComplexXCofan singularIntegralCoefficients (p + q)).desc
    (Cofan.mk _ fun σ => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
      (a (gen (frontFace S (q := q) rfl σ)) * b (gen (backFace S (p := p) rfl σ))))

lemma singularCochainCup_apply_simplex
    (a : (singularIntegralChainFunctor.obj X).X p ⟶ AddCommGrpCat.of R)
    (b : (singularIntegralChainFunctor.obj X).X q ⟶ AddCommGrpCat.of R)
    (σ : (TopCat.toSSet.obj X) _⦋p + q⦌) :
    let S := TopCat.toSSet.obj X
    let generator := fun {n : ℕ} (s : S _⦋n⦌) =>
      S.ιChainComplex (R := singularIntegralCoefficients) s (ULift.up (1 : ℤ))
    singularCochainCup a b (generator σ) =
      a (generator (frontFace S (q := q) rfl σ)) * b (generator (backFace S (p := p) rfl σ)) := by
  intro S generator
  change (AddCommGrpCat.uliftZMultiplesAddEquiv (AddCommGrpCat.of R))
    (Sigma.ι (fun _ : S _⦋p + q⦌ => singularIntegralCoefficients) σ ≫ Sigma.desc _) = _
  rw [Sigma.ι_comp_desc, AddEquiv.apply_symm_apply]

private abbrev C (X : TopCat.{u}) (R : Type u) [NonUnitalRing R] :=
  (singularCochainComplexFunctor (AddCommGrpCat.of R)).obj (op X)

private abbrev value (a : (singularIntegralChainFunctor.obj X).X n ⟶ AddCommGrpCat.of R)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) : R := a (gen σ)

set_option backward.isDefEq.respectTransparency false in
private lemma eval_d (a : (singularIntegralChainFunctor.obj X).X n ⟶ AddCommGrpCat.of R)
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    value (X := X) (R := R) (n := n + 1) ((C X R).d n (n + 1) a) σ =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • a (gen ((TopCat.toSSet.obj X).δ i σ)) := by
  let S := TopCat.toSSet.obj X
  change (AddCommGrpCat.uliftZMultiplesAddEquiv (AddCommGrpCat.of R))
    ((S.ιChainComplex σ ≫ (S.chainComplex singularIntegralCoefficients).d (n + 1) n) ≫ a) = _
  rw [S.ιChainComplex_d, Preadditive.sum_comp, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Preadditive.zsmul_comp, map_zsmul]
  rfl

private lemma eval_cup_cast (a : (singularIntegralChainFunctor.obj X).X p ⟶ AddCommGrpCat.of R)
    (b : (singularIntegralChainFunctor.obj X).X q ⟶ AddCommGrpCat.of R)
    (h : p + q = n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    value (X := X) (R := R) (n := n) (((C X R).XIsoOfEq h).hom (singularCochainCup a b)) σ =
      value a (frontFace (TopCat.toSSet.obj X) h σ) *
        value b (backFace (TopCat.toSSet.obj X) h σ) := by
  subst n
  exact singularCochainCup_apply_simplex a b σ

-- Split the faces at the shared vertex; the two terms omitted from the sums cancel.
private lemma sum_faces {A : Type*} [AddCommGroup A]
    (f : Fin (p + q + 2) → A) (l : Fin (p + 2) → A) (r : Fin (q + 2) → A)
    (hl : ∀ i : Fin (p + 1), f ⟨i, by omega⟩ = l i.castSucc)
    (hr : ∀ j : Fin (q + 1), f ⟨p + 1 + j, by omega⟩ = r j.succ)
    (hc : l (Fin.last (p + 1)) = r 0) :
    ∑ i, (-1 : ℤ) ^ i.val • f i =
      (∑ i, (-1 : ℤ) ^ i.val • l i) + (-1 : ℤ) ^ p • ∑ j, (-1 : ℤ) ^ j.val • r j := by
  let e : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q + 2) := finCongr (by omega)
  rw [← e.sum_comp (fun i => (-1 : ℤ) ^ i.val • f i), Fin.sum_univ_add,
    Fin.sum_univ_castSucc (fun i => (-1 : ℤ) ^ i.val • l i),
    Fin.sum_univ_succ (fun j => (-1 : ℤ) ^ j.val • r j)]
  change (∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val • f ⟨i, _⟩) +
    (∑ j : Fin (q + 1), (-1 : ℤ) ^ (p + 1 + j.val) • f ⟨p + 1 + j, _⟩) = _
  simp only [hl, hr, hc, Fin.val_castSucc, Fin.val_last, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, smul_add, Finset.smul_sum, smul_smul, ← pow_add]
  simp only [show ∀ j : ℕ, p + 1 + j = p + (j + 1) by omega, pow_succ (-1 : ℤ) p,
    mul_neg_one, neg_smul]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- **Coboundary of the singular cup product.** Let $a$ and $b$ be singular cochains on a
space $X$, of respective degrees $p$ and $q$, with coefficients in an associative ring $R$
(not necessarily unital). Then
$\delta(a\smile b)=(\delta a)\smile b+(-1)^p a\smile(\delta b)$ in degree $p+q+1$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Lemma 3.6, p. 206. -/
theorem singularCochainCup_coboundary
    (a : (singularIntegralChainFunctor.obj X).X p ⟶ AddCommGrpCat.of R)
    (b : (singularIntegralChainFunctor.obj X).X q ⟶ AddCommGrpCat.of R) :
    let K := (singularCochainComplexFunctor (AddCommGrpCat.of R)).obj (op X)
    K.d (p + q) (p + q + 1) (singularCochainCup a b) =
      (K.XIsoOfEq (show (p + 1) + q = p + q + 1 by omega)).hom
          (singularCochainCup (K.d p (p + 1) a) b) +
        (-1 : ℤ) ^ p • (K.XIsoOfEq (show p + (q + 1) = p + q + 1 by rfl)).hom
          (singularCochainCup a (K.d q (q + 1) b)) := by
  intro K
  let S := TopCat.toSSet.obj X
  apply SSet.chainComplex_hom_ext (X := S) (R := singularIntegralCoefficients)
  intro σ
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv (AddCommGrpCat.of R)).injective
  let hl : (p + 1) + q = p + q + 1 := by omega
  let hr : p + (q + 1) = p + q + 1 := rfl
  change value (X := X) (R := R) ((C X R).d _ _ (singularCochainCup a b)) σ =
    value (X := X) (R := R) (((C X R).XIsoOfEq hl).hom
      (singularCochainCup ((C X R).d _ _ a) b)) σ +
      (-1 : ℤ) ^ p • value (X := X) (R := R) (((C X R).XIsoOfEq hr).hom
        (singularCochainCup a ((C X R).d _ _ b))) σ
  rw [eval_d, eval_cup_cast _ b hl σ, eval_cup_cast a _ hr σ, eval_d a, eval_d b,
    Finset.sum_mul, Finset.mul_sum]
  have cup (τ : S _⦋p + q⦌) : singularCochainCup a b (gen τ) =
      a (gen (frontFace S (q := q) rfl τ)) * b (gen (backFace S (p := p) rfl τ)) :=
    singularCochainCup_apply_simplex a b τ
  simp_rw [cup, smul_mul_assoc, mul_smul_comm]
  apply sum_faces
  · intro i
    have hf := ConcreteCategory.congr_hom (frontFace_comp_delta S p q i.castSucc) σ
    have hb := ConcreteCategory.congr_hom (S.δ_δ₀Iter (n := q) p ⟨i.val, by omega⟩) σ
    exact congrArg₂ (fun s t => a (gen s) * b (gen t)) hf.symm hb
  · intro j
    have hf := ConcreteCategory.congr_hom (delta_comp_frontFace S p q j) σ
    have hb := ConcreteCategory.congr_hom (S.δ_δ₀Iter' (n := q) j.succ p
      ⟨p + 1 + j.val, by omega⟩ (m := p + q) (by omega) (by simp; omega)) σ
    exact congrArg₂ (fun s t => a (gen s) * b (gen t)) hf hb
  · have hf := ConcreteCategory.congr_hom (frontFace_last_crossover S p q) σ
    have hb := ConcreteCategory.congr_hom (S.δ₀Iter_succ' (n := q) (m := p + q + 1) p) σ
    exact congrArg₂ (fun s t => a (gen s) * b (gen t)) hf hb

end AlgebraicTopology
