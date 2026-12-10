/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.CupCochain
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import MathlibExt.Algebra.Homology.CochainGradedPairingHomologyLaws
import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.Coherence

/-!
# Cup products of singular cohomology classes

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  Lemma 3.6, p. 206, and the induced cup product, p. 207. Page numbers here are those
  of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct

universe u

namespace AlgebraicTopology

open AlexanderWhitney

variable {X : TopCat.{u}} {R : Type u} [NonUnitalRing R] {p q r n : ℕ}

-- Tensor products in ModuleCat use a coefficient ring in the universe of the modules.
-- Changing scalars along the lifted integers leaves the underlying abelian groups unchanged.
private abbrev L (X : TopCat.{u}) (R : Type u) [NonUnitalRing R] :=
  let F := ModuleCat.restrictScalars (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom
  (F.mapHomologicalComplex (.up ℕ)).obj <|
    (linearHomCochainComplexFunctor ℤ AddCommGrpCat (AddCommGrpCat.of R)).obj
        (op (singularIntegralChainFunctor.obj X))

private abbrev H (X : TopCat.{u}) (R : Type u) [NonUnitalRing R] (n : ℕ) :=
  (singularCohomologyFunctor (AddCommGrpCat.of R) n).obj (op X)

private abbrev comparisonData (X : TopCat.{u}) (R : Type u) [NonUnitalRing R] (n : ℕ) :=
  (ShortComplex.LeftHomologyData.canonical ((L X R).sc n)).map
    (forget₂ (ModuleCat (ULift.{u} ℤ)) AddCommGrpCat)

private def compare (X : TopCat.{u}) (R : Type u) [NonUnitalRing R] (n : ℕ) :
    H X R n ≅ (forget₂ (ModuleCat (ULift.{u} ℤ)) AddCommGrpCat).obj ((L X R).homology n) :=
  (comparisonData X R n).homologyIso

private abbrev cup (a : (L X R).X p) (b : (L X R).X q) : (L X R).X (p + q) :=
  singularCochainCup a b

private abbrev gen (σ : (TopCat.toSSet.obj X) _⦋n⦌) :=
  (TopCat.toSSet.obj X).ιChainComplex (R := singularIntegralCoefficients) σ (ULift.up (1 : ℤ))

private abbrev valAt (a : (L X R).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) : R :=
  (show (singularIntegralChainFunctor.obj X).X n ⟶ AddCommGrpCat.of R from a) (gen σ)

private lemma cochain_ext {a b : (L X R).X n} (h : ∀ σ, valAt a σ = valAt b σ) : a = b := by
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := singularIntegralCoefficients)
  intro σ
  exact (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective (h σ)

private lemma val_cup (a : (L X R).X p) (b : (L X R).X q) (σ : (TopCat.toSSet.obj X) _⦋p + q⦌) :
    valAt (cup a b) σ = valAt a (frontFace (TopCat.toSSet.obj X) (q := q) rfl σ) *
      valAt b (backFace (TopCat.toSSet.obj X) (p := p) rfl σ) :=
  singularCochainCup_apply_simplex a b σ

private lemma val_add (a b : (L X R).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    valAt (a + b) σ = valAt a σ + valAt b σ := rfl

private lemma val_smul (z : (ULift.{u} ℤ)) (a : (L X R).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    valAt (z • a) σ = z.down • valAt a σ := rfl

private lemma cast_apply {i j : ℕ} (h : i = j) (a : (L X R).X i) :
    ((L X R).XIsoOfEq h).hom.hom a =
      (((singularCochainComplexFunctor (AddCommGrpCat.of R)).obj (op X)).XIsoOfEq h).hom a := by
  subst j
  rfl

set_option backward.isDefEq.respectTransparency false in
private def pairing (X : TopCat.{u}) (R : Type u) [NonUnitalRing R] :
    CochainGradedPairing (L X R) (L X R) (L X R) where
  pair p q := ModuleCat.ofHom <| TensorProduct.lift <|
    LinearMap.mk₂ (ULift.{u} ℤ) (cup (p := p) (q := q))
    (fun a b c => cochain_ext fun σ => by
      rw [val_add (cup a c) (cup b c)]
      simp only [val_cup, val_add, add_mul])
    (fun z a b => cochain_ext fun σ => by
      rw [val_smul z (cup a b)]
      simp only [val_cup, val_smul, smul_mul_assoc])
    (fun a b c => cochain_ext fun σ => by
      rw [val_add (cup a b) (cup a c)]
      simp only [val_cup, val_add, mul_add])
    (fun z a b => cochain_ext fun σ => by
      rw [val_smul z (cup a b)]
      simp only [val_cup, val_smul, mul_smul_comm])
  leibniz p q := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    let K := L X R
    change (K.d _ _).hom (cup a b) =
      (K.XIsoOfEq (show (p + 1) + q = p + q + 1 by omega)).hom.hom (cup ((K.d _ _).hom a) b) +
        (-1 : ℤ) ^ p • (K.XIsoOfEq (show p + (q + 1) = p + q + 1 by rfl)).hom.hom
          (cup a ((K.d _ _).hom b))
    rw [cast_apply, cast_apply]
    exact singularCochainCup_coboundary a b

/-- **Cup product of singular cohomology classes.** For any space $X$ and associative ring $R$
(not necessarily unital), the product of a class in $H^p(X;R)$ and a class in $H^q(X;R)$ is the
class in $H^{p+q}(X;R)$ of the cup product of their cocycle representatives.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, following Lemma 3.6, p. 207. -/
def singularCohomologyCup
    (a : (singularCohomologyFunctor (AddCommGrpCat.of R) p).obj (op X))
    (b : (singularCohomologyFunctor (AddCommGrpCat.of R) q).obj (op X)) :
    (singularCohomologyFunctor (AddCommGrpCat.of R) (p + q)).obj (op X) :=
  (compare X R _).inv <| ((pairing X R).pairHomology p q).hom
    ((compare X R p).hom a ⊗ₜ[(ULift.{u} ℤ)] (compare X R q).hom b)

lemma singularCohomologyCup_add_left
    (a b : (singularCohomologyFunctor (AddCommGrpCat.of R) p).obj (op X))
    (c : (singularCohomologyFunctor (AddCommGrpCat.of R) q).obj (op X)) :
    singularCohomologyCup (a + b) c = singularCohomologyCup a c + singularCohomologyCup b c := by
  unfold singularCohomologyCup
  simp only [map_add, TensorProduct.add_tmul]

lemma singularCohomologyCup_add_right
    (a : (singularCohomologyFunctor (AddCommGrpCat.of R) p).obj (op X))
    (b c : (singularCohomologyFunctor (AddCommGrpCat.of R) q).obj (op X)) :
    singularCohomologyCup a (b + c) = singularCohomologyCup a b + singularCohomologyCup a c := by
  unfold singularCohomologyCup
  simp only [map_add, TensorProduct.tmul_add]

private abbrev K (X : TopCat.{u}) (R : Type u) [NonUnitalRing R] :=
  (singularCochainComplexFunctor (AddCommGrpCat.of R)).obj (op X)

private lemma compare_cup (a : H X R p) (b : H X R q) :
    (compare X R _).hom (singularCohomologyCup a b) = ((pairing X R).pairHomology p q).hom
      ((compare X R p).hom a ⊗ₜ[ULift.{u} ℤ] (compare X R q).hom b) :=
  Iso.inv_hom_id_apply ..

private abbrev cyIso (X : TopCat.{u}) (R : Type u) [NonUnitalRing R] (n : ℕ) :=
  (comparisonData X R n).cyclesIso

private lemma compare_class (x : (K X R).cycles n) :
    (compare X R n).hom ((K X R).homologyπ n x) =
      ((L X R).homologyπ n).hom ((cyIso X R n).hom x) :=
  ConcreteCategory.congr_hom (comparisonData X R n).homologyπ_comp_homologyIso_hom x

private lemma compare_cycle (x : (K X R).cycles n) :
    ((L X R).iCycles n).hom ((cyIso X R n).hom x) = (K X R).iCycles n x :=
  ConcreteCategory.congr_hom (comparisonData X R n).cyclesIso_hom_comp_i x

set_option backward.isDefEq.respectTransparency false in
/-- **Representatives for the singular cup product.** If $x$ and $y$ are singular cocycles
of degrees $p$ and $q$ on a space $X$ with coefficients in an associative ring $R$ (not
necessarily unital), their cochain product is a cocycle representing $[x]\smile[y]$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, following Lemma 3.6, p. 207. -/
theorem singularCohomologyCup_representative
    (x : ((singularCochainComplexFunctor (AddCommGrpCat.of R)).obj (op X)).cycles p)
    (y : ((singularCochainComplexFunctor (AddCommGrpCat.of R)).obj (op X)).cycles q) :
    let C := (singularCochainComplexFunctor (AddCommGrpCat.of R)).obj (op X)
    ∃ z : C.cycles (p + q),
      C.iCycles (p + q) z = singularCochainCup (C.iCycles p x) (C.iCycles q y) ∧
      C.homologyπ (p + q) z = singularCohomologyCup (C.homologyπ p x) (C.homologyπ q y) := by
  intro C
  let P := pairing X R
  let w := (P.pairCycles p q).hom ((cyIso X R p).hom x ⊗ₜ[ULift.{u} ℤ] (cyIso X R q).hom y)
  let z := (cyIso X R (p + q)).inv w
  have hz : (cyIso X R _).hom z = w := Iso.inv_hom_id_apply ..
  refine ⟨z, ?_, ?_⟩
  · change (K X R).iCycles _ z = _
    rw [← compare_cycle z, hz, CochainGradedPairing.pairCycles_i_apply]
    change cup (((L X R).iCycles p).hom ((cyIso X R p).hom x))
      (((L X R).iCycles q).hom ((cyIso X R q).hom y)) = _
    rw [compare_cycle, compare_cycle]
  · apply (AddCommGrpCat.mono_iff_injective (compare X R _).hom).mp inferInstance
    rw [compare_cup (C.homologyπ p x) (C.homologyπ q y), compare_class z, hz,
      compare_class x, compare_class y, CochainGradedPairing.pairHomology_π_apply]

private lemma val_cast_cup (a : (L X R).X p) (b : (L X R).X q)
    (h : p + q = n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    valAt (((L X R).XIsoOfEq h).hom.hom (cup a b)) σ =
      valAt a (frontFace (TopCat.toSSet.obj X) h σ) *
        valAt b (backFace (TopCat.toSSet.obj X) h σ) := by
  subst n
  exact val_cup a b σ

private lemma cup_assoc (a : (L X R).X p) (b : (L X R).X q) (c : (L X R).X r) :
    ((L X R).XIsoOfEq (Nat.add_assoc p q r)).hom.hom (cup (cup a b) c) = cup a (cup b c) := by
  apply cochain_ext
  intro σ
  let S := TopCat.toSSet.obj X
  rw [val_cast_cup, val_cup a b, val_cup a (cup b c), val_cup b c, mul_assoc]
  have h := Nat.add_assoc p q r
  exact congrArg₂ (· * ·)
    (congrArg (valAt a) (ConcreteCategory.congr_hom (frontFace_assoc S p q r _ h) σ))
    (congrArg₂ (· * ·)
      (congrArg (valAt b) (ConcreteCategory.congr_hom (middleFace_assoc S p q r _ h) σ))
      (congrArg (valAt c) (ConcreteCategory.congr_hom (backFace_assoc S p q r _ h) σ).symm))

private abbrev gradedBack (X : TopCat.{u}) (R : Type u) [NonUnitalRing R]
    (a : GradedMonoid (fun n => (L X R).homology n)) : GradedMonoid (fun n => H X R n) :=
  ⟨a.1, (compare X R a.1).inv a.2⟩

/-- **Associativity of the singular cup product.** For homogeneous singular cohomology classes
$a,b,c$ of degrees $p,q,r$ on a space $X$, with coefficients in an associative ring $R$
(not necessarily unital), $(a\smile b)\smile c=a\smile(b\smile c)$ under the identification
of degrees $(p+q)+r=p+(q+r)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, following Lemma 3.6, p. 207. -/
theorem singularCohomologyCup_assoc
    (a : (singularCohomologyFunctor (AddCommGrpCat.of R) p).obj (op X))
    (b : (singularCohomologyFunctor (AddCommGrpCat.of R) q).obj (op X))
    (c : (singularCohomologyFunctor (AddCommGrpCat.of R) r).obj (op X)) :
    (⟨(p + q) + r, singularCohomologyCup (singularCohomologyCup a b) c⟩ :
      Σ n, (singularCohomologyFunctor (AddCommGrpCat.of R) n).obj (op X)) =
      ⟨p + (q + r), singularCohomologyCup a (singularCohomologyCup b c)⟩ := by
  have h := (pairing X R).pairHomology_assoc_mk_of_pair (ULift.{u} ℤ)
    (fun _ _ _ x y z => cup_assoc x y z) p q r
    ((compare X R _).hom a) ((compare X R _).hom b) ((compare X R _).hom c)
  have h' := congrArg (gradedBack X R) h
  simp only [gradedBack, GradedMonoid.mk] at h'
  simp only [singularCohomologyCup, Iso.inv_hom_id_apply]
  exact h'

section Unit

variable {A : Type u} [Ring A]

private def oneCochain (X : TopCat.{u}) (A : Type u) [Ring A] : (L X A).X 0 :=
  SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj X) singularIntegralCoefficients ≫
    Sigma.desc (fun _ => (AddCommGrpCat.uliftZMultiplesAddEquiv (AddCommGrpCat.of A)).symm 1)

private lemma val_one (s : (TopCat.toSSet.obj X) _⦋0⦌) : valAt (oneCochain X A) s = 1 := by
  let S := TopCat.toSSet.obj X
  change (AddCommGrpCat.uliftZMultiplesAddEquiv (AddCommGrpCat.of A)) (S.ιChainComplex s ≫
    SSet.π₀.fromChainComplexXZero S singularIntegralCoefficients ≫ Sigma.desc _) = 1
  rw [SSet.π₀.comp_fromChainComplexXZero_assoc, Sigma.ι_comp_desc, AddEquiv.apply_symm_apply]

private def oneCycle (X : TopCat.{u}) (A : Type u) [Ring A] : (L X A).cycles 0 :=
  (L X A).cyclesMk (oneCochain X A) 1 (by simp) (by
    let S := TopCat.toSSet.obj X
    change (S.chainComplex singularIntegralCoefficients).d 1 0 ≫
      SSet.π₀.fromChainComplexXZero S singularIntegralCoefficients ≫ _ = 0
    rw [SSet.π₀.d_fromChainComplexXZero_assoc, zero_comp])

private lemma i_oneCycle : ((L X A).iCycles 0).hom (oneCycle X A) = oneCochain X A :=
  (L X A).i_cyclesMk _ 1 (by simp) _

/-- **Unit class in singular cohomology.** For a space $X$ and a unital ring $R$, take the
class in $H^0(X;R)$ of the cocycle with value $1$ at every singular vertex.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, following Lemma 3.6, p. 207. -/
def singularCohomologyOne (X : TopCat.{u}) (R : Type u) [Ring R] :
    (singularCohomologyFunctor (AddCommGrpCat.of R) 0).obj (op X) :=
  (compare X R 0).inv (((L X R).homologyπ 0).hom (oneCycle X R))

-- This companion to the unit laws specifies the cocycle on vertices, not just its class.
set_option backward.isDefEq.respectTransparency false in
theorem singularCohomologyOne_representative (X : TopCat.{u}) (R : Type u) [Ring R] :
    let C := (singularCochainComplexFunctor (AddCommGrpCat.of R)).obj (op X)
    let S := TopCat.toSSet.obj X
    ∃ e : C.cycles 0, C.homologyπ 0 e = singularCohomologyOne X R ∧
      ∀ σ : S _⦋0⦌, (show (singularIntegralChainFunctor.obj X).X 0 ⟶ AddCommGrpCat.of R from
        C.iCycles 0 e) (S.ιChainComplex (R := singularIntegralCoefficients) σ
          (ULift.up (1 : ℤ))) = 1 := by
  intro C S
  let e := (cyIso X R 0).inv (oneCycle X R)
  have he : (cyIso X R 0).hom e = oneCycle X R := Iso.inv_hom_id_apply ..
  refine ⟨e, ?_, ?_⟩
  · change (K X R).homologyπ 0 e = _
    rw [← Iso.hom_inv_id_apply (compare X R 0) ((K X R).homologyπ 0 e), compare_class e, he]
    rfl
  · intro σ
    change valAt ((K X R).iCycles 0 e) σ = 1
    rw [← compare_cycle e, he, i_oneCycle]
    exact val_one σ

private lemma cup_one_left (b : (L X A).X q) :
    ((L X A).XIsoOfEq (Nat.zero_add q)).hom.hom (cup (oneCochain X A) b) = b := by
  apply cochain_ext
  intro σ
  rw [val_cast_cup, val_one, one_mul]
  change valAt b (((TopCat.toSSet.obj X).δ₀Iter 0 (n := q) (m := q)) σ) = _
  rw [SimplicialObject.δ₀Iter_zero]
  rfl

private lemma cup_one_right (a : (L X A).X p) :
    ((L X A).XIsoOfEq (Nat.add_zero p)).hom.hom (cup a (oneCochain X A)) = a := by
  apply cochain_ext
  intro σ
  rw [val_cast_cup, val_one, mul_one, frontFace_zero_right]
  rfl

/-- **Left unit for the singular cup product.** For a space $X$ and a unital ring $R$, the
class of the constant-one cocycle multiplies any class $b\in H^q(X;R)$ on the left to give $b$,
identifying degrees $0+q$ and $q$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, following Lemma 3.6, p. 207. -/
theorem singularCohomologyOne_cup
    (b : (singularCohomologyFunctor (AddCommGrpCat.of A) q).obj (op X)) :
    (⟨0 + q, singularCohomologyCup (singularCohomologyOne X A) b⟩ :
      Σ n, (singularCohomologyFunctor (AddCommGrpCat.of A) n).obj (op X)) = ⟨q, b⟩ := by
  have law (j : ℕ) (y : (L X A).cycles j) := cup_one_left (((L X A).iCycles j).hom y)
  have h := (pairing X A).pairHomology_one_mul_mk (ULift.{u} ℤ) (oneCycle X A)
    (fun j y => by
      change ((L X A).XIsoOfEq _).hom.hom
        (cup (((L X A).iCycles 0).hom (oneCycle X A)) _) = _
      rw [i_oneCycle]; exact law j y) q ((compare X A q).hom b)
  have h' := congrArg (gradedBack X A) h
  simp only [gradedBack, GradedMonoid.mk] at h'
  simp only [singularCohomologyCup, singularCohomologyOne, Iso.inv_hom_id_apply]
  exact h'.trans (congrArg (fun v : H X A q => (⟨q, v⟩ : Σ n, H X A n))
    (Iso.hom_inv_id_apply (compare X A q) b))

/-- **Right unit for the singular cup product.** For a space $X$ and a unital ring $R$, the
class of the constant-one cocycle multiplies any class $a\in H^p(X;R)$ on the right to give $a$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, following Lemma 3.6, p. 207. -/
theorem singularCohomologyCup_one
    (a : (singularCohomologyFunctor (AddCommGrpCat.of A) p).obj (op X)) :
    singularCohomologyCup a (singularCohomologyOne X A) = a := by
  have h := (pairing X A).pairHomology_mul_one_mk (ULift.{u} ℤ) (oneCycle X A)
    (fun j x => by
      change ((L X A).XIsoOfEq _).hom.hom
        (cup _ (((L X A).iCycles 0).hom (oneCycle X A))) = _
      rw [i_oneCycle]; exact cup_one_right _) p ((compare X A p).hom a)
  have h' := congrArg (gradedBack X A) h
  simp only [gradedBack, GradedMonoid.mk] at h'
  simp only [singularCohomologyCup, singularCohomologyOne, Iso.inv_hom_id_apply]
  exact (eq_of_heq (Sigma.ext_iff.mp h').2).trans (Iso.hom_inv_id_apply (compare X A p) a)

end Unit

end AlgebraicTopology
