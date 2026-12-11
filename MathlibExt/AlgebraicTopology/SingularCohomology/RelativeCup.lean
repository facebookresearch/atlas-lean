/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.RelativeCupTarget
public import MathlibExt.Algebra.Category.Grp.MonoidalPreadditive
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import MathlibExt.Algebra.Homology.GradedPairingHomology
import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.FaceComposition
import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.Crossover
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-!
# Relative cup products on cohomology with two open subspaces

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  Lemma 3.6, pp. 206–207, the relative cup products on pp. 209–210, the relative exterior
  product on p. 218, and the proof of Theorem 3.19, p. 221. Page numbers here are those
  of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct

namespace AlgebraicTopology.RelativeCup

universe u

variable {X : TopCat.{u}} (A B : Set X) {R : Type u} [NonUnitalNonAssocRing R]

abbrev cochains (K : ChainComplex AddCommGrpCat.{u} ℕ) (G : AddCommGrpCat.{u}) :=
  (homCochainComplexFunctor AddCommGrpCat G).obj (op K)

private abbrev absTo (S : Set X) :=
  relativeSingularChainQuotient AddCommGrpCat.{u} singularIntegralCoefficients (TopPair.ofSubset S)

private abbrev readAt {K : ChainComplex AddCommGrpCat.{u} ℕ}
    (f : singularIntegralChainFunctor.obj X ⟶ K) {n : ℕ} (a : K.X n ⟶ AddCommGrpCat.of R)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) : R :=
  a (f.f n ((TopCat.toSSet.obj X).ιChainComplex (R := singularIntegralCoefficients) σ
    (ULift.up (1 : ℤ))))

set_option backward.isDefEq.respectTransparency false in
private lemma read_d {K : ChainComplex AddCommGrpCat.{u} ℕ}
    (f : singularIntegralChainFunctor.obj X ⟶ K)
    {n : ℕ} (a : K.X n ⟶ AddCommGrpCat.of R) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    readAt f ((cochains K (AddCommGrpCat.of R)).d n (n + 1) a) σ =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • readAt f a ((TopCat.toSSet.obj X).δ i σ) := by
  let S := TopCat.toSSet.obj X
  change (AddCommGrpCat.uliftZMultiplesAddEquiv (AddCommGrpCat.of R))
    (S.ιChainComplex σ ≫ f.f (n + 1) ≫ K.d (n + 1) n ≫ a) = _
  rw [← Category.assoc (f.f _), f.comm, Category.assoc, ← Category.assoc]
  erw [S.ιChainComplex_d (R := singularIntegralCoefficients) σ, Preadditive.sum_comp, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Preadditive.zsmul_comp, map_zsmul]
  rfl

open AlexanderWhitney

private lemma castCup {p q n : ℕ} (e : p + q = n)
    (a : (relativeChains A).X p ⟶ AddCommGrpCat.of R)
    (b : (relativeChains B).X q ⟶ AddCommGrpCat.of R) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    readAt (quotient A B)
      (((cochains (smallRelativeChains A B) (AddCommGrpCat.of R)).XIsoOfEq e).hom (cup A B a b)) σ =
      readAt (absTo A) a (frontFace (TopCat.toSSet.obj X) e σ) *
        readAt (absTo B) b (backFace (TopCat.toSSet.obj X) e σ) := by
  subst n
  exact cup_apply_simplex A B a b σ

-- Only the simplex identities matter after expanding the three coboundaries.
private lemma splitFaces (S : SSet.{u}) {p q : ℕ} (α : S _⦋p⦌ → R) (β : S _⦋q⦌ → R)
    (σ : S _⦋p + q + 1⦌) :
    (∑ i : Fin (p + q + 2), (-1 : ℤ) ^ i.val •
      (α (frontFace S (q := q) rfl (S.δ i σ)) * β (backFace S (p := p) rfl (S.δ i σ)))) =
    (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
      (α (S.δ i (frontFace S (q := q) (by omega) σ)) *
        β (backFace S (p := p + 1) (by omega) σ))) +
    (-1 : ℤ) ^ p • ∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val •
      (α (frontFace S (q := q + 1) rfl σ) * β (S.δ j (backFace S (p := p) rfl σ))) := by
  let F (i : Fin (p + q + 2)) :=
    α (frontFace S (q := q) rfl (S.δ i σ)) * β (backFace S (p := p) rfl (S.δ i σ))
  let L (i : Fin (p + 2)) := α (S.δ i (frontFace S (q := q) (by omega) σ)) *
    β (backFace S (p := p + 1) (by omega) σ)
  let M (j : Fin (q + 2)) := α (frontFace S (q := q + 1) rfl σ) *
    β (S.δ j (backFace S (p := p) rfl σ))
  have hL (i : Fin (p + 1)) : F ⟨i.val, by omega⟩ = L i.castSucc := by
    exact congrArg₂ (fun s t => α s * β t)
      (ConcreteCategory.congr_hom (frontFace_comp_delta S p q i.castSucc) σ).symm
      (ConcreteCategory.congr_hom (S.δ_δ₀Iter (n := q) p ⟨i.val, by omega⟩) σ)
  have hM (j : Fin (q + 1)) : F ⟨p + 1 + j.val, by omega⟩ = M j.succ := by
    exact congrArg₂ (fun s t => α s * β t)
      (ConcreteCategory.congr_hom (delta_comp_frontFace S p q j) σ)
      (ConcreteCategory.congr_hom (S.δ_δ₀Iter' (n := q) j.succ p
        ⟨p + 1 + j.val, by omega⟩ (m := p + q) (by omega) (by simp; omega)) σ)
  have hc : L (Fin.last _) = M 0 := by
    exact congrArg₂ (fun s t => α s * β t)
      (ConcreteCategory.congr_hom (frontFace_last_crossover S p q) σ)
      (ConcreteCategory.congr_hom (S.δ₀Iter_succ' (n := q) (m := p + q + 1) p) σ)
  change (∑ i, (-1 : ℤ) ^ i.val • F i) = (∑ i, (-1 : ℤ) ^ i.val • L i) +
    (-1 : ℤ) ^ p • ∑ j, (-1 : ℤ) ^ j.val • M j
  -- The shared face is counted at the end of the left sum and the start of the right.
  let e : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q + 2) := finCongr (by omega)
  rw [← e.sum_comp (fun i => (-1 : ℤ) ^ i.val • F i), Fin.sum_univ_add,
    Fin.sum_univ_castSucc (fun i => (-1 : ℤ) ^ i.val • L i),
    Fin.sum_univ_succ (fun j => (-1 : ℤ) ^ j.val • M j)]
  change (∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val • F ⟨i.val, _⟩) +
    (∑ j : Fin (q + 1), (-1 : ℤ) ^ (p + 1 + j.val) • F ⟨p + 1 + j.val, _⟩) = _
  simp only [hL, hM, hc, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero,
    one_smul, smul_add, Finset.smul_sum, smul_smul, ← pow_add]
  simp only [show ∀ j : ℕ, p + 1 + j = p + (j + 1) by omega, pow_succ (-1 : ℤ) p,
    mul_neg_one, neg_smul]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- **Signed coboundary rule for cup cochains with two supports.** Let $a$ and $b$ be relative
cochains of degrees $p,q$ on a space $X$ relative to subsets $A,B$, respectively. For
coefficients in a possibly nonunital, nonassociative ring, the following identity holds on
chains modulo the sum of the integral singular chains in $A$ and in $B$:
$\delta(a\smile b)=(\delta a)\smile b+(-1)^p a\smile(\delta b)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Lemma 3.6, p. 206 and the relative construction on pp. 209–210, for
associative ring coefficients; the nonassociative cochain identity is derived here. -/
theorem cup_coboundary {p q : ℕ} (a : (relativeChains A).X p ⟶ AddCommGrpCat.of R)
    (b : (relativeChains B).X q ⟶ AddCommGrpCat.of R) :
    let G := AddCommGrpCat.of R
    let K := cochains (smallRelativeChains A B) G
    K.d (p + q) (p + q + 1) (cup A B a b) =
      (K.XIsoOfEq (show (p + 1) + q = p + q + 1 by omega)).hom
          (cup A B ((cochains (relativeChains A) G).d p (p + 1) a) b) +
        (-1 : ℤ) ^ p • (K.XIsoOfEq (show p + (q + 1) = p + q + 1 by omega)).hom
          (cup A B a ((cochains (relativeChains B) G).d q (q + 1) b)) := by
  intro G K
  let S := TopCat.toSSet.obj X
  let l : (p + 1) + q = p + q + 1 := by omega
  let r : p + (q + 1) = p + q + 1 := rfl
  apply smallRelative_ext A B
  intro σ
  change readAt (quotient A B) (K.d _ _ (cup A B a b)) σ =
    readAt (quotient A B) ((K.XIsoOfEq l).hom
      (cup A B ((cochains (relativeChains A) G).d _ _ a) b)) σ +
    (-1 : ℤ) ^ p • readAt (quotient A B) ((K.XIsoOfEq r).hom
      (cup A B a ((cochains (relativeChains B) G).d _ _ b))) σ
  erw [read_d (quotient A B), castCup A B l, castCup A B r, read_d (absTo A), read_d (absTo B),
    Finset.sum_mul, Finset.mul_sum]
  have hc (τ : S _⦋p + q⦌) : readAt (quotient A B) (cup A B a b) τ =
      readAt (absTo A) a (frontFace S (q := q) rfl τ) *
        readAt (absTo B) b (backFace S (p := p) rfl τ) := cup_apply_simplex A B a b τ
  simp_rw [hc, smul_mul_assoc, mul_smul_comm]
  exact splitFaces S (readAt (absTo A) a) (readAt (absTo B) b) σ

private abbrev RC (D : Set X) := cochains (relativeChains D) (AddCommGrpCat.of R)
private abbrev SC := cochains (smallRelativeChains A B) (AddCommGrpCat.of R)

private def biCup (p q : ℕ) : ((relativeChains A).X p ⟶ AddCommGrpCat.of R) →+
    ((relativeChains B).X q ⟶ AddCommGrpCat.of R) →+
      ((smallRelativeChains A B).X (p + q) ⟶ AddCommGrpCat.of R) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (cup A B a) (cup_add_right A B a))
    (fun a a' => AddMonoidHom.ext fun b => cup_add_left A B a a' b)

private def tensorCup (p q : ℕ) : (RC (R := R) A).X p ⊗ (RC (R := R) B).X q ⟶
    (SC (R := R) A B).X (p + q) :=
  let g := biCup (R := R) A B p q
  AddCommGrpCat.ofHom <| TensorProduct.liftAddHom (R := ℤ) g (fun z a b =>
    (congrArg (fun h => h b) (map_zsmul g z a)).trans ((g a).map_zsmul z b).symm)

private def gradedPairing :
    CochainGradedPairing (RC (R := R) A) (RC (R := R) B) (SC (R := R) A B) where
  pair := tensorCup A B
  leibniz p q := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    change (SC A B).d (p + q) (p + q + 1) (cup A B a b) =
      ((SC A B).XIsoOfEq (show (p + 1) + q = p + q + 1 by omega)).hom
        (cup A B ((RC A).d p (p + 1) a) b) +
        (-1 : ℤ) ^ p • ((SC A B).XIsoOfEq (show p + (q + 1) = p + q + 1 by omega)).hom
          (cup A B a ((RC B).d q (q + 1) b))
    exact cup_coboundary A B a b

abbrev relativeH (D : Set X) (G : AddCommGrpCat.{u}) (n : ℕ) :=
  (cochains (relativeChains D) G).homology n

private def compareIso (hA : IsOpen A) (hB : IsOpen B) (G : AddCommGrpCat.{u}) (n : ℕ) :
    relativeH (A ∪ B) G n ≅ (cochains (smallRelativeChains A B) G).homology n :=
  have := isIso_cohomology_comparison A B hA hB G n
  asIso (homologyMap ((homCochainComplexFunctor AddCommGrpCat G).map (comparison A B).op) n)

/-- **Relative cup product of classes for two open subspaces.** Let $A,B$ be open subsets
of a space $X$. For a ring $R$ and degrees $p,q\ge0$, there is a homomorphism
$H^p(X,A;R)\otimes_{\mathbb Z}H^q(X,B;R)\to H^{p+q}(X,A\cup B;R)$. On a pure tensor
it takes the cup product of the two classes, in the indicated order. Neither an identity nor
associativity of the coefficient multiplication is needed for this pairing.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, pp. 209–210, for the relative cup product with associative ring
coefficients; the formulation without associativity is derived here. -/
def cupOnCohomology (hA : IsOpen A) (hB : IsOpen B) (p q : ℕ) :
    relativeH A (AddCommGrpCat.of R) p ⊗ relativeH B (AddCommGrpCat.of R) q ⟶
      relativeH (A ∪ B) (AddCommGrpCat.of R) (p + q) :=
  (gradedPairing (R := R) A B).pairHomology p q ≫ (compareIso A B hA hB _ _).inv

/-- **Representatives of the relative cup product.** Let $A,B$ be open subsets of a space $X$.
For relative cocycles $a,b$ of degrees $p,q$ on $(X,A)$ and $(X,B)$, the product of their
classes in $H^{p+q}(X,A\cup B;R)$ pulls back to the class of the cocycle $a\smile b$ under
the quotient from chains modulo $C_*(A)+C_*(B)$ to chains modulo $C_*(A\cup B)$. Here $C_*$
denotes integral singular chains and $R$ is a possibly nonunital, nonassociative coefficient ring.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, pp. 206–207 and 209–210, for cocycle descent and the small-chain
target with associative coefficients; the coefficient generalization is derived here. -/
theorem cupOnCohomology_representative (hA : IsOpen A) (hB : IsOpen B) {p q : ℕ}
    (a : (cochains (relativeChains A) (AddCommGrpCat.of R)).cycles p)
    (b : (cochains (relativeChains B) (AddCommGrpCat.of R)).cycles q) :
    let G := AddCommGrpCat.of R
    let K := cochains (smallRelativeChains A B) G
    let res := homologyMap ((homCochainComplexFunctor AddCommGrpCat G).map
      (comparison A B).op) (p + q)
    ∃ z : K.cycles (p + q),
      K.iCycles _ z = cup A B ((cochains (relativeChains A) G).iCycles _ a)
        ((cochains (relativeChains B) G).iCycles _ b) ∧
      K.homologyπ _ z = res (cupOnCohomology A B hA hB p q
        ((cochains (relativeChains A) G).homologyπ _ a ⊗ₜ[ℤ]
         (cochains (relativeChains B) G).homologyπ _ b)) := by
  intro G K res
  let P := gradedPairing (R := R) A B
  let e := compareIso A B hA hB G (p + q)
  let t := a ⊗ₜ[ℤ] b
  refine ⟨P.pairCycles p q t, ?_, ?_⟩
  · exact ConcreteCategory.congr_hom (P.pairCycles_i p q) t
  · have he := ConcreteCategory.congr_hom (P.tensor_homologyπ_comp_pairHomology p q) t
    exact he.symm.trans (e.inv_hom_id_apply _).symm

section Local

variable {Y : TopCat.{u}} (x : X) (y : Y)

private abbrev pull {D T : TopCat.{u}} (f : D ⟶ T) (S : Set T) (G : AddCommGrpCat.{u}) :=
  (homCochainComplexFunctor AddCommGrpCat G).map
    ((relativeSingularChainFunctor AddCommGrpCat.{u} singularIntegralCoefficients.{u}).map
      (preimagePairMap f S)).op

private abbrev leftPull (Y : TopCat.{u}) (G : AddCommGrpCat.{u}) :=
  pull (D := TopCat.of (X × Y)) (T := X) (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) {x}ᶜ G
private abbrev rightPull (X : TopCat.{u}) (G : AddCommGrpCat.{u}) :=
  pull (D := TopCat.of (X × Y)) (T := Y) (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) {y}ᶜ G

private def punctureIso (G : AddCommGrpCat.{u}) (n : ℕ) :
    relativeH (awayLeft x Y ∪ awayRight y X) G n ≅
      relativeH (X := TopCat.of (X × Y)) {(x, y)}ᶜ G n :=
  eqToIso (congrArg (fun S : Set (TopCat.of (X × Y)) => relativeH S G n) (away_union x y))

/-- **Local cross product at a pair of closed points.** Let $x$ and $y$ be closed points of
spaces $X$ and $Y$. For a coefficient ring $R$, not necessarily unital or associative, the two
projection pullbacks followed by relative cup product induce the homomorphism
$H^p(X,X\setminus\{x\};R)\otimes_{\mathbb Z} H^q(Y,Y\setminus\{y\};R)\longrightarrow
H^{p+q}(X\times Y,(X\times Y)\setminus\{(x,y)\};R)$ for $p,q\ge0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, pp. 209–210 (open relative cup targets), p. 218 (relative exterior
product for CW pairs) and proof of Theorem 3.19, p. 221 (local coordinate product). The
closed-point formulation with this coefficient generality is derived here. -/
def localCrossOnCohomology (hx : IsClosed ({x} : Set X)) (hy : IsClosed ({y} : Set Y))
    (p q : ℕ) : relativeH {x}ᶜ (AddCommGrpCat.of R) p ⊗ relativeH {y}ᶜ (AddCommGrpCat.of R) q ⟶
      relativeH (X := TopCat.of (X × Y)) {(x, y)}ᶜ (AddCommGrpCat.of R) (p + q) :=
  (homologyMap (leftPull x Y _) p ⊗ₘ homologyMap (rightPull y X _) q) ≫
    cupOnCohomology (awayLeft x Y) (awayRight y X) (hx.isOpen_compl.preimage continuous_fst)
      (hy.isOpen_compl.preimage continuous_snd) p q ≫ (punctureIso x y _ _).hom

-- Transport the small-chain comparison across the equality of the two puncture descriptions.
def localComparison (G : AddCommGrpCat.{u}) (n : ℕ) :
    relativeH (X := TopCat.of (X × Y)) {(x, y)}ᶜ G n ⟶
      (cochains (smallRelativeChains (awayLeft x Y) (awayRight y X)) G).homology n :=
  (punctureIso x y G n).inv ≫ homologyMap ((homCochainComplexFunctor _ G).map
    (comparison (awayLeft x Y) (awayRight y X)).op) n

theorem isIso_localComparison (hx : IsClosed ({x} : Set X)) (hy : IsClosed ({y} : Set Y))
    (G : AddCommGrpCat.{u}) (n : ℕ) : IsIso (localComparison x y G n) := by
  let e := compareIso (awayLeft x Y) (awayRight y X) (hx.isOpen_compl.preimage continuous_fst)
    (hy.isOpen_compl.preimage continuous_snd) G n
  exact inferInstanceAs (IsIso ((punctureIso x y G n).inv ≫ e.hom))

/-- **Cocycles representing the local cross product.** Let $x\in X$ and $y\in Y$ be closed
points, and let $a,b$ be relative cocycles of degrees $p,q$ on the respective punctured pairs
with coefficients in a possibly nonunital, nonassociative ring. Their exterior cochain is a
cocycle on the product modulo chains away from $x$ in the first coordinate and those away
from $y$ in the second. Under the quotient comparison its class is the image of the local
cross product $[a]\times[b]$ relative to the complement of $(x,y)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, pp. 209–210 and 218, for two supports and the projection-pullback
formula. The representative statement for arbitrary closed points and these coefficients
is derived here. -/
theorem localCrossOnCohomology_representative (hx : IsClosed ({x} : Set X))
    (hy : IsClosed ({y} : Set Y)) {p q : ℕ}
    (a : (cochains (relativeChains {x}ᶜ) (AddCommGrpCat.of R)).cycles p)
    (b : (cochains (relativeChains {y}ᶜ) (AddCommGrpCat.of R)).cycles q) :
    let G := AddCommGrpCat.of R
    let K := cochains (smallRelativeChains (awayLeft x Y) (awayRight y X)) G
    ∃ z : K.cycles (p + q),
      K.iCycles _ z = localCross x y ((cochains (relativeChains {x}ᶜ) G).iCycles _ a)
        ((cochains (relativeChains {y}ᶜ) G).iCycles _ b) ∧
      K.homologyπ _ z = localComparison x y G _ (localCrossOnCohomology x y hx hy p q
        ((cochains (relativeChains {x}ᶜ) G).homologyπ _ a ⊗ₜ[ℤ]
         (cochains (relativeChains {y}ᶜ) G).homologyπ _ b)) := by
  intro G K
  let A := awayLeft x Y
  let B := awayRight y X
  let f := leftPull x Y G
  let g := rightPull y X G
  have ha : IsOpen A := hx.isOpen_compl.preimage continuous_fst
  have hb : IsOpen B := hy.isOpen_compl.preimage continuous_snd
  obtain ⟨z, hi, hz⟩ := cupOnCohomology_representative A B ha hb (cyclesMap f p a) (cyclesMap g q b)
  have hf := ConcreteCategory.congr_hom (cyclesMap_i f p) a
  have hg := ConcreteCategory.congr_hom (cyclesMap_i g q) b
  refine ⟨z, hi.trans (congrArg₂ (cup A B) hf hg), ?_⟩
  let F := homologyMap ((homCochainComplexFunctor _ G).map (comparison A B).op) (p + q)
  let P := cupOnCohomology (R := R) A B ha hb p q
  let e := punctureIso x y G (p + q)
  have ef := ConcreteCategory.congr_hom (homologyπ_naturality f p) a
  have eg := ConcreteCategory.congr_hom (homologyπ_naturality g q) b
  refine hz.trans ?_
  change F (P (_ ⊗ₜ[ℤ] _)) = F (e.inv (e.hom (P (_ ⊗ₜ[ℤ] _))))
  rw [e.hom_inv_id_apply]
  exact congrArg (fun t => F (P t)) (congrArg₂ (TensorProduct.tmul ℤ) ef.symm eg.symm)

end Local

end AlgebraicTopology.RelativeCup
