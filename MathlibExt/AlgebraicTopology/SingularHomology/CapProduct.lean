/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.CapBoundary
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerGrading
public import MathlibExt.Algebra.Homology.LinearHomCochainComplex
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import MathlibExt.Algebra.Homology.CochainChainGradedPairingHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# The singular cap product on homology classes

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  pp. 239–240 (the cap product on chains and its descent). Page numbers here are those
  of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex MonoidalCategory
open scoped TensorProduct

universe u

namespace AlgebraicTopology.SingularCap

variable {X : TopCat.{u}} {R : Type u} [CommRing R] {p q : ℕ}

local notation "A" => ModuleCat.of R R
local notation "C" => SSet.chainComplex (TopCat.toSSet.obj X) A
local notation "D" => Functor.obj (linearHomCochainComplexFunctor R (ModuleCat R) A) (op C)

private abbrev capN (a : (C).X p ⟶ A) {k q : ℕ} (h : p + q = k) : (C).X k ⟶ (C).X q :=
  cap a k q (by exact_mod_cast h)

private lemma cast_comp_capN (a : (C).X p ⟶ A) {n k : ℕ} (e : n = k) (h : p + q = n) :
    ((C).XIsoOfEq e).inv ≫ capN a h = capN a (h.trans e) := by
  subst k
  simp

private def capLinear (p q : ℕ) : (D).X p →ₗ[R] (C).X (p + q) →ₗ[R] (C).X q where
  toFun a := (capN a (q := q) rfl).hom
  map_add' a b := by
    exact congrArg ModuleCat.Hom.hom (cap_add a b ((p + q : ℕ) : ℤ) q (by omega))
  map_smul' t a := by
    exact congrArg ModuleCat.Hom.hom (cap_smul t a ((p + q : ℕ) : ℤ) q (by omega))

private lemma boundary_succ (a : (C).X p ⟶ A) (q : ℕ) :
    capN a (q := q + 1) rfl ≫ (C).d (q + 1) q = ((-1 : ℤ) ^ p) •
      ((C).d (p + (q + 1)) (p + q) ≫ capN a (q := q) rfl -
        capN ((C).d (p + 1) p ≫ a) (show p + 1 + q = p + (q + 1) by omega)) := by
  let n : ℤ := (p : ℤ) + (q + 1 : ℕ)
  have aux (m j : ℤ) (hm : n - 1 = m) (hj : ((q + 1 : ℕ) : ℤ) - 1 = j) :
      cap a n (q + 1 : ℕ) rfl ≫ extend.d C (some (q + 1)) j.toNat? = ((-1 : ℤ) ^ p) •
        (extend.d C n.toNat? m.toNat? ≫ cap a m j (by dsimp [n] at *; omega) -
          cap ((C).d (p + 1) p ≫ a) n j (by dsimp [n] at *; omega)) := by
    subst m
    subst j
    exact cap_boundary a (q + 1)
  exact aux (p + q : ℕ) q (by dsimp [n]; omega) (by omega)

variable (X R) in
private def pairing :
    CochainChainGradedPairing D C C where
  pair p q := ModuleCat.ofHom <| TensorProduct.lift (capLinear p q)
  boundary p q := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a c
    let hdeg : (p + 1) + q = p + (q + 1) := by omega
    let b := (C).d (p + 1) p ≫ a
    have h := boundary_succ a q
    rw [← cast_comp_capN b hdeg rfl] at h
    exact ConcreteCategory.congr_hom h c

variable (X R) in
/-- **Cap product of singular homology and cohomology classes.** Let $X$ be a space and $R$
a commutative ring with identity. For $p,q\ge 0$, capping is an $R$-bilinear map
$H_{p+q}(X;R)\times H^p(X;R)\to H_q(X;R)$. It sends a cycle class and a cocycle class to
the class of their chain-level cap product.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 239–240, descent of the cap product. -/
def homologyCap (p q : ℕ) :
    (C).homology (p + q) →ₗ[R] (D).homology p →ₗ[R] (C).homology q :=
  (TensorProduct.curry ((pairing X R).pairHomology p q).hom).flip

/-- **Representatives for the singular cap product.** If $z$ is a singular $(p+q)$-cycle
and $a$ is a singular $p$-cocycle of a space $X$ with coefficients in a commutative ring $R$
with identity, then $z\frown a$ is a $q$-cycle representing $[z]\frown[a]$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 240, following the boundary formula. -/
theorem homologyCap_representative (z : (C).cycles (p + q)) (a : (D).cycles p) :
    ∃ w : (C).cycles q,
      ((C).iCycles q).hom w = (cap (((D).iCycles p).hom a) (p + q : ℕ) q (by omega)).hom
        (((C).iCycles (p + q)).hom z) ∧
      ((C).homologyπ q).hom w = homologyCap X R p q (((C).homologyπ (p + q)).hom z)
        (((D).homologyπ p).hom a) := by
  let P := pairing X R
  refine ⟨(P.pairCycles p q).hom (a ⊗ₜ[R] z), ?_, ?_⟩
  · exact ConcreteCategory.congr_hom (P.pairCycles_i p q) (a ⊗ₜ[R] z)
  · exact (ConcreteCategory.congr_hom (P.tensor_homologyπ_comp_pairHomology p q) (a ⊗ₜ[R] z)).symm

variable (X R) in
/-- **Singular cap product in difference degree.** For a space $X$ and a commutative ring $R$
with identity, the cap product defines an $R$-bilinear map
$H_k(X;R)\times H^p(X;R)\to H_j(X;R)$ for $k,p\ge 0$ and $j=k-p$. If $j\ge 0$, the map on
classes is induced by the chain-level cap product. If $k<p$, the target homology is zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 239–240, for $k\ge p$; below this range we use ordinary homology
extended by zero. -/
def homologyCapOfDegree (p k : ℕ) (j : ℤ) (h : (p : ℤ) + j = k) :
    (C).homology k →ₗ[R] (D).homology p →ₗ[R]
      (singularHomologyIntFunctor (ModuleCat R) A j).obj X := by
  cases j with
  | negSucc => exact 0
  | ofNat q =>
    change (p : ℤ) + (q : ℤ) = (k : ℤ) at h
    have hk : p + q = k := by exact_mod_cast h
    subst k
    exact (homologyCap X R p q).compr₂
      (((singularHomologyNatToIntIso (ModuleCat R) A q).app X).inv.hom)

lemma homologyCapOfDegree_ofNat (p q : ℕ) (x : (C).homology (p + q)) (a : (D).homology p) :
    (((singularHomologyNatToIntIso (ModuleCat R) A q).app X).hom.hom
      (homologyCapOfDegree X R p (p + q) q (by omega) x a)) = homologyCap X R p q x a := by
  change (((singularHomologyNatToIntIso (ModuleCat R) A q).app X).hom.hom
    (((singularHomologyNatToIntIso (ModuleCat R) A q).app X).inv.hom (homologyCap X R p q x a))) = _
  exact Iso.inv_hom_id_apply ..

lemma homologyCapOfDegree_of_lt {p k : ℕ} (h : k < p) :
    homologyCapOfDegree X R p k ((k : ℤ) - p) (by omega) = 0 := by
  let j : ℤ := (k : ℤ) - p
  have hz := isZero_singularHomologyIntFunctor_of_neg (ModuleCat R) A j (by dsimp [j]; omega) X
  let : Subsingleton ((singularHomologyIntFunctor (ModuleCat R) A j).obj X) :=
    ModuleCat.isZero_iff_subsingleton.mp hz
  ext x a
  exact Subsingleton.elim (α := (singularHomologyIntFunctor (ModuleCat R) A j).obj X) _ _

end AlgebraicTopology.SingularCap
