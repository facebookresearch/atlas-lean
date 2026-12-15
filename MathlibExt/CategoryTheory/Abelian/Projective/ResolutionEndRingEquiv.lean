/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparisonConjugation
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionHomEquiv
public import Mathlib.Algebra.Ring.Equiv

/-!
# Endomorphism rings of resolution models

For a projective resolution $P\to X$, the augmentation correspondence gives a ring equivalence
$\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$, where $q$ denotes passage to
homotopy classes. An augmented identity comparison $\phi:P\to Q$ gives $i_\phi\mathcal
E_P(f)i_\phi^{-1}=\mathcal E_Q(f)$ for every object endomorphism $f$. The literal chain
conjugate has the original augmentation base. Addition, multiplication, powers and natural
coefficient actions are retained in the homotopy category.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X : C} (P Q : ProjectiveResolution X)

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. The augmentation correspondence is a ring equivalence;
multiplication is composition.

Source: derived here.
-/
def resolutionEndRingEquiv : End X ≃+* End ((HomotopyCategory.quotient C _).obj P.complex) where
  toEquiv := End.homEquiv.trans ((resolutionHomEquiv P P).trans End.homEquiv.symm)
  map_mul' f g := by
    apply End.ext
    change resolutionHomEquiv P P (f * g).asHom =
      resolutionHomEquiv P P g.asHom ≫ resolutionHomEquiv P P f.asHom
    rw [End.mul_asHom]
    exact resolutionHomEquiv_comp P P P g.asHom f.asHom
  map_add' f g := by
    apply End.ext
    have hs : (f + g).asHom = f.asHom + g.asHom := (End.addEquiv (X := X)).map_add f g
    have ht : (End.of (resolutionHomEquiv P P f.asHom) +
        End.of (resolutionHomEquiv P P g.asHom)).asHom =
      resolutionHomEquiv P P f.asHom + resolutionHomEquiv P P g.asHom :=
      (End.addEquiv (X := (HomotopyCategory.quotient C _).obj P.complex)).map_add _ _
    change resolutionHomEquiv P P (f + g).asHom =
      (End.of (resolutionHomEquiv P P f.asHom) + End.of (resolutionHomEquiv P P g.asHom)).asHom
    rw [hs, ht, resolutionHomEquiv_add]

@[simp] theorem resolutionEndRingEquiv_asHom (f : End X) :
    (resolutionEndRingEquiv P f).asHom = resolutionHomEquiv P P f.asHom := rfl

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. An augmented chain representative $a:P\to P$ of an object
endomorphism $f$ satisfies $\mathcal E_P(f)=q(a)$.

Source: derived here.
-/
theorem resolutionEndRingEquiv_of_hom (f : End X)
    (φ : ProjectiveResolution.Hom P P f.asHom) :
    (resolutionEndRingEquiv P f).asHom = (HomotopyCategory.quotient C _).map φ.hom :=
  resolutionHomEquiv_of_hom P P φ

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. For an object endomorphism $f$, the correspondence is $\mathcal
E_P(f)=q(\lambda_f)$, where $\lambda_f:P\to P$ is its augmented lift.

Source: derived here.
-/
theorem resolutionEndRingEquiv_lift (f : End X) :
    resolutionEndRingEquiv P f =
      (HomotopyCategory.quotient C _).mapEnd (End.of (liftHom f.asHom P P).hom) := by
  apply End.ext
  exact resolutionHomEquiv_apply P P f.asHom

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. For a chain endomorphism $u$, the inverse correspondence reads
$\mathcal E_P^{-1}(q(u))=b_P(u)$, its descended augmentation base.

Source: derived here.
-/
theorem resolutionEndRingEquiv_symm_quotient (u : End P.complex) :
    (resolutionEndRingEquiv P).symm ((HomotopyCategory.quotient C _).mapEnd u) =
      End.of (chainBaseMap P P u.asHom) := by
  apply End.ext
  exact resolutionHomEquiv_symm_quotient P P u.asHom

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. For a resolution $Q\to X$ and augmented identity comparison
$\phi:P\to Q$ with homotopy equivalence $e_\phi$, the literal chain transport is
$c_\phi(u)=e_\phi u e_\phi^{-1}$.

Source: derived here.
-/
def comparisonConjugateEnd (φ : ProjectiveResolution.Hom P Q (𝟙 X)) (u : End P.complex) :
    End Q.complex :=
  End.of ((comparisonEquivOfHom P Q φ).inv ≫ u.asHom ≫ (comparisonEquivOfHom P Q φ).hom)

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. For a resolution $Q\to X$, augmented identity comparison $\phi$
with homotopy equivalence $e_\phi$, and literal transport $c_\phi(u)=e_\phi u e_\phi^{-1}$,
augmentation descent satisfies $b_Q(c_\phi(u))=b_P(u)$.

Source: derived here.
-/
theorem comparisonConjugateEnd_base (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (u : End P.complex) :
    chainBaseMap Q Q (comparisonConjugateEnd P Q φ u).asHom = chainBaseMap P P u.asHom := by
  have hi : chainBaseMap Q P (comparisonEquivOfHom P Q φ).inv = 𝟙 X := by
    simpa only [comparisonEquivOfHom_inv, liftHom_hom] using
      chainBaseMap_of_hom Q P (liftHom (𝟙 X) Q P)
  have hh : chainBaseMap P Q (comparisonEquivOfHom P Q φ).hom = 𝟙 X := by
    rw [comparisonEquivOfHom_hom]
    exact chainBaseMap_of_hom P Q φ
  change chainBaseMap Q Q
    ((comparisonEquivOfHom P Q φ).inv ≫ u.asHom ≫ (comparisonEquivOfHom P Q φ).hom) = _
  rw [chainBaseMap_comp, chainBaseMap_comp, hi, hh, Category.comp_id, Category.id_comp]

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. For a resolution $Q\to X$ and augmented identity comparison $\phi$,
let $i_\phi=q(e_\phi)$. Then $q(e_\phi u e_\phi^{-1})=i_\phi q(u)i_\phi^{-1}$.

Source: derived here.
-/
theorem comparisonConjugateEnd_quotient (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (u : End P.complex) :
    (HomotopyCategory.quotient C _).mapEnd (comparisonConjugateEnd P Q φ u) =
      (comparisonIsoOfHom P Q φ).conj ((HomotopyCategory.quotient C _).mapEnd u) := by
  apply End.ext
  rw [Iso.conj_apply_asHom]
  change (HomotopyCategory.quotient C _).map
      ((comparisonEquivOfHom P Q φ).inv ≫ u.asHom ≫ (comparisonEquivOfHom P Q φ).hom) =
    (HomotopyCategory.quotient C _).map (comparisonEquivOfHom P Q φ).inv ≫
      (HomotopyCategory.quotient C _).map u.asHom ≫
      (HomotopyCategory.quotient C _).map (comparisonEquivOfHom P Q φ).hom
  rw [(HomotopyCategory.quotient C _).map_comp, (HomotopyCategory.quotient C _).map_comp]

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. For a resolution $Q\to X$, augmented identity comparison $\phi$
with homotopy equivalence $e_\phi$ and a chain endomorphism $u$, one has $q(e_\phi u
e_\phi^{-1})=\mathcal E_Q(b_P(u))$.

Source: derived here.
-/
theorem comparisonConjugateEnd_intrinsic (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (u : End P.complex) :
    (HomotopyCategory.quotient C _).mapEnd (comparisonConjugateEnd P Q φ u) =
      resolutionEndRingEquiv Q (End.of (chainBaseMap P P u.asHom)) := by
  calc
    (HomotopyCategory.quotient C _).mapEnd (comparisonConjugateEnd P Q φ u) =
        resolutionEndRingEquiv Q ((resolutionEndRingEquiv Q).symm
          ((HomotopyCategory.quotient C _).mapEnd (comparisonConjugateEnd P Q φ u))) :=
      (Equiv.apply_symm_apply (resolutionEndRingEquiv Q).toEquiv _).symm
    _ = resolutionEndRingEquiv Q (End.of (chainBaseMap P P u.asHom)) := by
      rw [resolutionEndRingEquiv_symm_quotient, comparisonConjugateEnd_base]

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. For a resolution $Q\to X$ and comparison isomorphism
$i_\phi:qP\cong qQ$ of an augmented identity map, every object endomorphism satisfies
$i_\phi\mathcal E_P(f)i_\phi^{-1}=\mathcal E_Q(f)$.

Source: derived here.
-/
theorem comparisonIsoOfHom_endRing (φ : ProjectiveResolution.Hom P Q (𝟙 X)) (f : End X) :
    (comparisonIsoOfHom P Q φ).conj (resolutionEndRingEquiv P f) = resolutionEndRingEquiv Q f := by
  rw [resolutionEndRingEquiv_lift P f, ← comparisonConjugateEnd_quotient,
    comparisonConjugateEnd_intrinsic]
  simpa only [chainBaseMap_of_hom] using
    (rfl : resolutionEndRingEquiv Q (End.of f.asHom) = resolutionEndRingEquiv Q f)

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. For a resolution $Q\to X$ and comparison isomorphism
$i_\phi:qP\cong qQ$ of an augmented identity map, conjugation sends $\mathcal E_P(f)\mathcal
E_P(g)$ to $\mathcal E_Q(f)\mathcal E_Q(g)$.

Source: derived here.
-/
theorem comparisonIsoOfHom_endRing_mul (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (f g : End X) :
    (comparisonIsoOfHom P Q φ).conj (resolutionEndRingEquiv P f * resolutionEndRingEquiv P g) =
      resolutionEndRingEquiv Q f * resolutionEndRingEquiv Q g := by
  rw [map_mul, comparisonIsoOfHom_endRing, comparisonIsoOfHom_endRing]

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. For a resolution $Q\to X$ and comparison isomorphism
$i_\phi:qP\cong qQ$ of an augmented identity map, conjugation sends $\mathcal E_P(f)+\mathcal
E_P(g)$ to $\mathcal E_Q(f)+\mathcal E_Q(g)$.

Source: derived here.
-/
theorem comparisonIsoOfHom_endRing_add (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (f g : End X) :
    (comparisonIsoOfHom P Q φ).conj (resolutionEndRingEquiv P f + resolutionEndRingEquiv P g) =
      resolutionEndRingEquiv Q f + resolutionEndRingEquiv Q g := by
  rw [← (resolutionEndRingEquiv P).map_add, comparisonIsoOfHom_endRing,
    (resolutionEndRingEquiv Q).map_add]

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. For a resolution $Q\to X$ and comparison isomorphism
$i_\phi:qP\cong qQ$ of an augmented identity map, every object endomorphism and natural power
satisfy $i_\phi\mathcal E_P(f)^ki_\phi^{-1}=\mathcal E_Q(f)^k$.

Source: derived here.
-/
theorem comparisonIsoOfHom_endRing_pow (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (f : End X) (k : ℕ) :
    (comparisonIsoOfHom P Q φ).conj (resolutionEndRingEquiv P f ^ k) =
      resolutionEndRingEquiv Q f ^ k := by
  rw [Iso.conj_pow, comparisonIsoOfHom_endRing]

/-- Let $P\to X$ be a projective resolution in an abelian category. Write $q$ for passage to
homotopy classes and $\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ for
augmentation correspondence. For a natural identity endomorphism $\rho$ and its componentwise
action $\Theta_P(\rho)$, the factorization is $q(\Theta_P(\rho))=\mathcal E_P(\rho_X)$.

Source: derived here.
-/
theorem resolutionEndRingEquiv_originalEnd (τ : End (𝟭 C)) :
    (HomotopyCategory.quotient C _).mapEnd (originalEndMap P τ) =
      resolutionEndRingEquiv P (End.of (τ.asHom.app X)) := by
  apply End.ext
  change (HomotopyCategory.quotient C _).map (originalEndHom P τ.asHom).hom =
    resolutionHomEquiv P P (τ.asHom.app X)
  exact (resolutionHomEquiv_of_hom P P (originalEndHom P τ.asHom)).symm

end CategoryTheory.ProjectiveResolution
