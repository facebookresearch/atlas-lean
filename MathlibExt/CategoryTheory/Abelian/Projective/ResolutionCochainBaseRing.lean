/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionEndRingEquiv
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionHomLinear

/-!
# Augmentation rings and transported endomorphisms

For a projective resolution $P\to X$, every chain endomorphism descends through augmentation to
an endomorphism of $X$. This defines a ring map $b_P:\operatorname{End}(P)\to
\operatorname{End}(X)$, factoring through the inverse homotopy-model correspondence. Two
augmented identity comparisons $\phi:P\to Q$ and $\psi:Q\to P$ give the literal transport
$c(u)=\phi u\psi$, with $b_Q(c(u))=b_P(u)$. Its products and powers have the same augmentation
values as transported products and powers, giving comparison homotopies.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- Let $P\to X$ be a projective resolution in an abelian category and let
$b_P:\operatorname{End}(P)\to\operatorname{End}(X)$ denote descent through its augmentation. For
a projective resolution $Q\to Y$ and chain maps $u,v:P\to Q$, their descended object maps
$b_{P,Q}(u),b_{P,Q}(v)$ are equal exactly when $u$ and $v$ are chain-homotopic.

Source: derived here.
-/
theorem chainBaseMap_eq_iff_homotopy (u v : P.complex ⟶ Q.complex) :
    chainBaseMap P Q u = chainBaseMap P Q v ↔ Nonempty (Homotopy u v) := by
  constructor
  · intro h
    let φ := homOfChainMap P Q u
    let ψ := (homOfChainMap P Q v).cast h.symm
    exact ⟨liftHomotopy (chainBaseMap P Q u) u v φ.hom_comp_π ψ.hom_comp_π⟩
  · rintro ⟨h⟩
    exact chainBaseMap_eq_of_homotopy P Q h

/-- Let $P\to X$ be a projective resolution in an abelian category and let
$b_P:\operatorname{End}(P)\to\operatorname{End}(X)$ denote descent through its augmentation.
Augmentation descent $u\mapsto b_P(u)$ is a ring homomorphism, with multiplication given by
composition.

Source: derived here.
-/
def cochainBaseEndRingHom : End P.complex →+* End X where
  toFun u := End.of (chainBaseMap P P u.asHom)
  map_one' := by
    apply End.ext
    exact chainBaseMap_id P
  map_mul' u v := by
    apply End.ext
    change chainBaseMap P P (u * v).asHom =
      chainBaseMap P P v.asHom ≫ chainBaseMap P P u.asHom
    rw [End.mul_asHom]
    exact chainBaseMap_comp P P P v.asHom u.asHom
  map_zero' := by
    apply End.ext
    have h : (0 : End P.complex).asHom = 0 := (End.addEquiv (X := P.complex)).map_zero
    have hx : (0 : End X).asHom = 0 := (End.addEquiv (X := X)).map_zero
    change chainBaseMap P P (0 : End P.complex).asHom = (0 : End X).asHom
    rw [h, hx, chainBaseMap_zero]
  map_add' u v := by
    apply End.ext
    have h : (u + v).asHom = u.asHom + v.asHom := (End.addEquiv (X := P.complex)).map_add u v
    have hx : (End.of (chainBaseMap P P u.asHom) + End.of (chainBaseMap P P v.asHom)).asHom =
        chainBaseMap P P u.asHom + chainBaseMap P P v.asHom :=
      (End.addEquiv (X := X)).map_add _ _
    change chainBaseMap P P (u + v).asHom =
      (End.of (chainBaseMap P P u.asHom) + End.of (chainBaseMap P P v.asHom)).asHom
    rw [h, hx, chainBaseMap_add]

@[simp] theorem cochainBaseEndRingHom_asHom (u : End P.complex) :
    (cochainBaseEndRingHom P u).asHom = chainBaseMap P P u.asHom := rfl

/-- Let $P\to X$ be a projective resolution in an abelian category and let
$b_P:\operatorname{End}(P)\to\operatorname{End}(X)$ denote descent through its augmentation. If
$\mathcal E_P:\operatorname{End}(X)\cong\operatorname{End}(qP)$ is augmentation correspondence,
then $b_P(u)=\mathcal E_P^{-1}(q(u))$. Here $q$ denotes passage to homotopy classes.

Source: derived here.
-/
theorem cochainBaseEndRingHom_factor (u : End P.complex) :
    cochainBaseEndRingHom P u =
      (resolutionEndRingEquiv P).symm ((HomotopyCategory.quotient C _).mapEnd u) :=
  (resolutionEndRingEquiv_symm_quotient P u).symm

variable {Y} (Q : ProjectiveResolution X)

/-- Let $P\to X$ be a projective resolution in an abelian category and let
$b_P:\operatorname{End}(P)\to\operatorname{End}(X)$ denote descent through its augmentation. For
a resolution $Q\to X$ and augmented identity comparisons $\phi:P\to Q$, $\psi:Q\to P$, literal
transport is $c(u)=\phi u\psi$.

Source: derived here.
-/
def comparisonConjugateEndOfHoms (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ : ProjectiveResolution.Hom Q P (𝟙 X)) (u : End P.complex) : End Q.complex :=
  End.of (ψ.hom ≫ u.asHom ≫ φ.hom)

/-- Let $P\to X$ be a projective resolution in an abelian category and let
$b_P:\operatorname{End}(P)\to\operatorname{End}(X)$ denote descent through its augmentation. For
a resolution $Q\to X$ and augmented identity comparisons $\phi,\psi$ in both directions,
$c(u)=\phi u\psi$ satisfies $b_Q(c(u))=b_P(u)$.

Source: derived here.
-/
theorem comparisonConjugateEndOfHoms_base (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ : ProjectiveResolution.Hom Q P (𝟙 X)) (u : End P.complex) :
    cochainBaseEndRingHom Q (comparisonConjugateEndOfHoms P Q φ ψ u) =
      cochainBaseEndRingHom P u := by
  apply End.ext
  change chainBaseMap Q Q (ψ.hom ≫ u.asHom ≫ φ.hom) = chainBaseMap P P u.asHom
  rw [chainBaseMap_comp, chainBaseMap_comp, chainBaseMap_of_hom, chainBaseMap_of_hom,
    Category.comp_id, Category.id_comp]

/-- Let $P\to X$ be a projective resolution in an abelian category and let
$b_P:\operatorname{End}(P)\to\operatorname{End}(X)$ denote descent through its augmentation. For
a resolution $Q\to X$, augmented identity comparisons and $c(u)=\phi u\psi$, every natural $k$
satisfies $b_Q(c(u^k))=b_Q(c(u)^k)$.

Source: derived here.
-/
theorem comparisonConjugateEndOfHoms_pow_base (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ : ProjectiveResolution.Hom Q P (𝟙 X)) (u : End P.complex) (k : ℕ) :
    cochainBaseEndRingHom Q (comparisonConjugateEndOfHoms P Q φ ψ (u ^ k)) =
      cochainBaseEndRingHom Q ((comparisonConjugateEndOfHoms P Q φ ψ u) ^ k) := by
  rw [comparisonConjugateEndOfHoms_base, (cochainBaseEndRingHom Q).map_pow,
    comparisonConjugateEndOfHoms_base, (cochainBaseEndRingHom P).map_pow]

/-- Let $P\to X$ be a projective resolution in an abelian category and let
$b_P:\operatorname{End}(P)\to\operatorname{End}(X)$ denote descent through its augmentation. For
a resolution $Q\to X$, augmented identity comparisons and $c(u)=\phi u\psi$, products satisfy
$b_Q(c(uv))=b_Q(c(u)c(v))$.

Source: derived here.
-/
theorem comparisonConjugateEndOfHoms_mul_base (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ : ProjectiveResolution.Hom Q P (𝟙 X)) (u v : End P.complex) :
    cochainBaseEndRingHom Q (comparisonConjugateEndOfHoms P Q φ ψ (u * v)) =
      cochainBaseEndRingHom Q
        (comparisonConjugateEndOfHoms P Q φ ψ u * comparisonConjugateEndOfHoms P Q φ ψ v) := by
  rw [comparisonConjugateEndOfHoms_base, (cochainBaseEndRingHom Q).map_mul,
    comparisonConjugateEndOfHoms_base, comparisonConjugateEndOfHoms_base,
    (cochainBaseEndRingHom P).map_mul]

/-- Let $P\to X$ be a projective resolution in an abelian category and let
$b_P:\operatorname{End}(P)\to\operatorname{End}(X)$ denote descent through its augmentation. For
a resolution $Q\to X$, augmented identity comparisons and $c(u)=\phi u\psi$, the actual chain
maps satisfy $c(u^k)\simeq c(u)^k$ for every natural $k$.

Source: derived here.
-/
def comparisonConjugateEndOfHoms_powHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ : ProjectiveResolution.Hom Q P (𝟙 X)) (u : End P.complex) (k : ℕ) :
    Homotopy (comparisonConjugateEndOfHoms P Q φ ψ (u ^ k)).asHom
      ((comparisonConjugateEndOfHoms P Q φ ψ u) ^ k).asHom := by
  have h := congrArg End.asHom (comparisonConjugateEndOfHoms_pow_base P Q φ ψ u k)
  have hb : chainBaseMap Q Q (comparisonConjugateEndOfHoms P Q φ ψ (u ^ k)).asHom =
      chainBaseMap Q Q ((comparisonConjugateEndOfHoms P Q φ ψ u) ^ k).asHom := h
  let φ₁ := homOfChainMap Q Q (comparisonConjugateEndOfHoms P Q φ ψ (u ^ k)).asHom
  let φ₂ := (homOfChainMap Q Q ((comparisonConjugateEndOfHoms P Q φ ψ u) ^ k).asHom).cast hb.symm
  exact liftHomotopy _ _ _ φ₁.hom_comp_π φ₂.hom_comp_π

/-- Let $P\to X$ be a projective resolution in an abelian category and let
$b_P:\operatorname{End}(P)\to\operatorname{End}(X)$ denote descent through its augmentation. For
a resolution $Q\to X$, augmented identity comparisons and $c(u)=\phi u\psi$, the actual chain
maps satisfy $c(uv)\simeq c(u)c(v)$.

Source: derived here.
-/
def comparisonConjugateEndOfHoms_mulHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ : ProjectiveResolution.Hom Q P (𝟙 X)) (u v : End P.complex) :
    Homotopy (comparisonConjugateEndOfHoms P Q φ ψ (u * v)).asHom
      (comparisonConjugateEndOfHoms P Q φ ψ u * comparisonConjugateEndOfHoms P Q φ ψ v).asHom := by
  have h := congrArg End.asHom (comparisonConjugateEndOfHoms_mul_base P Q φ ψ u v)
  let φ₁ := homOfChainMap Q Q (comparisonConjugateEndOfHoms P Q φ ψ (u * v)).asHom
  let φ₂ := (homOfChainMap Q Q
    (comparisonConjugateEndOfHoms P Q φ ψ u * comparisonConjugateEndOfHoms P Q φ ψ v).asHom).cast h.symm
  exact liftHomotopy _ _ _ φ₁.hom_comp_π φ₂.hom_comp_π

end CategoryTheory.ProjectiveResolution
