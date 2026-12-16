/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionEndRingEquiv

/-!
# Homotopies for conjugated products and powers

Let $P,Q\to X$ be projective resolutions and $e_\phi$ the homotopy equivalence of an augmented
identity comparison. For $c(u)=e_\phi u e_\phi^{-1}$, categorical conjugation gives
$q(c(uv))=q(c(u)c(v))$ and $q(c(u^k))=q(c(u)^k)$. These equalities give chain homotopies between
the actual transported products and powers.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X : C} (P Q : ProjectiveResolution X)

/-- Let $P,Q\to X$ be projective resolutions in an abelian category, $\phi:P\to Q$ augmented over
identity, and $c(u)=e_\phi u e_\phi^{-1}$ its homotopy-equivalence transport. For chain
endomorphisms $u,v$, passage to homotopy classes gives $q(c(uv))=q(c(u)c(v))$.

Source: derived here.
-/
theorem comparisonConjugateEnd_mul_quotient (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (u v : End P.complex) :
    (HomotopyCategory.quotient C _).mapEnd (comparisonConjugateEnd P Q φ (u * v)) =
      (HomotopyCategory.quotient C _).mapEnd
        (comparisonConjugateEnd P Q φ u * comparisonConjugateEnd P Q φ v) := by
  calc
    (HomotopyCategory.quotient C _).mapEnd (comparisonConjugateEnd P Q φ (u * v)) =
        (comparisonIsoOfHom P Q φ).conj ((HomotopyCategory.quotient C _).mapEnd (u * v)) :=
      comparisonConjugateEnd_quotient P Q φ (u * v)
    _ = (comparisonIsoOfHom P Q φ).conj
          ((HomotopyCategory.quotient C _).mapEnd u * (HomotopyCategory.quotient C _).mapEnd v) := by
      rw [((HomotopyCategory.quotient C _).mapEnd (X := P.complex)).map_mul]
    _ = (comparisonIsoOfHom P Q φ).conj ((HomotopyCategory.quotient C _).mapEnd u) *
          (comparisonIsoOfHom P Q φ).conj ((HomotopyCategory.quotient C _).mapEnd v) :=
      (comparisonIsoOfHom P Q φ).conj.map_mul _ _
    _ = (HomotopyCategory.quotient C _).mapEnd (comparisonConjugateEnd P Q φ u) *
          (HomotopyCategory.quotient C _).mapEnd (comparisonConjugateEnd P Q φ v) := by
      rw [← comparisonConjugateEnd_quotient, ← comparisonConjugateEnd_quotient]
    _ = (HomotopyCategory.quotient C _).mapEnd
          (comparisonConjugateEnd P Q φ u * comparisonConjugateEnd P Q φ v) :=
      (((HomotopyCategory.quotient C _).mapEnd (X := Q.complex)).map_mul _ _).symm

/-- Let $P,Q\to X$ be projective resolutions in an abelian category, $\phi:P\to Q$ augmented over
identity, and $c(u)=e_\phi u e_\phi^{-1}$ its homotopy-equivalence transport. For chain
endomorphisms $u,v$, the actual chain maps satisfy $c(uv)\simeq c(u)c(v)$.

Source: derived here.
-/
def comparisonConjugateEnd_mulHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (u v : End P.complex) :
    Homotopy (comparisonConjugateEnd P Q φ (u * v)).asHom
      (comparisonConjugateEnd P Q φ u * comparisonConjugateEnd P Q φ v).asHom :=
  HomotopyCategory.homotopyOfEq _ _
    (congrArg End.asHom (comparisonConjugateEnd_mul_quotient P Q φ u v))

/-- Let $P,Q\to X$ be projective resolutions in an abelian category, $\phi:P\to Q$ augmented over
identity, and $c(u)=e_\phi u e_\phi^{-1}$ its homotopy-equivalence transport. For a chain
endomorphism $u$ and every natural $k$, passage to homotopy classes gives $q(c(u^k))=q(c(u)^k)$.

Source: derived here.
-/
theorem comparisonConjugateEnd_pow_quotient (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (u : End P.complex) (k : ℕ) :
    (HomotopyCategory.quotient C _).mapEnd (comparisonConjugateEnd P Q φ (u ^ k)) =
      (HomotopyCategory.quotient C _).mapEnd ((comparisonConjugateEnd P Q φ u) ^ k) := by
  calc
    (HomotopyCategory.quotient C _).mapEnd (comparisonConjugateEnd P Q φ (u ^ k)) =
        (comparisonIsoOfHom P Q φ).conj ((HomotopyCategory.quotient C _).mapEnd (u ^ k)) :=
      comparisonConjugateEnd_quotient P Q φ (u ^ k)
    _ = (comparisonIsoOfHom P Q φ).conj ((HomotopyCategory.quotient C _).mapEnd u ^ k) := by
      rw [((HomotopyCategory.quotient C _).mapEnd (X := P.complex)).map_pow]
    _ = (comparisonIsoOfHom P Q φ).conj ((HomotopyCategory.quotient C _).mapEnd u) ^ k :=
      (comparisonIsoOfHom P Q φ).conj_pow _ _
    _ = ((HomotopyCategory.quotient C _).mapEnd (comparisonConjugateEnd P Q φ u)) ^ k := by
      rw [← comparisonConjugateEnd_quotient]
    _ = (HomotopyCategory.quotient C _).mapEnd ((comparisonConjugateEnd P Q φ u) ^ k) :=
      (((HomotopyCategory.quotient C _).mapEnd (X := Q.complex)).map_pow _ _).symm

/-- Let $P,Q\to X$ be projective resolutions in an abelian category, $\phi:P\to Q$ augmented over
identity, and $c(u)=e_\phi u e_\phi^{-1}$ its homotopy-equivalence transport. For a chain
endomorphism $u$ and every natural $k$, the actual chain maps satisfy $c(u^k)\simeq c(u)^k$.

Source: derived here.
-/
def comparisonConjugateEnd_powHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (u : End P.complex) (k : ℕ) :
    Homotopy (comparisonConjugateEnd P Q φ (u ^ k)).asHom
      ((comparisonConjugateEnd P Q φ u) ^ k).asHom :=
  HomotopyCategory.homotopyOfEq _ _
    (congrArg End.asHom (comparisonConjugateEnd_pow_quotient P Q φ u k))

end CategoryTheory.ProjectiveResolution
