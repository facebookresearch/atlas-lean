/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ExactFunctorHomologySequenceBoundary
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit

/-!
# Original identity-cone connecting isomorphisms

The native rotated mapping-cone sequence is degreewise split. For the identity
map its middle complex has the native contracting homotopy. The original
ordinary connecting morphism is consequently invertible in every degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- **The original rotated mapping-cone sequence.**

For \(a:X\to Y\), the native short complex is
\(Y\to\operatorname{Cone}(a)\to X[1]\).

Source: derived here.
-/
abbrev originalConeSequence {X Y : CochainComplex C ℤ} (a : X ⟶ Y) :
    ShortComplex (CochainComplex C ℤ) :=
  mappingCone.triangleRotateShortComplex a

/-- **The original cone sequence is short exact.**

For every original \(a:X\to Y\), native degreewise splitting makes
\(0\to Y\to\operatorname{Cone}(a)\to X[1]\to0\) an ordinary short exact sequence.

Source: derived here.
-/
def originalConeSequence_shortExact {X Y : CochainComplex C ℤ} (a : X ⟶ Y) :
    (originalConeSequence a).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (mappingCone.triangleRotateShortComplexSplitting a n).shortExact)

/-- **Ordinary homology of the original identity cone is zero.**

For every \(X\) and integer \(n\), \(H^n(\operatorname{Cone}(1_X))=0\).

Source: derived here.
-/
theorem originalIdentityCone_homology_isZero (X : CochainComplex C ℤ) (n : ℤ) :
    IsZero ((mappingCone (𝟙 X)).homology n) := by
  rw [IsZero.iff_id_eq_zero]
  have h := (mappingCone.homotopyToZeroOfId X).homologyMap_eq n
  simpa only [homologyMap_id, homologyMap_zero] using h

/-- **Original identity-cone boundary is invertible.**

For the actual identity-cone sequence and every integer \(n\), its native
\(\delta:H^n(X[1])\to H^{n+1}(X)\) is an isomorphism.

Source: derived here.
-/
theorem originalIdentityCone_delta_isIso (X : CochainComplex C ℤ) (n : ℤ) :
    IsIso ((originalConeSequence_shortExact (𝟙 X)).δ n (n + 1) rfl) :=
  (originalConeSequence_shortExact (𝟙 X)).isIso_δ n (n + 1) rfl
    (originalIdentityCone_homology_isZero X n)
    (originalIdentityCone_homology_isZero X (n + 1))

/-- **The actual original identity-cone homology isomorphism.**

The native boundary gives
\(H^n(X[1])\simeq H^{n+1}(X)\), with exactly the original connecting map.

Source: derived here.
-/
def originalIdentityCone_deltaIso (X : CochainComplex C ℤ) (n : ℤ) :
    (originalConeSequence (𝟙 X)).X₃.homology n ≅
      (originalConeSequence (𝟙 X)).X₁.homology (n + 1) :=
  letI := originalIdentityCone_delta_isIso X n
  asIso ((originalConeSequence_shortExact (𝟙 X)).δ n (n + 1) rfl)

/-- **Original forward boundary of the identity-cone homology isomorphism.**

The computed forward comparison is the actual native \(\delta\).

Source: derived here.
-/
@[simp]
theorem originalIdentityCone_deltaIso_hom (X : CochainComplex C ℤ) (n : ℤ) :
    (originalIdentityCone_deltaIso X n).hom =
      (originalConeSequence_shortExact (𝟙 X)).δ n (n + 1) rfl :=
  rfl

end CochainComplex
