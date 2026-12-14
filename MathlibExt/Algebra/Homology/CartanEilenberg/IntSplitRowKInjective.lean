/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.KInjectiveSplitting
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntMainRowSplitting
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingOpposite
public import Mathlib.Algebra.Homology.Opposite
public meta import Lean.Elab.Tactic.Omega

/-!
# K-injective rows of integer Cartan-Eilenberg resolutions

Let \(C\) be abelian, \(A\) an integer cochain complex, and \(Q\) a Cartan-Eilenberg resolution of
\(A^{\mathrm{op}}\) in \(C^{\mathrm{op}}\). For a resolution index \(r\), let
\(R_r=((Q.\mathrm{bicomplex}.\mathrm{flip})_r)^{\mathrm{unop}}\).

The boundary and homology resolutions in \(Q\) split these rows and make their homology projective in the opposite
category. Consequently each \(R_r\) has injective homology and a splitting, so it is K-injective. Negative
resolution rows have zero terms. The complex \(A\) is arbitrary.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ Opposite

universe u v

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : CochainComplex C ℤ} (Q : CartanEilenbergResolutionInt A.op)

/--
The cochain row in resolution degree \(r\) is \(((Q.\mathrm{bicomplex}.\mathrm{flip})_r)^{\mathrm{unop}}\), with
its integer degree labels retained.
-/
def rowCochain (r : ℤ) : CochainComplex C ℤ := ((Q.bicomplex.flip).X r).unop

/--
The chain-row homology is projective in \(C^{\mathrm{op}}\): in nonnegative resolution degrees it is a term of the
homology resolution, and in negative degrees it is zero.
-/
theorem rowHomology_projective (r q : ℤ) :
    Projective (((Q.bicomplex.flip).X r).homology q) := by
  cases r with
  | ofNat r => exact Q.rowHomology_projective_main r q
  | negSucc r =>
      have hz : IsZero (((Q.bicomplex.flip).X (Int.negSucc r)).X q) :=
        Q.vanishes q (Int.negSucc r) (by omega)
      have he : ((Q.bicomplex.flip).X (Int.negSucc r)).ExactAt q :=
        ShortComplex.exact_of_isZero_X₂ _ hz
      exact he.isZero_homology.projective

/--
Opposition and the homology comparison identify the projective chain-row homology with injective homology of
\(R_r\) in \(C\).
-/
theorem rowCochain_homology_injective (r q : ℤ) :
    Injective ((Q.rowCochain r).homology q) := by
  letI : Projective (((Q.bicomplex.flip).X r).homology q) :=
    Q.rowHomology_projective r q
  have hI : Injective (unop (((Q.bicomplex.flip).X r).homology q)) := inferInstance
  exact Injective.of_iso
    (HomologicalComplex.homologyUnop ((Q.bicomplex.flip).X r) q).symm hI

/--
The splitting of the chain row determines a splitting of the cochain row \(R_r\) by opposition.
-/
def rowCochainSplitting (r : ℤ) : HomologicalComplex.Splitting (Q.rowCochain r) :=
  (Q.rowMainSplitting r).unop

/--
Every cochain row \(R_r\) of \(Q\) is K-injective, for arbitrary unbounded \(A\).
-/
theorem rowCochain_isKInjective (r : ℤ) : (Q.rowCochain r).IsKInjective := by
  letI (q : ℤ) : Injective ((Q.rowCochain r).homology q) :=
    Q.rowCochain_homology_injective r q
  exact CochainComplex.isKInjective_of_splitting
    (Q.rowCochain r) (Q.rowCochainSplitting r)

end CategoryTheory.CartanEilenbergResolutionInt
