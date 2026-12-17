/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.OriginalCentralizerInvariantFunctorMap

/-!
# Semilinear coefficient maps on native original Hom-complex homology

For preadditive \(C\), cochain complexes \(K,L\), \(n\in\mathbb Z\), and
\(p\in\operatorname{End}(L)\), the existing native homology object
\(H^n\operatorname{Hom}^{\bullet}(K,L)\) has the transported \(C(p)\)-module
structure. Its canonical additive class chart is linear for this action.

An additive functor \(F:C\to D\) gives a semilinear map on these same native
homology objects. The chart square is the original Hom-complex class square,
so the fixed and annihilated native homology submodules transport with it.
The chart is the existing native homology/class equivalence, not an assumed
model isomorphism. No exactness or homology-preservation hypothesis on \(F\)
is used for this Hom-complex map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (K L : CochainComplex C ℤ) (n : ℤ) (p : End L)

instance originalCentralizerHomologyModule :
    Module (Subring.centralizer ({p} : Set (End L))) ((HomComplex K L).homology n) :=
  homologyModuleOfHomotopyCoefficients K L n (originalCentralizerCoefficients L n p)

/-- **The native homology class chart is centralizer-linear.**
The existing \(H^n\operatorname{Hom}^{\bullet}(K,L)\)-to-class chart preserves
the original coefficient action of \(C(p)\).

Source: derived here. -/
def originalCentralizerHomologyChart :
    (HomComplex K L).homology n →ₗ[Subring.centralizer ({p} : Set (End L))]
      CohomologyClass K L n where
  toFun := homologyAddEquiv K L n
  map_add' x y := (homologyAddEquiv K L n).map_add x y
  map_smul' z x := homologyAddEquiv_homotopyCoefficients K L n
    (originalCentralizerCoefficients L n p) z x

/-- **The linear chart is the original native additive equivalence.**
For every native homology element \(x\), its chart value retains the canonical class reader.

Source: derived here. -/
@[simp]
theorem originalCentralizerHomologyChart_apply (x : (HomComplex K L).homology n) :
    originalCentralizerHomologyChart K L n p x = homologyAddEquiv K L n x := rfl

/-- **The native homology chart is injective.**
Equal original class readouts imply equality in the same native homology object.

Source: derived here. -/
theorem originalCentralizerHomologyChart_injective :
    Function.Injective (originalCentralizerHomologyChart K L n p) :=
  (homologyAddEquiv K L n).injective

/-- **The native fixed homology submodule uses the original class condition.**
This is the preimage of the fixed original-class submodule under the canonical linear chart.

Source: derived here. -/
def originalFixedHomology :
    Submodule (Subring.centralizer ({p} : Set (End L))) ((HomComplex K L).homology n) :=
  (originalFixedClasses K L n p).comap (originalCentralizerHomologyChart K L n p)

/-- **The native annihilated homology submodule uses the original class condition.**
This is the preimage of classes killed by \(p\) under the canonical linear chart.

Source: derived here. -/
def originalAnnihilatedHomology :
    Submodule (Subring.centralizer ({p} : Set (End L))) ((HomComplex K L).homology n) :=
  (originalAnnihilatedClasses K L n p).comap (originalCentralizerHomologyChart K L n p)

variable (F : C ⥤ D) [F.Additive]

/-- **The original native Hom-complex homology map is centralizer-semilinear.**
In every integer degree, additive \(F\) induces the existing original class map
between the native homology objects, with coefficient map \(C(p)\to C(F(p))\).

Source: derived here. -/
def originalCentralizerHomologyMap :
    (HomComplex K L).homology n →ₛₗ[(F.mapHomologicalComplex (.up ℤ)).mapCentralizer p]
      (HomComplex ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L)).homology n where
  toFun x :=
    (homologyAddEquiv ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n).symm
        (originalCentralizerClassMap K L n p F (homologyAddEquiv K L n x))
  map_add' x y := by simp only [map_add]
  map_smul' z x := by
    let K' := (F.mapHomologicalComplex (.up ℤ)).obj K
    let L' := (F.mapHomologicalComplex (.up ℤ)).obj L
    let p' := (F.mapHomologicalComplex (.up ℤ)).mapEndRingHom L p
    let e := homologyAddEquiv K' L' n
    let f := originalCentralizerClassMap K L n p F
    let z' := (F.mapHomologicalComplex (.up ℤ)).mapCentralizer p z
    apply e.injective
    calc
      _ = f (homologyAddEquiv K L n (z • x)) := e.apply_symm_apply _
      _ = f (z • homologyAddEquiv K L n x) := by
        exact congrArg f (homologyAddEquiv_homotopyCoefficients K L n
          (originalCentralizerCoefficients L n p) z x)
      _ = z' • f (homologyAddEquiv K L n x) := f.map_smulₛₗ z _
      _ = e (z' • e.symm (f (homologyAddEquiv K L n x))) := by
        symm
        exact (homologyAddEquiv_homotopyCoefficients K' L' n
          (originalCentralizerCoefficients L' n p') z' _).trans
            (congrArg (fun y : CohomologyClass K' L' n => z' • y)
              (e.apply_symm_apply _))

/-- **The native homology map has the original class-map chart square.**
Taking the target native class chart after the homology map equals mapping the
source native class chart through the existing original functor class map.

Source: derived here. -/
theorem originalCentralizerHomologyMap_chart (x : (HomComplex K L).homology n) :
    homologyAddEquiv ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n
        (originalCentralizerHomologyMap K L n p F x) =
      originalCentralizerClassMap K L n p F (homologyAddEquiv K L n x) :=
  AddEquiv.apply_symm_apply _ _

/-- **Fixed native homology maps to fixed native homology.**
For additive \(F\), a homology element whose original class is fixed by \(p\)
has mapped original class fixed by \(F(p)\).

Source: derived here. -/
theorem originalHomologyMap_mem_fixed (x : (HomComplex K L).homology n)
    (hx : x ∈ originalFixedHomology K L n p) :
    originalCentralizerHomologyMap K L n p F x ∈
      originalFixedHomology ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n
          ((F.mapHomologicalComplex (.up ℤ)).mapEndRingHom L p) := by
  change homologyAddEquiv ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n
      (originalCentralizerHomologyMap K L n p F x) ∈ _
  rw [originalCentralizerHomologyMap_chart]
  exact originalClassMap_mem_fixed K L n p F (homologyAddEquiv K L n x) hx

/-- **Annihilated native homology maps to annihilated native homology.**
For additive \(F\), a homology element whose original class is killed by \(p\)
has mapped original class killed by \(F(p)\). No reflection is asserted.

Source: derived here. -/
theorem originalHomologyMap_mem_annihilated (x : (HomComplex K L).homology n)
    (hx : x ∈ originalAnnihilatedHomology K L n p) :
    originalCentralizerHomologyMap K L n p F x ∈
      originalAnnihilatedHomology ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n
          ((F.mapHomologicalComplex (.up ℤ)).mapEndRingHom L p) := by
  change homologyAddEquiv ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n
      (originalCentralizerHomologyMap K L n p F x) ∈ _
  rw [originalCentralizerHomologyMap_chart]
  exact originalClassMap_mem_annihilated K L n p F (homologyAddEquiv K L n x) hx

end CochainComplex.HomComplex
