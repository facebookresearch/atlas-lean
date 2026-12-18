/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorExactDiagramRepresentationPowerDetection

/-!
# Actual centralizer units act by native full exact-diagram automorphisms

The canonical End-unit/Aut equivalence turns each represented unit into
an actual native diagram isomorphism. Its forward, inverse and middle
maps retain the original coefficient and its actual ring inverse.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F : J ⥤ ModuleCat.{vM} R}

/-- **An actual canonical centralizer unit gives the native kernel/range automorphism.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For \(b\in\operatorname{End}F\) and an actual unit
\(u\in\operatorname{Cent}(\{b\})^\times\), the native ring representation
and End-unit equivalence give an automorphism of \(\mathrm{KR}(F,b)\).

Source: derived here.
-/
def kernelRangeCentralizerUnitIso (b : End F)
    (u : (Subring.centralizer ({b} : Set (End F)))ˣ) :
    kernelRangeSequenceDiagram F b.asHom ≅ kernelRangeSequenceDiagram F b.asHom :=
  (unitsEndEquivAut _ (Units.map (kernelRangeCentralizerRepresentation b).toMonoidHom u)).asIso

/-- **An actual centralizer unit gives the native range/cokernel automorphism.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For the same \(R,J,F,b,u\), its represented unit gives an actual
automorphism of \(\mathrm{RC}(F,b)\) on the original native quotient sequence objects.

Source: derived here.
-/
def rangeCokernelCentralizerUnitIso (b : End F)
    (u : (Subring.centralizer ({b} : Set (End F)))ˣ) :
    rangeCokernelSequenceDiagram F b.asHom ≅ rangeCokernelSequenceDiagram F b.asHom :=
  (unitsEndEquivAut _ (Units.map (rangeCokernelCentralizerRepresentation b).toMonoidHom u)).asIso

/-- **The kernel/range unit automorphism keeps the original represented forward map.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For the actual centralizer unit \(u\), the forward map is
\(\rho_{\mathrm{KR}}(u).\mathrm{asHom}\), with no selected surrogate inverse.

Source: derived here.
-/
theorem kernelRangeCentralizerUnitIso_hom (b : End F)
    (u : (Subring.centralizer ({b} : Set (End F)))ˣ) :
    (kernelRangeCentralizerUnitIso b u).hom =
      (kernelRangeCentralizerRepresentation b (u : Subring.centralizer ({b} : Set (End F)))).asHom
          :=
  rfl

/-- **The range/cokernel unit automorphism keeps the original represented forward map.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For the same actual \(u\), its native forward map is
\(\rho_{\mathrm{RC}}(u).\mathrm{asHom}\), retaining the original quotient classes.

Source: derived here.
-/
theorem rangeCokernelCentralizerUnitIso_hom (b : End F)
    (u : (Subring.centralizer ({b} : Set (End F)))ˣ) :
    (rangeCokernelCentralizerUnitIso b u).hom =
      (rangeCokernelCentralizerRepresentation b (u : Subring.centralizer ({b} : Set (End
          F)))).asHom :=
  rfl

end MathlibExt.OperatorDiagram
