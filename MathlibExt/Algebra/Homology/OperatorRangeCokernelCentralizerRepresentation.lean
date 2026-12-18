/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorCanonicalCentralizerCoefficientMaps
public import MathlibExt.Algebra.Homology.OperatorExactDiagramIdentityAndInverse

/-!
# The canonical operator centralizer acts faithfully on its native range/cokernel diagram

The original quotient-row sequence maps give an earned faithful ring
representation. Its middle map retains the coefficient endomorphism even
when the separate kernel or cokernel actions lose that coefficient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F : J ⥤ ModuleCat.{vM} R}

/-- **The canonical centralizer has an earned ring action on the actual range/cokernel diagram.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For a ring \(R\), \(F:J\to\mathrm{Mod}_R\), and \(b\in\operatorname{End}F\),
the native quotient-row maps give \(\rho_{\mathrm{RC}}:\operatorname{Cent}(\{b\})
\to\operatorname{End}(\mathrm{RC}(F,b))\). Actual coefficient composition and
the constructed additive map earn the ring laws.

Source: derived here.
-/
def rangeCokernelCentralizerRepresentation (b : End F) :
    Subring.centralizer ({b} : Set (End F)) →+*
      End (rangeCokernelSequenceDiagram F b.asHom) := by
  let A := (End.addEquiv (X := rangeCokernelSequenceDiagram F b.asHom)).symm.toAddMonoidHom.comp
    ((rangeCokernelIntertwinerAddMonoidHom b.asHom b.asHom).comp
      (canonicalCentralizerIntertwinerAddMonoidHom b))
  exact
    { toFun := A
      map_zero' := A.map_zero
      map_add' := A.map_add
      map_one' := by
        apply End.homEquiv.injective
        change rangeCokernelDiagramIntertwiner b.asHom b.asHom (𝟙 F) _ = 𝟙 _
        exact rangeCokernelDiagramIntertwiner_id b.asHom
      map_mul' := by
        intro u v
        apply End.homEquiv.injective
        change rangeCokernelDiagramIntertwiner b.asHom b.asHom
          ((v : End F).asHom ≫ (u : End F).asHom) _ =
            rangeCokernelDiagramIntertwiner b.asHom b.asHom (v : End F).asHom _ ≫
              rangeCokernelDiagramIntertwiner b.asHom b.asHom (u : End F).asHom _
        exact rangeCokernelDiagramIntertwiner_comp b.asHom b.asHom b.asHom
          (v : End F).asHom (u : End F).asHom
          (canonicalCentralizerIntertwines b v) (canonicalCentralizerIntertwines b u) }

/-- **The ring representation keeps the actual native quotient sequence morphism.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For \(b\in\operatorname{End}F\) and \(u\in\operatorname{Cent}(\{b\})\),
\(\rho_{\mathrm{RC}}(u).\mathrm{asHom}=\mathrm{RC}(u.\mathrm{asHom})\), on
the actual native range and cokernel objects of \(b.\mathrm{asHom}\).

Source: derived here.
-/
theorem rangeCokernelCentralizerRepresentation_asHom (b : End F)
    (u : Subring.centralizer ({b} : Set (End F))) :
    (rangeCokernelCentralizerRepresentation b u).asHom =
      rangeCokernelDiagramIntertwiner b.asHom b.asHom (u : End F).asHom
        (canonicalCentralizerIntertwines b u) := rfl

/-- **The quotient-row ring action keeps the original middle coefficient.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For the same \(R,J,F,b,u\) and \(j\in J\), the middle component of
\(\rho_{\mathrm{RC}}(u)_j\) is exactly the original \(u.\mathrm{asHom}_j\).

Source: derived here.
-/
theorem rangeCokernelCentralizerRepresentation_middle (b : End F)
    (u : Subring.centralizer ({b} : Set (End F))) (j : J) :
    (((rangeCokernelCentralizerRepresentation b u).asHom).app j).τ₂ =
      (u : End F).asHom.app j := rfl

/-- **The actual range/cokernel ring representation is faithful.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For \(u,v\in\operatorname{Cent}(\{b\})\), equality of the native represented
sequence endomorphisms forces equality of the original coefficients \(u=v\).

Source: derived here.
-/
theorem rangeCokernelCentralizerRepresentation_injective (b : End F) :
    Function.Injective (rangeCokernelCentralizerRepresentation b) := by
  intro u v h
  apply canonicalCentralizerIntertwinerAddMonoidHom_injective b
  apply rangeCokernelIntertwinerAddMonoidHom_injective b.asHom b.asHom
  exact congrArg (fun e : End (rangeCokernelSequenceDiagram F b.asHom) => e.asHom) h

end MathlibExt.OperatorDiagram
