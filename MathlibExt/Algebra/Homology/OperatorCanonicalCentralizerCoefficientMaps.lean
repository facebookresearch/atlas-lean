/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorExactDiagramCoefficientAdditivity
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Canonical End-ring centralizers give actual natural coefficient intertwiners

The native centralizer subring of an original operator supplies its
actual intertwining coefficients. End.asHom retains native composition
order; the additive conversion uses the canonical End additive equivalence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F : J ⥤ ModuleCat.{vM} R}

/-- **A canonical centralizer coefficient has the actual natural operator square.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For \(b\in\operatorname{End}F\) and
\(u\in\operatorname{Cent}(\{b\})\), the original maps satisfy
\(b.\mathrm{asHom}\,u.\mathrm{asHom}=u.\mathrm{asHom}\,b.\mathrm{asHom}\).
The native End product reverses categorical composition, and its symmetric equation is used.

Source: derived here.
-/
theorem canonicalCentralizerIntertwines (b : End F)
    (u : Subring.centralizer ({b} : Set (End F))) :
    b.asHom ≫ (u : End F).asHom = (u : End F).asHom ≫ b.asHom := by
  have h := (Subring.mem_centralizer_iff.mp u.property) b (Set.mem_singleton b)
  exact (congrArg (fun x : End F => x.asHom) h).symm

/-- **The canonical centralizer has an earned additive coefficient conversion.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For an arbitrary ring \(R\), diagram \(F:J\to\mathrm{Mod}_R\), and
\(b\in\operatorname{End}F\), the map \(u\mapsto u.\mathrm{asHom}\) sends
the native centralizer additively into \(I(b.\mathrm{asHom},b.\mathrm{asHom})\).
No noncommutative scalar linearity of a functor category is asserted.

Source: derived here.
-/
def canonicalCentralizerIntertwinerAddMonoidHom (b : End F) :
    Subring.centralizer ({b} : Set (End F)) →+
      intertwinerGroup b.asHom b.asHom where
  toFun u := ⟨(u : End F).asHom, canonicalCentralizerIntertwines b u⟩
  map_zero' := by
    apply Subtype.ext
    exact (End.addEquiv (X := F)).map_zero
  map_add' u v := by
    apply Subtype.ext
    exact (End.addEquiv (X := F)).map_add (u : End F) (v : End F)

/-- **The coefficient conversion retains the original End.asHom value.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For \(b\in\operatorname{End}F\) and \(u\) in its canonical centralizer,
the underlying natural coefficient is exactly \(u.\mathrm{asHom}\).

Source: derived here.
-/
theorem canonicalCentralizerIntertwiner_value (b : End F)
    (u : Subring.centralizer ({b} : Set (End F))) :
    (canonicalCentralizerIntertwinerAddMonoidHom b u).val = (u : End F).asHom := rfl

/-- **Canonical centralizer conversion is faithful on the actual coefficient.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. The actual module diagrams are \(F:J\to\mathrm{Mod}_R\).

For \(u,v\in\operatorname{Cent}(\{b\})\), equality of their converted
intertwiners forces \(u=v\) by the native End hom equivalence and subtype equality.

Source: derived here.
-/
theorem canonicalCentralizerIntertwinerAddMonoidHom_injective (b : End F) :
    Function.Injective (canonicalCentralizerIntertwinerAddMonoidHom b) := by
  intro u v h
  apply Subtype.ext
  apply End.homEquiv.injective
  exact congrArg Subtype.val h

end MathlibExt.OperatorDiagram
