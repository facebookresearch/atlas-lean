/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import MathlibExt.LinearAlgebra.FiniteCoprimeOperatorNaturality

/-!
# Commuting coefficient operators on complexes of modules

Let $K$ be a complex of $R$-modules of any shape, where $R$ may be
noncommutative, and let $S$ be a commutative ring. Degreewise representations
$A_i:S\to\operatorname{End}_R(K_i)$ commuting with the differentials give an
actual representation by chain endomorphisms. Conversely an actual chain
representation has these degreewise representations and commutation laws.
All maps retain the original modules, indices and differentials.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.PrimaryOperators

universe uR uS uM uI

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {I : Type uI} {c : ComplexShape I}
variable (K : HomologicalComplex (ModuleCat.{uM} R) c)

/-- **Degreewise differential commutation gives actual chain operators.**
For an arbitrary-shape complex $K$ and representations $A_i$ of a commutative
ring $S$, the equations $d_{ij}A_i(a)=A_j(a)d_{ij}$ give the representation
$S\to\operatorname{End}(K)$ with the original operators in every degree.

Let $R$ be a ring, $S$ a commutative ring, and $K$ an arbitrary-shape complex of $R$-modules.

Source: derived here.
-/
def actionOfDegrees (A : ∀ i, S →+* Module.End R (K.X i))
    (hA : ∀ a i j x, K.d i j (A i a x) = A j a (K.d i j x)) : S →+* End K where
  toFun a := End.of
    { f := fun i => ModuleCat.ofHom (A i a)
      comm' := by
        intro i j _
        ext x
        exact hA a i j x }
  map_zero' := by
    apply End.ext
    ext i x
    exact congrArg (fun f : Module.End R (K.X i) => f x) (A i).map_zero
  map_one' := by
    apply End.ext
    ext i x
    exact congrArg (fun f : Module.End R (K.X i) => f x) (A i).map_one
  map_add' a b := by
    apply End.ext
    ext i x
    exact congrArg (fun f : Module.End R (K.X i) => f x) ((A i).map_add a b)
  map_mul' a b := by
    apply End.ext
    ext i x
    exact congrArg (fun f : Module.End R (K.X i) => f x) ((A i).map_mul a b)

/-- **The assembled chain action retains every given degree operator.**
For differential-commuting representations $A_i$ on $K$, the degree $i$
component of the chain operator associated to $a$ is exactly $A_i(a)$.

Let $R$ be a ring, $S$ a commutative ring, and $K$ an arbitrary-shape complex of $R$-modules.

Source: derived here.
-/
@[simp] theorem actionOfDegrees_f (A : ∀ i, S →+* Module.End R (K.X i))
    (hA : ∀ a i j x, K.d i j (A i a x) = A j a (K.d i j x)) (a : S) (i : I) :
    ((actionOfDegrees K A hA a).asHom.f i).hom = A i a := rfl

variable (ρ : S →+* End K)

/-- **An actual chain representation gives original degree representations.**
For $\rho:S\to\operatorname{End}(K)$ on an arbitrary-shape module complex,
evaluation in degree $i$ gives $\rho_i:S\to\operatorname{End}_R(K_i)$.
Endomorphism multiplication has the same order as function composition.

Let $R$ be a ring, $S$ a commutative ring, and $K$ an arbitrary-shape complex of $R$-modules.

Source: derived here.
-/
def degreeAction (i : I) : S →+* Module.End R (K.X i) where
  toFun a := ((ρ a).asHom.f i).hom
  map_zero' := by rw [map_zero]
  map_one' := by rw [map_one]
  map_add' a b := by rw [map_add]
  map_mul' a b := by rw [map_mul]

/-- **The degree action is the original component of the chain map.**
For a chain representation $\rho$, the degree operator $\rho_i(a)$ has
the same linear map as the degree $i$ component of the original chain operator.

Let $R$ be a ring, $S$ a commutative ring, and $K$ an arbitrary-shape complex of $R$-modules.

Source: derived here.
-/
@[simp] theorem degreeAction_apply (a : S) (i : I) :
    degreeAction K ρ i a = ((ρ a).asHom.f i).hom := rfl

/-- **The original differentials intertwine every degree operator.**
For an actual chain representation $\rho:S\to\operatorname{End}(K)$,
one has $d_{ij}\rho_i(a)x=\rho_j(a)d_{ij}x$ for all degrees and elements.
The equation is the actual chain-map commutation law, including zero edges.

Let $R$ be a ring, $S$ a commutative ring, and $K$ an arbitrary-shape complex of $R$-modules.

Source: derived here.
-/
theorem degreeAction_d (a : S) (i j : I) (x : K.X i) :
    K.d i j (degreeAction K ρ i a x) = degreeAction K ρ j a (K.d i j x) :=
  congrArg (fun f => f x) ((ρ a).asHom.comm i j)

/-- **Evaluation recovers the given differential-commuting action.**
For degree representations $A_i$ commuting with the original differentials,
evaluation of the assembled chain representation is exactly $A_i$.

Let $R$ be a ring, $S$ a commutative ring, and $K$ an arbitrary-shape complex of $R$-modules.

Source: derived here.
-/
@[simp] theorem degreeAction_actionOfDegrees (A : ∀ i, S →+* Module.End R (K.X i))
    (hA : ∀ a i j x, K.d i j (A i a x) = A j a (K.d i j x)) (i : I) :
    degreeAction K (actionOfDegrees K A hA) i = A i := by
  ext a
  rfl

end HomologicalComplex.PrimaryOperators
