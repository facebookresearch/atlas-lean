/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.HomotopyCoefficientFunctorNaturality
public import MathlibExt.CategoryTheory.Preadditive.SplitIdempotentHomInvariants

/-!
# Centralizer-semilinear invariant maps on original Hom-complex classes

For cochain complexes \(K,L\) in a preadditive category and \(n\in\mathbb Z\),
an original chain endomorphism \(p:L\to L\) has centralizer \(C(p)\).
Its coefficients act on the existing \(H^n\operatorname{Hom}^{\bullet}(K,L)\)
through the native shift and homotopy quotient. The fixed and annihilated
class groups for the original coefficient \(p\) are \(C(p)\)-submodules.

An additive functor \(F:C\to D\) gives a semilinear map on these actual
class modules for \(C(p)\to C(F(p))\). This is the existing original class
map, now with its coefficient and invariant-module structures. It applies
to every integer degree and requires no homology-preservation or faithful
class-reflection condition on \(F\).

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

/-- **The original chain centralizer acts through native shifted homotopy coefficients.**
For \(p\in\operatorname{End}(L)\), this ring homomorphism sends
\(z\in C(p)\) to the existing coefficient of \(z:L\to L\) on \(Q(L[n])\).

Source: derived here. -/
def originalCentralizerCoefficients :
    Subring.centralizer ({p} : Set (End L)) →+*
      End ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) :=
  (((shiftFunctor (CochainComplex C ℤ) n) ⋙
    HomotopyCategory.quotient C (.up ℤ)).mapEndRingHom L).comp
      (Subring.centralizer ({p} : Set (End L))).subtype

instance originalCentralizerClassModule :
    Module (Subring.centralizer ({p} : Set (End L))) (CohomologyClass K L n) :=
  moduleOfHomotopyCoefficients K L n (originalCentralizerCoefficients L n p)

variable {L} in
/-- **The original endomorphism is a coefficient of its own centralizer.**
For every \(p\in\operatorname{End}(L)\), this coefficient has ambient value \(p\).

Source: derived here. -/
def originalCentralizerSelf : Subring.centralizer ({p} : Set (End L)) :=
  ⟨p, by
    rw [Subring.mem_centralizer_iff]
    intro z hz
    obtain rfl : z = p := Set.mem_singleton_iff.mp hz
    rfl⟩

private lemma originalCentralizerSelf_comm
    (z : Subring.centralizer ({p} : Set (End L))) :
    originalCentralizerSelf p * z = z * originalCentralizerSelf p := by
  apply Subtype.ext
  exact (Subring.mem_centralizer_iff.mp z.property) p (by simp)

/-- **The fixed classes of the original coefficient form a centralizer submodule.**
This is the existing class group with the condition \(p\cdot x=x\), where
the action is native postcomposition on \(Q(L[n])\).

Source: derived here. -/
def originalFixedClasses :
    Submodule (Subring.centralizer ({p} : Set (End L))) (CohomologyClass K L n) where
  carrier := {x | originalCentralizerSelf p • x = x}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    change originalCentralizerSelf p • (x + y) = x + y
    rw [smul_add, hx, hy]
  smul_mem' := by
    intro z x hx
    change originalCentralizerSelf p • (z • x) = z • x
    rw [smul_smul, originalCentralizerSelf_comm L p z, ← smul_smul, hx]

/-- **The annihilated original classes form a centralizer submodule.**
This is the existing class group with \(p\cdot x=0\), using the same native
homotopy coefficient and the same original class quotient.

Source: derived here. -/
def originalAnnihilatedClasses :
    Submodule (Subring.centralizer ({p} : Set (End L))) (CohomologyClass K L n) where
  carrier := {x | originalCentralizerSelf p • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    change originalCentralizerSelf p • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  smul_mem' := by
    intro z x hx
    change originalCentralizerSelf p • (z • x) = 0
    rw [smul_smul, originalCentralizerSelf_comm L p z, ← smul_smul, hx, smul_zero]

/-- **Fixed original-class membership retains the native scalar equation.**
For \(x\in H^n\operatorname{Hom}^{\bullet}(K,L)\), membership means \(p\cdot x=x\).

Source: derived here. -/
@[simp]
theorem mem_originalFixedClasses (x : CohomologyClass K L n) :
    x ∈ originalFixedClasses K L n p ↔ originalCentralizerSelf p • x = x := Iff.rfl

/-- **Annihilated original-class membership retains the native zero equation.**
For \(x\in H^n\operatorname{Hom}^{\bullet}(K,L)\), membership means \(p\cdot x=0\).

Source: derived here. -/
@[simp]
theorem mem_originalAnnihilatedClasses (x : CohomologyClass K L n) :
    x ∈ originalAnnihilatedClasses K L n p ↔
      originalCentralizerSelf p • x = 0 := Iff.rfl

variable (F : C ⥤ D) [F.Additive]

/-- **The existing original class map is centralizer-semilinear in every integer degree.**
For additive \(F\), the original map of \(H^n\operatorname{Hom}^{\bullet}(K,L)\)
intertwines \(C(p)\) with \(C(F(p))\) through the actual mapped chain endomorphism.

Source: derived here. -/
def originalCentralizerClassMap :
    CohomologyClass K L n →ₛₗ[(F.mapHomologicalComplex (.up ℤ)).mapCentralizer p]
      CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun := CohomologyClass.functorMap F
  map_add' x y := (CohomologyClass.functorMap F).map_add x y
  map_smul' z x := by
    letI := moduleOfHomotopyCoefficients K L n (RingHom.id (End _))
    letI := moduleOfHomotopyCoefficients
      ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) n (RingHom.id (End _))
    change CohomologyClass.functorMap F
        ((((shiftFunctor (CochainComplex C ℤ) n) ⋙
          HomotopyCategory.quotient C (.up ℤ)).mapEnd z.val) • x) =
      (((shiftFunctor (CochainComplex D ℤ) n) ⋙
        HomotopyCategory.quotient D (.up ℤ)).mapEnd
          ((F.mapHomologicalComplex (.up ℤ)).mapEnd z.val)) •
            CohomologyClass.functorMap F x
    exact CohomologyClass.functorMap_mapEnd_smul F n z.val x

/-- **The semilinear class map is the original functor map.**
For every original class \(x\), the new coefficient structure does not change \(F_*(x)\).

Source: derived here. -/
@[simp]
theorem originalCentralizerClassMap_apply (x : CohomologyClass K L n) :
    originalCentralizerClassMap K L n p F x = CohomologyClass.functorMap F x := rfl

/-- **The original self-coefficient maps to the mapped self-coefficient.**
For additive \(F\) and original \(p:L\to L\), its element of \(C(p)\) maps
to the element \(F(p)\) of the actual mapped chain centralizer.

Source: derived here. -/
theorem map_originalCentralizerSelf :
    (F.mapHomologicalComplex (.up ℤ)).mapCentralizer p (originalCentralizerSelf p) =
      originalCentralizerSelf ((F.mapHomologicalComplex (.up ℤ)).mapEndRingHom L p) := by
  apply Subtype.ext
  rfl

/-- **The original functor map preserves fixed classes.**
An original class fixed by \(p\) maps to a class fixed by the actual \(F(p)\).
No class-reflection or homology-preservation property of \(F\) is assumed.

Source: derived here. -/
theorem originalClassMap_mem_fixed (x : CohomologyClass K L n)
    (hx : x ∈ originalFixedClasses K L n p) :
    originalCentralizerClassMap K L n p F x ∈
      originalFixedClasses ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n
          ((F.mapHomologicalComplex (.up ℤ)).mapEndRingHom L p) := by
  have h := (originalCentralizerClassMap K L n p F).map_smulₛₗ
    (originalCentralizerSelf p) x
  rw [map_originalCentralizerSelf L p F] at h
  exact h.symm.trans (congrArg (originalCentralizerClassMap K L n p F) hx)

/-- **The original functor map preserves annihilated classes.**
An original class killed by \(p\) maps to a class killed by the actual \(F(p)\).
The conclusion is preservation, and does not assert reflection under tensor functors.

Source: derived here. -/
theorem originalClassMap_mem_annihilated (x : CohomologyClass K L n)
    (hx : x ∈ originalAnnihilatedClasses K L n p) :
    originalCentralizerClassMap K L n p F x ∈
      originalAnnihilatedClasses ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n
          ((F.mapHomologicalComplex (.up ℤ)).mapEndRingHom L p) := by
  have h := (originalCentralizerClassMap K L n p F).map_smulₛₗ
    (originalCentralizerSelf p) x
  rw [map_originalCentralizerSelf L p F] at h
  exact h.symm.trans ((congrArg (originalCentralizerClassMap K L n p F) hx).trans
    ((originalCentralizerClassMap K L n p F).map_zero))

/-- **The fixed original-class map is a bundled semilinear invariant map.**
In every \(n\in\mathbb Z\), additive \(F\) maps the fixed \(C(p)\)-submodule
to the fixed \(C(F(p))\)-submodule through the existing original class map.

Source: derived here. -/
def originalFixedClassMap :
    originalFixedClasses K L n p →ₛₗ[(F.mapHomologicalComplex (.up ℤ)).mapCentralizer p]
      originalFixedClasses ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n
          ((F.mapHomologicalComplex (.up ℤ)).mapEndRingHom L p) where
  toFun x := ⟨originalCentralizerClassMap K L n p F x,
    originalClassMap_mem_fixed K L n p F x x.property⟩
  map_add' x y := by
    apply Subtype.ext
    exact (originalCentralizerClassMap K L n p F).map_add x y
  map_smul' z x := by
    apply Subtype.ext
    exact (originalCentralizerClassMap K L n p F).map_smulₛₗ z x

/-- **The annihilated original-class map is a bundled semilinear invariant map.**
In every \(n\in\mathbb Z\), additive \(F\) maps classes killed by the original
\(p\) to classes killed by \(F(p)\), retaining the actual class quotients.

Source: derived here. -/
def originalAnnihilatedClassMap :
    originalAnnihilatedClasses K L n p →ₛₗ[
      (F.mapHomologicalComplex (.up ℤ)).mapCentralizer p]
      originalAnnihilatedClasses ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n
          ((F.mapHomologicalComplex (.up ℤ)).mapEndRingHom L p) where
  toFun x := ⟨originalCentralizerClassMap K L n p F x,
    originalClassMap_mem_annihilated K L n p F x x.property⟩
  map_add' x y := by
    apply Subtype.ext
    exact (originalCentralizerClassMap K L n p F).map_add x y
  map_smul' z x := by
    apply Subtype.ext
    exact (originalCentralizerClassMap K L n p F).map_smulₛₗ z x

end CochainComplex.HomComplex
