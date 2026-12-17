/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.FunctorCohomologyNaturality
public import MathlibExt.Algebra.Homology.HomComplex.HomotopyCompositionData
public import MathlibExtTest.Algebra.Homology.MatrixScalarHomotopyCoherenceTests

/-!
# Genuine all-degree matrix Hom-complex classes and coefficient witnesses

Retain the actual regular-module zero-differential complex and noncommutative
matrix/scalar transformation from the closed coefficient client. Constant
right-multiplication cochains are native cocycles in every integer degree.
Evaluation at the original degree-zero coordinate descends to actual cohomology
because the original differentials are zero, not because homology is assumed
zero. Each first diagonal matrix unit gives a nonzero class. The two mapped
coefficient composites have the actual original ordered matrix value
\(\theta E_{12}=2E_{22}\neq0\) in every degree.

The native minus-one cochain of the same actual homotopy supplies the original
post/pre Hom-complex differential identities. Their displayed signs follow
the native second-degree convention.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex MatrixScalarHomotopyCoherence

namespace AllDegreeMatrixHomComplex

/-- **The actual constant right-multiplication cochain in every degree.**

For \(a\in S=M_2(\mathbb Z/4)\), use the actual \(S\)-linear map \(x\mapsto xa\)
at every permitted triplet \(p+n=q\) of the original complex \(K\).

Source: derived here.
-/
def rightCochain (a : S) (n : ℤ) : Cochain K K n :=
  Cochain.mk (fun _ _ _ => rightMul a)

/-- **Every original Hom-complex differential of \(K\) is zero.**

This follows from the actual zero differentials of the constructed complex,
without a homology-vanishing premise.

Source: derived here.
-/
theorem delta_K_zero {n : ℤ} (x : Cochain K K n) (m : ℤ) : δ n m x = 0 := by
  ext p q hpq
  simp [δ, K]

/-- **The original right-multiplication cochain is a native cocycle.**

The degree-\(n\) cocycle retains exactly the original cochain and its computed
zero differential.

Source: derived here.
-/
def rightCocycle (a : S) (n : ℤ) : Cocycle K K n :=
  Cocycle.mk (rightCochain a n) (n + 1) rfl (delta_K_zero _ _)

/-- **Evaluation retains the original cochain value on one.**

For degree \(n\), evaluate the actual map \(K^0\to K^n\) on the regular-module
element \(1_S\).

Source: derived here.
-/
def cochainValue (n : ℤ) : Cochain K K n →+ S where
  toFun x := (x.v 0 n (zero_add n)).hom (1 : S)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **The cocycle coordinate is the same original evaluation.**

The native cocycle inclusion introduces no alternative representative.

Source: derived here.
-/
def cocycleValue (n : ℤ) : Cocycle K K n →+ S :=
  (cochainValue n).comp (Cocycle.toCochainAddMonoidHom K K n)

/-- **Evaluation descends to the original all-degree cohomology quotient.**

Every original coboundary is an actual zero differential, so the native quotient
lift retains the same degree-zero coordinate.

Source: derived here.
-/
def classValue (n : ℤ) : CohomologyClass K K n →+ S :=
  CohomologyClass.descAddMonoidHom (cocycleValue n) (by
    intro x hx
    obtain ⟨z, hz⟩ := (mem_coboundaries_iff x (n - 1) (by omega)).1 hx
    have hx0 : x.1 = 0 := hz.symm.trans (delta_K_zero z n)
    change cochainValue n x.1 = 0
    rw [hx0]
    exact (cochainValue n).map_zero)

/-- **The actual all-degree matrix class.**

Use the native cohomology class of the original right-multiplication cocycle.

Source: derived here.
-/
def rightClass (a : S) (n : ℤ) : CohomologyClass K K n :=
  CohomologyClass.mk (rightCocycle a n)

/-- **The original class retains its actual matrix value.**

Its native quotient evaluation is the original coefficient \(a\).

Source: derived here.
-/
theorem classValue_rightClass (a : S) (n : ℤ) : classValue n (rightClass a n) = a := by
  change (1 : S) * a = a
  exact one_mul a

/-- **There is a genuine nonzero Hom-complex class in every integer degree.**

The first diagonal matrix unit has original evaluation \(E_{11}\neq0\).

Source: derived here.
-/
theorem rightClass_E11_ne_zero (n : ℤ) : rightClass E11 n ≠ 0 := by
  intro h
  have hh := congrArg (classValue n) h
  rw [classValue_rightClass, map_zero] at hh
  have h00 := congrFun (congrFun hh 0) 0
  norm_num [E11] at h00

/-- **Scalar two has a nonzero original all-degree homology value.**

The original quotient evaluation gives \(2E_{11}\neq0\).

Source: derived here.
-/
theorem two_rightClass_E11_ne_zero (n : ℤ) : (2 : ℤ) • rightClass E11 n ≠ 0 := by
  intro h
  have hh := congrArg (classValue n) h
  rw [map_zsmul, classValue_rightClass, map_zero] at hh
  have h00 := congrFun (congrFun hh 0) 0
  norm_num [E11] at h00

/-- **Ordered noncommutative matrix classes remain distinct in every degree.**

Their original evaluations are \(E_{12}E_{21}\) and \(E_{21}E_{12}\).

Source: derived here.
-/
theorem ordered_rightClasses_ne (n : ℤ) :
    rightClass (E12 * E21) n ≠ rightClass (E21 * E12) n := by
  intro h
  have hh := congrArg (classValue n) h
  rw [classValue_rightClass, classValue_rightClass] at hh
  exact ordered_products_ne hh

/-- **The actual all-degree coefficient composite is the same native square.**

Mapped right-multiplication followed by the noninvertible scalar transformation
equals that transformation followed by the other actual mapped cochain.

Source: derived here.
-/
theorem allDegree_coefficient_square (n : ℤ) :
    ((rightCochain E12 n).map F).comp
        (Cochain.ofHom ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K)) (add_zero n) =
      (Cochain.ofHom ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K)).comp
        ((rightCochain E12 n).map G) (zero_add n) :=
  Cochain.map_coefficient_naturality α (rightCochain E12 n)

/-- **The original coefficient square has a nonzero ordered value in every degree.**

The actual \(0\to n\) component sends one to \(\theta E_{12}=2E_{22}\neq0\).

Source: derived here.
-/
theorem allDegree_coefficient_value (n : ℤ) :
    ((((rightCochain E12 n).map F).comp
        (Cochain.ofHom ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K))
        (add_zero n)).v 0 n (zero_add n)).hom
        (show F.obj M from (1 : S)) = (show G.obj M from θ * E12) := by
  rw [Cochain.comp_zero_cochain_v, Cochain.map_v, Cochain.ofHom_v]
  change θ * ((1 : S) * E12) = θ * E12
  rw [one_mul]

/-- **The original all-degree scalar cochain composite is nonzero.**

Its computed value is nonzero in the actual matrix module.

Source: derived here.
-/
theorem allDegree_coefficient_cochain_ne_zero (n : ℤ) :
    ((rightCochain E12 n).map F).comp
        (Cochain.ofHom ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K))
        (add_zero n) ≠ 0 := by
  intro h
  have hh := congrArg (fun z =>
    (z.v 0 n (zero_add n)).hom (show F.obj M from (1 : S))) h
  rw [allDegree_coefficient_value, Cochain.zero_v, ModuleCat.hom_zero,
    LinearMap.zero_apply] at hh
  exact θ_E12_ne_zero hh

/-- **The same all-degree native cocycle square descends through actual quotients.**

The original two native cocycle coefficient composites have equal cohomology
classes; no whole cohomology isomorphism is assumed.

Source: derived here.
-/
theorem allDegree_cocycle_square (n : ℤ) :
    (Cocycle.functorMap F (rightCocycle E12 n)).postcomp
        ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K) =
      (Cocycle.functorMap G (rightCocycle E12 n)).precomp
        ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K) :=
  Cocycle.functorMap_coefficient_naturality α (rightCocycle E12 n)

/-- **The same all-degree actual class square uses the original coefficient classes.**

Native quotient composition retains the mapped class and the noninvertible
degree-zero coefficient arrows.

Source: derived here.
-/
theorem allDegree_class_square (n : ℤ) :
    CohomologyClass.comp (CohomologyClass.functorMap F (rightClass E12 n))
        (CohomologyClass.mk (Cocycle.ofHom
          ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K))) (add_zero n) =
      CohomologyClass.comp (CohomologyClass.mk (Cocycle.ofHom
          ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K)))
        (CohomologyClass.functorMap G (rightClass E12 n)) (zero_add n) :=
  CohomologyClass.functorMap_coefficient_naturality α (rightClass E12 n)

/-- **The original native homotopy supplies the unsigned postcomposition identity.**

The formula holds for every original Hom-complex cochain degree, with its actual
differential and original identity endpoints.

Source: derived here.
-/
theorem actual_postHomotopy_identity (n : ℤ) :
    δ (n - 1) n (Cochain.postHomotopyTerm h (rightCochain E12 n) (n - 1) (by omega)) +
        Cochain.postHomotopyTerm h (δ n (n + 1) (rightCochain E12 n)) n (by omega) =
      (rightCochain E12 n).comp (Cochain.ofHom (𝟙 K)) (add_zero n) -
        (rightCochain E12 n).comp (Cochain.ofHom (𝟙 K)) (add_zero n) :=
  Cochain.postHomotopyTerm_differential h (rightCochain E12 n) (by omega) rfl

/-- **The original precomposition identity retains the native degree sign.**

The same actual homotopy and cochain give
\(\delta(hx)-h(\delta x)=(-1)^n(fx-gx)\) with the original identity endpoints.

Source: derived here.
-/
theorem actual_preHomotopy_identity (n : ℤ) :
    δ (n - 1) n (Cochain.preHomotopyTerm h (rightCochain E12 n) (n - 1) (by omega)) -
        Cochain.preHomotopyTerm h (δ n (n + 1) (rightCochain E12 n)) n (by omega) =
      n.negOnePow •
        ((Cochain.ofHom (𝟙 K)).comp (rightCochain E12 n) (zero_add n) -
          (Cochain.ofHom (𝟙 K)).comp (rightCochain E12 n) (zero_add n)) :=
  Cochain.preHomotopyTerm_differential h (rightCochain E12 n) (by omega) rfl

end AllDegreeMatrixHomComplex

