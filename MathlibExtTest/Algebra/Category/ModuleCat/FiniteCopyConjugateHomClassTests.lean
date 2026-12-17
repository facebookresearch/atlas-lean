/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.ConjugateAdjunctionHomComposition
public import MathlibExtTest.Algebra.Category.ModuleCat.FiniteCopyTensorConjugateMatrixTests

/-!
**Noncommuting native mate actions on genuine Hom classes in every integer degree.**

Use the original composite nonexact adjunction $F\dashv G$ from the
finite-copy residue tensor--Hom client. Let $K$ be the native integer
complex with $N$ in every degree and all differentials zero. For every
integer $n$, the independently constructed coefficient rows $f_i$ and columns
$g_i$ define constant degree-$n$ Hom cocycles and their original quotient classes.

Every outgoing Hom differential is zero on these actual complexes, so the
nonzero first row and column give nonzero classes in every integer degree.
The original $E_{12},E_{21}$ transformations and their actual native mates
give ordered nonzero and reversed zero class values. No Ext identification,
support bound or exactness assumption is imposed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

namespace ModuleCat.ZModFourResidueAdjunction.FiniteCopyMatrix.HomClasses

/-- **The original unbounded zero-differential coefficient complex.**

Let $K$ have the original module $N$ in every integer degree and zero differential.
This is the native integer cochain constructor with its proved zero square.

Source: derived here.
-/
abbrev K : CochainComplex C ℤ := CochainComplex.of (fun _ => N) (fun _ => 0) (by
  intro i
  rw [zero_comp])

/-- **The native source Hom differential vanishes on the original complexes.**

For every integer $n,m$ and arbitrary Hom cochain $z:F(K)\to K$,
both native differential terms are zero because both original complex differentials are zero.

Source: derived here.
-/
theorem leftDifferential_zero (n m : ℤ)
    (z : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) K n) : δ n m z = 0 := by
  ext p q hpq : 1
  change z.v p (p + n) rfl ≫ 0 +
    m.negOnePow • (F.map (0 : N ⟶ N) ≫ z.v (p + m - n) q (by omega)) = 0
  rw [Functor.map_zero, comp_zero, zero_comp, smul_zero, zero_add]

/-- **The native adjoint Hom differential also vanishes on the original complexes.**

For every integer pair and arbitrary Hom cochain $z:K\to G(K)$,
both original signed differential terms are zero.

Source: derived here.
-/
theorem rightDifferential_zero (n m : ℤ)
    (z : Cochain K ((G.mapHomologicalComplex (.up ℤ)).obj K) n) : δ n m z = 0 := by
  ext p q hpq : 1
  change z.v p (p + n) rfl ≫ G.map (0 : N ⟶ N) +
    m.negOnePow • (0 ≫ z.v (p + m - n) q (by omega)) = 0
  rw [Functor.map_zero, comp_zero, zero_comp, smul_zero, zero_add]

/-- **Original left coefficient cocycle in an arbitrary integer degree.**

For index $i$ and integer $n$, use the independently constructed row $f_i$
at every compatible coefficient $(p,q)$ with $p+n=q$.

Source: derived here.
-/
def leftCycle (n : ℤ) (i : Fin 2) : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) K n :=
  Cocycle.mk (Cochain.mk (fun _ _ _ => leftCoefficient i)) (n + 1) rfl
    (leftDifferential_zero n (n + 1) _)

/-- **Original right coefficient cocycle in an arbitrary integer degree.**

For index $i$ and integer $n$, use the independently constructed column $g_i$
at every compatible coefficient of $K\to G(K)$.

Source: derived here.
-/
def rightCycle (n : ℤ) (i : Fin 2) : Cocycle K ((G.mapHomologicalComplex (.up ℤ)).obj K) n :=
  Cocycle.mk (Cochain.mk (fun _ _ _ => rightCoefficient i)) (n + 1) rfl
    (rightDifferential_zero n (n + 1) _)

/-- **Actual original left Hom quotient class.**

The class $[f_i]_n$ is the native quotient class of the original row cocycle.

Source: derived here.
-/
def leftClass (n : ℤ) (i : Fin 2) := CohomologyClass.mk (leftCycle n i)

/-- **Actual original right Hom quotient class.**

The class $[g_i]_n$ is the native quotient class of the original column cocycle.

Source: derived here.
-/
def rightClass (n : ℤ) (i : Fin 2) := CohomologyClass.mk (rightCycle n i)

/-- **The raw Hom adjunction reads both independently constructed classes.**

For every integer $n$ and index $i$, the native quotient adjunction maps
$[f_i]_n$ to $[g_i]_n$, using the actual coefficient Hom-adjunction value.

Source: derived here.
-/
theorem leftClass_read (n : ℤ) (i : Fin 2) :
    adjunctionHomClassAddEquiv adj K K n (leftClass n i) = rightClass n i := by
  have hc : adjunctionHomCocycleAddEquiv adj K K n (leftCycle n i) = rightCycle n i := by
    apply Subtype.ext
    ext p q hpq : 1
    change adj.homEquiv N N (leftCoefficient i) = rightCoefficient i
    exact leftCoefficient_adjoint i
  rw [leftClass, adjunctionHomClassAddEquiv_mk, hc]
  rfl

/-- **The original first row class is nonzero in every integer degree.**

Every actual Hom differential is zero on these complexes. A boundary
representative of $[f_0]_n$ would therefore force its original coefficient $f_0$ to be zero.

Source: derived here.
-/
theorem leftClass_zero_ne_zero (n : ℤ) : leftClass n 0 ≠ 0 := by
  intro h
  obtain ⟨m, hm, z, hz⟩ := (CohomologyClass.mk_eq_zero_iff (leftCycle n 0)).1 h
  rw [leftDifferential_zero] at hz
  have he := congrArg (fun c : Cochain ((F.mapHomologicalComplex (.up ℤ)).obj K) K n =>
    c.v 0 n (zero_add n)) hz
  change (0 : F.obj N ⟶ N) = leftCoefficient 0 at he
  exact leftCoefficient_zero_ne_zero he.symm

/-- **The original first column class is nonzero in every integer degree.**

Its actual inverse raw adjunction is the nonzero original first row class.

Source: derived here.
-/
theorem rightClass_zero_ne_zero (n : ℤ) : rightClass n 0 ≠ 0 := by
  intro h
  have he : leftClass n 0 = 0 := (adjunctionHomClassAddEquiv adj K K n).injective (by
    rw [leftClass_read, h, map_zero])
  exact leftClass_zero_ne_zero n he

/-- **Actual left matrix action on the original quotient class.**

For $A_{jk}$ and row index $i$, its native source-complex precomposition
maps $[f_i]_n$ to $[f_k]_n$ when $j=i$, and to zero otherwise.

Source: derived here.
-/
theorem leftClass_matrix (n : ℤ) (i j k : Fin 2) :
    CohomologyClass.precompMap (((leftMatrix j k).mapHomologicalComplex (.up ℤ)).app K)
      (leftClass n i) = if j = i then leftClass n k else 0 := by
  rw [leftClass, CohomologyClass.precompMap_mk]
  by_cases h : j = i
  · rw [if_pos h]
    congr 1
    apply Subtype.ext
    ext p q hpq : 1
    simp only [Cocycle.precomp, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
    change (leftMatrix j k).app N ≫ leftCoefficient i = leftCoefficient k
    rw [leftMatrix_coefficient, if_pos h]
  · rw [if_neg h]
    have hz : (leftCycle n i).precomp (((leftMatrix j k).mapHomologicalComplex (.up ℤ)).app K) = 0 := by
      apply Subtype.ext
      ext p q hpq : 1
      simp only [Cocycle.precomp, Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.zero_v]
      change (leftMatrix j k).app N ≫ leftCoefficient i = 0
      rw [leftMatrix_coefficient, if_neg h]
    rw [hz, CohomologyClass.mk_zero]

/-- **Independent right matrix action on the original quotient class.**

The native target-complex postcomposition by $B_{jk}$ sends $[g_i]_n$
to $[g_k]_n$ when $j=i$ and to zero otherwise. This is read directly
from the independently constructed right coefficient columns.

Source: derived here.
-/
theorem rightClass_matrix (n : ℤ) (i j k : Fin 2) :
    CohomologyClass.postcompMap (((rightMatrix j k).mapHomologicalComplex (.up ℤ)).app K)
      (rightClass n i) = if j = i then rightClass n k else 0 := by
  rw [rightClass, CohomologyClass.postcompMap_mk]
  by_cases h : j = i
  · rw [if_pos h]
    congr 1
    apply Subtype.ext
    ext p q hpq : 1
    simp only [Cocycle.postcomp, Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
    change rightCoefficient i ≫ (rightMatrix j k).app N = rightCoefficient k
    rw [rightCoefficient_matrix, if_pos h]
  · rw [if_neg h]
    have hz : (rightCycle n i).postcomp (((rightMatrix j k).mapHomologicalComplex (.up ℤ)).app K) = 0 := by
      apply Subtype.ext
      ext p q hpq : 1
      simp only [Cocycle.postcomp, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.zero_v]
      change rightCoefficient i ≫ (rightMatrix j k).app N = 0
      rw [rightCoefficient_matrix, if_neg h]
    rw [hz, CohomologyClass.mk_zero]

/-- **The original native conjugate is used by the actual class square.**

The raw Hom adjunction of the left matrix class image is the original
right class followed by the transposed native mate, in every integer degree.

Source: derived here.
-/
theorem actual_native_class_square (n : ℤ) (i j k : Fin 2) :
    adjunctionHomClassAddEquiv adj K K n
        (CohomologyClass.precompMap (((leftMatrix j k).mapHomologicalComplex (.up ℤ)).app K)
          (leftClass n i)) =
      CohomologyClass.postcompMap (((rightMatrix j k).mapHomologicalComplex (.up ℤ)).app K)
        (rightClass n i) := by
  rw [adjunctionHomClassAddEquiv_conjugate, conjugate_leftMatrix, leftClass_read]

/-- **Ordered class actions return the original nonzero first row class.**

The original $E_{12}$ input followed by $E_{21}$ returns $[f_0]_n$.
The two source-complex precomposition maps have their actual reverse order.

Source: derived here.
-/
theorem ordered_left_class (n : ℤ) :
    CohomologyClass.precompMap ((matrixB.mapHomologicalComplex (.up ℤ)).app K)
      (CohomologyClass.precompMap ((matrixA.mapHomologicalComplex (.up ℤ)).app K)
        (leftClass n 0)) = leftClass n 0 := by
  rw [leftClass_matrix, if_pos rfl, leftClass_matrix, if_pos rfl]

/-- **The reversed first class action gives zero.**

The original $E_{21}$ action alone kills the first row class in every integer degree.

Source: derived here.
-/
theorem reversed_first_left_class_zero (n : ℤ) :
    CohomologyClass.precompMap ((matrixB.mapHomologicalComplex (.up ℤ)).app K)
      (leftClass n 0) = 0 := by
  rw [leftClass_matrix, if_neg (by decide)]

/-- **The ordered native class result is genuinely nonzero.**

The ordered two-input source class action has value $[f_0]_n\ne0$.

Source: derived here.
-/
theorem ordered_left_class_nonzero (n : ℤ) :
    CohomologyClass.precompMap ((matrixB.mapHomologicalComplex (.up ℤ)).app K)
      (CohomologyClass.precompMap ((matrixA.mapHomologicalComplex (.up ℤ)).app K)
        (leftClass n 0)) ≠ 0 := by
  rw [ordered_left_class]
  exact leftClass_zero_ne_zero n

/-- **Independent ordered native mate class actions return the first column class.**

The right class $[g_0]_n$ becomes $[g_1]_n$ under the mate of $E_{12}$,
then returns to $[g_0]_n$ under the mate of $E_{21}$.

Source: derived here.
-/
theorem ordered_right_class (n : ℤ) :
    CohomologyClass.postcompMap (((rightMatrix 1 0).mapHomologicalComplex (.up ℤ)).app K)
      (CohomologyClass.postcompMap (((rightMatrix 0 1).mapHomologicalComplex (.up ℤ)).app K)
        (rightClass n 0)) = rightClass n 0 := by
  rw [rightClass_matrix, if_pos rfl, rightClass_matrix, if_pos rfl]

/-- **The reversed first native mate class action is zero.**

The mate of the original $E_{21}$ input alone kills $[g_0]_n$.

Source: derived here.
-/
theorem reversed_first_right_class_zero (n : ℤ) :
    CohomologyClass.postcompMap (((rightMatrix 1 0).mapHomologicalComplex (.up ℤ)).app K)
      (rightClass n 0) = 0 := by
  rw [rightClass_matrix, if_neg (by decide)]

/-- **The independently computed ordered native mate class is nonzero.**

The ordered right-mate class action has value $[g_0]_n\ne0$ in every integer degree.

Source: derived here.
-/
theorem ordered_right_class_nonzero (n : ℤ) :
    CohomologyClass.postcompMap (((rightMatrix 1 0).mapHomologicalComplex (.up ℤ)).app K)
      (CohomologyClass.postcompMap (((rightMatrix 0 1).mapHomologicalComplex (.up ℤ)).app K)
        (rightClass n 0)) ≠ 0 := by
  rw [ordered_right_class]
  exact rightClass_zero_ne_zero n

end ModuleCat.ZModFourResidueAdjunction.FiniteCopyMatrix.HomClasses
