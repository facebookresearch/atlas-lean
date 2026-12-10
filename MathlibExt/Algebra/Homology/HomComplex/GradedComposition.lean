/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyComposition
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Composition of finite sums of Hom-complex cohomology classes

The direct sum of native cohomology classes admits source-first composition.
An additive degree map permits both the full integer grading and its
nonnegative restriction, without changing the underlying classes.
The unit is the class of the actual identity map of the complex.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe g v u r

namespace CochainComplex.HomComplex.CohomologyClass

variable {ι : Type g} [AddCommMonoid ι] [DecidableEq ι]
  {C : Type u} [Category.{v} C] [Preadditive C]
  (degree : ι →+ ℤ) {K L M N : CochainComplex C ℤ}

/-- Native Hom-complex cohomology, regraded by the supplied additive degree map. -/
abbrev Grade (K L : CochainComplex C ℤ) (i : ι) := CohomologyClass K L (degree i)

/-- Finite sums of native Hom-complex cohomology classes in the supplied grading. -/
abbrev Total (K L : CochainComplex C ℤ) := ⨁ i, Grade degree K L i

/-- Inclusion of one homogeneous native class into the total graded group. -/
abbrev «include» {i : ι} (x : Grade degree K L i) : Total degree K L :=
  DirectSum.of (Grade degree K L) i x

/-- The separately additive total composition induced by the native homogeneous product. -/
def totalCompHom : Total degree K L →+ (Total degree L M →+ Total degree K M) :=
  DirectSum.toAddMonoid fun i =>
    { toFun x := DirectSum.toAddMonoid fun j =>
        (DirectSum.of (Grade degree K M) (i + j)).comp
          (compAddMonoidHom (degree.map_add i j).symm x)
      map_zero' := by
        apply DirectSum.addHom_ext
        intro j y
        simp only [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, zero_comp, map_zero,
          AddMonoidHom.zero_apply]
      map_add' x x' := by
        apply DirectSum.addHom_ext
        intro j y
        simp only [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, add_comp, map_add,
          AddMonoidHom.add_apply] }

/-- Compose finite sums in source-first order. -/
def totalComp (x : Total degree K L) (y : Total degree L M) : Total degree K M :=
  totalCompHom degree x y

@[simp]
theorem totalComp_include {i j : ι} (x : Grade degree K L i) (y : Grade degree L M j) :
    totalComp degree («include» degree x) («include» degree y) =
      «include» degree (x.comp y (degree.map_add i j).symm) := by
  simp only [totalComp, totalCompHom, «include», DirectSum.toAddMonoid_of,
    AddMonoidHom.comp_apply]

@[simp]
theorem totalComp_zero (x : Total degree K L) : totalComp degree x (0 : Total degree L M) = 0 :=
  map_zero (totalCompHom degree x)

@[simp]
theorem zero_totalComp (y : Total degree L M) : totalComp degree (0 : Total degree K L) y = 0 := by
  exact congrArg (fun f : Total degree L M →+ Total degree K M => f y)
    (map_zero (totalCompHom degree))

theorem totalComp_add (x : Total degree K L) (y z : Total degree L M) :
    totalComp degree x (y + z) = totalComp degree x y + totalComp degree x z :=
  map_add (totalCompHom degree x) y z

theorem add_totalComp (x y : Total degree K L) (z : Total degree L M) :
    totalComp degree (x + y) z = totalComp degree x z + totalComp degree y z := by
  exact congrArg (fun f : Total degree L M →+ Total degree K M => f z)
    (map_add (totalCompHom degree) x y)

@[simp]
theorem neg_totalComp (x : Total degree K L) (y : Total degree L M) :
    totalComp degree (-x) y = -totalComp degree x y := by
  exact congrArg (fun f : Total degree L M →+ Total degree K M => f y)
    (map_neg (totalCompHom degree) x)

@[simp]
theorem totalComp_neg (x : Total degree K L) (y : Total degree L M) :
    totalComp degree x (-y) = -totalComp degree x y := map_neg (totalCompHom degree x) y

theorem totalComp_assoc (x : Total degree K L) (y : Total degree L M)
    (z : Total degree M N) :
    totalComp degree (totalComp degree x y) z = totalComp degree x (totalComp degree y z) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [zero_totalComp]
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => simp only [totalComp_zero, zero_totalComp]
    | of j y =>
      induction z using DirectSum.induction_on with
      | zero => simp only [totalComp_zero]
      | of k z =>
        simp only [totalComp_include]
        have h := comp_assoc x y z (degree.map_add i j).symm (degree.map_add j k).symm
          (show degree i + degree j + degree k = degree ((i + j) + k) by
            simp only [map_add])
        simpa only [add_assoc] using congrArg
          (DirectSum.of (Grade degree K N) ((i + j) + k)) h
      | add z z' hz hz' =>
        simp only [totalComp_add, hz, hz']
    | add y y' hy hy' =>
      simp only [totalComp_add, add_totalComp, hy, hy']
  | add x x' hx hx' =>
    simp only [add_totalComp, hx, hx']

/-- An actual complex map regarded as a class in grade zero. -/
def gradeOfHom (f : K ⟶ L) : Grade degree K L 0 := by
  simpa only [map_zero] using (mk (Cocycle.ofHom f))

@[simp]
theorem gradeOfHom_zero : gradeOfHom degree (0 : K ⟶ L) = 0 := by
  simp only [gradeOfHom, map_zero]
  have h : Cocycle.ofHom (0 : K ⟶ L) = 0 := by
    apply Cocycle.ext
    exact Cochain.ofHom_zero K L
  rw [h, mk_zero]

theorem gradeOfHom_add (f g : K ⟶ L) :
    gradeOfHom degree (f + g) = gradeOfHom degree f + gradeOfHom degree g := by
  simp only [gradeOfHom, map_zero]
  have h : Cocycle.ofHom (f + g) = Cocycle.ofHom f + Cocycle.ofHom g := by
    apply Cocycle.ext
    exact Cochain.ofHom_add f g
  rw [h, mk_add]

/-- The actual map in the total graded group, supported in grade zero. -/
def totalOfHom (f : K ⟶ L) : Total degree K L := «include» degree (gradeOfHom degree f)

/-- The grade-zero inclusion of actual maps is additive. -/
def totalOfHomAddHom : (K ⟶ L) →+ Total degree K L where
  toFun := totalOfHom degree
  map_zero' := by rw [totalOfHom, gradeOfHom_zero]; exact map_zero _
  map_add' f g := by rw [totalOfHom, gradeOfHom_add, map_add]; rfl

@[simp]
theorem totalOfHom_zero : totalOfHom degree (0 : K ⟶ L) = 0 :=
  map_zero (totalOfHomAddHom degree)

theorem totalOfHom_add (f g : K ⟶ L) :
    totalOfHom degree (f + g) = totalOfHom degree f + totalOfHom degree g :=
  map_add (totalOfHomAddHom degree) f g

@[simp]
theorem totalOfHom_comp (f : K ⟶ L) (g : L ⟶ M) :
    totalComp degree (totalOfHom degree f) (totalOfHom degree g) = totalOfHom degree (f ≫ g) := by
  simp only [totalOfHom, totalComp_include, gradeOfHom, map_zero, zero_add]
  rw [ofHom_comp]

@[simp]
theorem totalComp_id (x : Total degree K L) :
    totalComp degree x (totalOfHom degree (𝟙 L)) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [zero_totalComp]
  | of i x =>
    simp only [totalOfHom, totalComp_include, add_zero, gradeOfHom, map_zero]
    exact congrArg (DirectSum.of (Grade degree K L) i) (postcomp_id x)
  | add x y hx hy => simp only [add_totalComp, hx, hy]

@[simp]
theorem id_totalComp (x : Total degree K L) :
    totalComp degree (totalOfHom degree (𝟙 K)) x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [totalComp_zero]
  | of i x =>
    simp only [totalOfHom, totalComp_include, zero_add, gradeOfHom, map_zero]
    exact congrArg (DirectSum.of (Grade degree K L) i) (precomp_id x)
  | add x y hx hy => simp only [totalComp_add, hx, hy]

/-- Actual precomposition on the total graded group. -/
def totalPrecomp (f : K ⟶ L) : Total degree L M →+ Total degree K M :=
  totalCompHom degree (totalOfHom degree f)

/-- Actual postcomposition on the total graded group. -/
def totalPostcomp (f : L ⟶ M) : Total degree K L →+ Total degree K M :=
  (totalCompHom degree).flip (totalOfHom degree f)

@[simp]
theorem totalPrecomp_include (f : K ⟶ L) {i : ι} (x : Grade degree L M i) :
    totalPrecomp degree f («include» degree x) = «include» degree (x.precomp f) := by
  simp only [totalPrecomp, ← totalComp, totalOfHom, totalComp_include, zero_add,
    gradeOfHom, map_zero, precomp]

@[simp]
theorem totalPostcomp_include (f : L ⟶ M) {i : ι} (x : Grade degree K L i) :
    totalPostcomp degree f («include» degree x) = «include» degree (x.postcomp f) := by
  simp only [totalPostcomp, AddMonoidHom.flip_apply, ← totalComp, totalOfHom,
    totalComp_include, add_zero, gradeOfHom, map_zero, postcomp]

theorem totalComp_precomp (f : K ⟶ L) (x : Total degree L M) (y : Total degree M N) :
    totalPrecomp degree f (totalComp degree x y) =
      totalComp degree (totalPrecomp degree f x) y :=
  (totalComp_assoc degree (totalOfHom degree f) x y).symm

theorem totalComp_postcomp (x : Total degree K L) (y : Total degree L M) (f : M ⟶ N) :
    totalPostcomp degree f (totalComp degree x y) =
      totalComp degree x (totalPostcomp degree f y) :=
  totalComp_assoc degree x y (totalOfHom degree f)

theorem totalComp_middle (x : Total degree K L) (f : L ⟶ M) (y : Total degree M N) :
    totalComp degree (totalPostcomp degree f x) y =
      totalComp degree x (totalPrecomp degree f y) :=
  totalComp_assoc degree x (totalOfHom degree f) y

section Scalar

variable {R : Type r} [Ring R] [Linear R C]

theorem smul_totalComp (r : R) (x : Total degree K L) (y : Total degree L M) :
    totalComp degree (r • x) y = r • totalComp degree x y := by
  induction x using DirectSum.induction_on with
  | zero => simp only [smul_zero, zero_totalComp]
  | of i x =>
    rw [← DirectSum.of_smul]
    induction y using DirectSum.induction_on with
    | zero => simp only [totalComp_zero, smul_zero]
    | of j y => simp only [totalComp_include, smul_comp, DirectSum.of_smul]
    | add y z hy hz => simp only [totalComp_add, hy, hz, smul_add]
  | add x z hx hz => simp only [smul_add, add_totalComp, hx, hz]

theorem totalComp_smul (x : Total degree K L) (r : R) (y : Total degree L M) :
    totalComp degree x (r • y) = r • totalComp degree x y := by
  induction y using DirectSum.induction_on with
  | zero => simp only [smul_zero, totalComp_zero]
  | of j y =>
    rw [← DirectSum.of_smul]
    induction x using DirectSum.induction_on with
    | zero => simp only [zero_totalComp, smul_zero]
    | of i x => simp only [totalComp_include, comp_smul, DirectSum.of_smul]
    | add x z hx hz => simp only [add_totalComp, hx, hz, smul_add]
  | add y z hy hz => simp only [smul_add, totalComp_add, hy, hz]

end Scalar
end CochainComplex.HomComplex.CohomologyClass
