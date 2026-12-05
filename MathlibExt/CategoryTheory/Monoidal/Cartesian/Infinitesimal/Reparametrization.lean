/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherInfinitesimals

/-!
# Reparametrizations of finite first-order infinitesimals

In a braided cartesian monoidal category, let `R` be a commutative ring object. At any
parameter object `T`, write `x_i : T ⟶ R` for the coordinates of an element of `D(n)`;
then `x_i * x_j = 0` for all `i, j`. Taking any finite family of linear combinations
of the `x_i`, with coefficients in the ring `T ⟶ R`, again gives a pairwise-zero tuple.
These maps have the usual coefficient composition and commute with restriction in `T`.

The maps of infinitesimal objects include zero, axes, coordinate projections, diagonal,
fold (sum of all coordinates), coordinate selection with repetition or zero padding,
permutation, and multiplication by an internal scalar. The assumptions are the products and
equalizers defining the objects in each map. No closed structure or infinitesimal linearity
hypothesis is needed to construct these maps.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Math. Soc. Lecture Note Ser. 333,
  Cambridge University Press, 2006, §§I.4 and I.6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit fst snd)
open scoped CommRingObj RingObj

namespace CategoryTheory.pairwiseInfinitesimals

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R]

private theorem sumProducts_mul_eq_zero {A : Type*} [CommSemiring A] {n : ℕ}
    (x a b : Fin n → A) (hx : ∀ i j, x i * x j = 0) :
    (∑ i, a i * x i) * (∑ j, b j * x j) = 0 := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [mul_mul_mul_comm, hx, mul_zero]

private theorem comp_sum {I : Type*} [Fintype I] {S T : C} (q : S ⟶ T) (x : I → (T ⟶ R)) :
    q ≫ (∑ i, x i) = ∑ i, q ≫ x i :=
  map_sum ((yonedaCommRingObj R).map q.op).hom x Finset.univ

variable (n : ℕ) [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (1 + 1) → Fin n ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations 1 n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (1 + 1) → Fin n))]

open CategoryTheory.higherInfinitesimalsTuple

/-- A tuple at stage `T` whose coordinates have pairwise zero products lifts to `D(n)`
via the inverse of the pairwise classifier. -/
def liftPairwise {T : C} (x : Fin n → (T ⟶ R)) (hx : ∀ i j, x i * x j = 0) :
    T ⟶ pairwiseInfinitesimals R n :=
  (pairwiseInfinitesimals.homEquiv R n T).symm ⟨x, hx⟩

/-- The lift of a pairwise-zero tuple has exactly the input coordinates. -/
@[reassoc (attr := simp)]
theorem liftPairwise_coord {T : C} (x : Fin n → (T ⟶ R))
    (hx : ∀ i j, x i * x j = 0) (i : Fin n) :
    liftPairwise R n x hx ≫ coord R 1 n i = x i :=
  congrArg (fun y ↦ y.val i) ((pairwiseInfinitesimals.homEquiv R n T).apply_symm_apply ⟨x, hx⟩)

private theorem coord_mul_coord {T : C} (x : T ⟶ pairwiseInfinitesimals R n) (i j : Fin n) :
    (x ≫ coord R 1 n i) * (x ≫ coord R 1 n j) = 0 :=
  (pairwiseInfinitesimals.homEquiv R n T x).2 i j

/-- The basepoint of `D(n)` is the global element with every coordinate zero. -/
def basePoint : 𝟙_ C ⟶ pairwiseInfinitesimals R n :=
  liftPairwise R n (fun _ ↦ 0) (fun _ _ ↦ zero_mul 0)

/-- The global basepoint of `D(n)` has zero in each coordinate. -/
@[reassoc (attr := simp)]
theorem basePoint_coord (i : Fin n) : basePoint R n ≫ coord R 1 n i = 0 := by
  simp only [basePoint, liftPairwise_coord]

section SquareZero

variable [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

/-- The `i`-th projection `D(n) ⟶ D` is the square-zero lift of the `i`-th coordinate. -/
def project (i : Fin n) : pairwiseInfinitesimals R n ⟶ firstOrderInfinitesimals R :=
  firstOrderInfinitesimals.lift (coord R 1 n i) (by
    simpa only [Category.id_comp] using coord_mul_coord R n (𝟙 _) i i)

/-- The projection onto the `i`-th copy of `D`, followed by the inclusion into `R`, reads the
`i`-th coordinate of `D(n)`. -/
@[reassoc (attr := simp)]
theorem project_ι (i : Fin n) : project R n i ≫ firstOrderInfinitesimals.ι R = coord R 1 n i := by
  simp only [project, firstOrderInfinitesimals.lift_ι]

/-- The `i`-th axis `D ⟶ D(n)` puts the input in coordinate `i` and zero in the rest. -/
def axis (i : Fin n) : firstOrderInfinitesimals R ⟶ pairwiseInfinitesimals R n :=
  liftPairwise R n (fun j ↦ if j = i then firstOrderInfinitesimals.ι R else 0) (fun j k ↦ by
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [hj, hk, firstOrderInfinitesimals.ι_mul_ι])

/-- The `j`-th coordinate on the `i`-th axis is the input if `j = i`, and zero otherwise. -/
@[reassoc (attr := simp)]
theorem axis_coord (i j : Fin n) : axis R n i ≫ coord R 1 n j =
    if j = i then firstOrderInfinitesimals.ι R else 0 := by
  simp only [axis, liftPairwise_coord]

/-- The diagonal `D ⟶ D(n)` puts the same square-zero input in every coordinate. -/
def diagonal : firstOrderInfinitesimals R ⟶ pairwiseInfinitesimals R n :=
  liftPairwise R n (fun _ ↦ firstOrderInfinitesimals.ι R)
    (fun _ _ ↦ firstOrderInfinitesimals.ι_mul_ι R)

/-- Every coordinate on the diagonal is the input. -/
@[reassoc (attr := simp)]
theorem diagonal_coord (i : Fin n) :
    diagonal R n ≫ coord R 1 n i = firstOrderInfinitesimals.ι R := by
  simp only [diagonal, liftPairwise_coord]

/-- The fold `D(n) ⟶ D` sums the coordinates. Their pairwise products being zero ensures
that the sum is square-zero, including for the empty tuple. -/
def fold : pairwiseInfinitesimals R n ⟶ firstOrderInfinitesimals R :=
  firstOrderInfinitesimals.lift (∑ i, coord R 1 n i) (by
    simpa only [one_mul, Category.id_comp] using
      sumProducts_mul_eq_zero (fun i ↦ 𝟙 (pairwiseInfinitesimals R n) ≫ coord R 1 n i)
        (fun _ ↦ 1) (fun _ ↦ 1) (coord_mul_coord R n (𝟙 _)))

/-- The coordinate of the fold is the sum of the coordinates. -/
@[reassoc (attr := simp)]
theorem fold_ι : fold R n ≫ firstOrderInfinitesimals.ι R = ∑ i, coord R 1 n i := by
  simp only [fold, firstOrderInfinitesimals.lift_ι]

/-- At any stage, the fold sums the coordinates of the given generalized tuple. -/
theorem comp_fold_ι {T : C} (x : T ⟶ pairwiseInfinitesimals R n) :
    x ≫ fold R n ≫ firstOrderInfinitesimals.ι R = ∑ i, x ≫ coord R 1 n i := by
  rw [fold_ι, comp_sum]

/-- Every coordinate projection sends the basepoint to the zero of `D`. -/
@[reassoc (attr := simp)]
theorem basePoint_project (i : Fin n) :
    basePoint R n ≫ project R n i = firstOrderInfinitesimals.zero R :=
  firstOrderInfinitesimals.hom_ext (by simp)

/-- The `i`-th projection is a retraction of the `i`-th axis. -/
@[reassoc (attr := simp)]
theorem axis_project (i : Fin n) : axis R n i ≫ project R n i = 𝟙 _ :=
  firstOrderInfinitesimals.hom_ext (by simp)

/-- A projection onto a different axis is the constant map at zero. -/
@[reassoc]
theorem axis_project_of_ne (i j : Fin n) (h : j ≠ i) :
    axis R n i ≫ project R n j = toUnit _ ≫ firstOrderInfinitesimals.zero R :=
  firstOrderInfinitesimals.hom_ext (by simp [h, AddMonObj.comp_zero])

/-- Every coordinate projection is a retraction of the diagonal. -/
@[reassoc (attr := simp)]
theorem diagonal_project (i : Fin n) : diagonal R n ≫ project R n i = 𝟙 _ :=
  firstOrderInfinitesimals.hom_ext (by simp)

/-- Every axis sends the zero point of `D` to the basepoint of `D(n)`. -/
@[reassoc (attr := simp)]
theorem zero_axis (i : Fin n) :
    firstOrderInfinitesimals.zero R ≫ axis R n i = basePoint R n := by
  apply higherInfinitesimalsTuple.hom_ext R 1 n
  intro j
  by_cases h : j = i <;> simp [h, AddMonObj.comp_zero]

/-- The diagonal sends the zero point of `D` to the basepoint of `D(n)`. -/
@[reassoc (attr := simp)]
theorem zero_diagonal : firstOrderInfinitesimals.zero R ≫ diagonal R n = basePoint R n :=
  higherInfinitesimalsTuple.hom_ext R 1 n (fun _ ↦ by simp)

/-- The fold sends the basepoint to the zero point of `D`. -/
@[reassoc (attr := simp)]
theorem basePoint_fold : basePoint R n ≫ fold R n = firstOrderInfinitesimals.zero R := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, comp_fold_ι, firstOrderInfinitesimals.zero_ι]
  simp

/-- The fold is a retraction of each axis. -/
@[reassoc (attr := simp)]
theorem axis_fold (i : Fin n) : axis R n i ≫ fold R n = 𝟙 _ := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, comp_fold_ι]
  simp

end SquareZero

/-- Multiplication by an internal scalar on `D(n)`, defined on `R ⊗ D(n)` by multiplying each
coordinate of the infinitesimal tuple by the scalar. -/
def scale : R ⊗ pairwiseInfinitesimals R n ⟶ pairwiseInfinitesimals R n :=
  liftPairwise R n (fun i ↦ fst _ _ * (snd _ _ ≫ coord R 1 n i)) (fun i j ↦ by
    rw [mul_mul_mul_comm, coord_mul_coord R n (snd _ _) i j, mul_zero])

/-- The `i`-th coordinate of the scale morphism is the scalar times the `i`-th input coordinate. -/
@[reassoc (attr := simp)]
theorem scale_coord (i : Fin n) : scale R n ≫ coord R 1 n i =
    fst _ _ * (snd _ _ ≫ coord R 1 n i) := by
  simp only [scale, liftPairwise_coord]

/-- For a parameter-dependent scalar and tuple, the coordinate of their scaling is the
pointwise product of the scalar and the tuple coordinate. -/
theorem lift_scale_coord {T : C} (r : T ⟶ R) (x : T ⟶ pairwiseInfinitesimals R n) (i : Fin n) :
    CartesianMonoidalCategory.lift r x ≫ scale R n ≫ coord R 1 n i = r * (x ≫ coord R 1 n i) := by
  rw [scale_coord, MonObj.comp_mul, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd_assoc]

/-- Scaling by the unit at any parameter object is the identity on the tuple. -/
theorem scale_one {T : C} (x : T ⟶ pairwiseInfinitesimals R n) :
    CartesianMonoidalCategory.lift (1 : T ⟶ R) x ≫ scale R n = x :=
  higherInfinitesimalsTuple.hom_ext R 1 n (fun i ↦ by
    simp only [Category.assoc, lift_scale_coord, one_mul])

/-- Scaling by zero at any parameter object gives the constant tuple at the basepoint. -/
theorem scale_zero {T : C} (x : T ⟶ pairwiseInfinitesimals R n) :
    CartesianMonoidalCategory.lift (0 : T ⟶ R) x ≫ scale R n = toUnit T ≫ basePoint R n :=
  higherInfinitesimalsTuple.hom_ext R 1 n (fun i ↦ by
    simp only [Category.assoc, lift_scale_coord, zero_mul, basePoint_coord, AddMonObj.comp_zero])

/-- At any parameter object, scaling twice composes by multiplying the two scalars. -/
theorem scale_scale {T : C} (r s : T ⟶ R) (x : T ⟶ pairwiseInfinitesimals R n) :
    CartesianMonoidalCategory.lift r (CartesianMonoidalCategory.lift s x ≫ scale R n) ≫
      scale R n = CartesianMonoidalCategory.lift (r * s) x ≫ scale R n :=
  higherInfinitesimalsTuple.hom_ext R 1 n (fun i ↦ by
    simp only [Category.assoc, lift_scale_coord, mul_assoc])

section Target

variable (m : ℕ) [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (1 + 1) → Fin m ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations 1 m))
    (toUnit (∏ᶜ fun _ : Fin m ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (1 + 1) → Fin m))]

/-- At a common stage, each row of a matrix of generalized scalars gives one linear combination
of the coordinates of an element of `D(n)`. These combinations define an element of `D(m)`. -/
def reparametrize {T : C} (a : Fin m → Fin n → (T ⟶ R)) (x : T ⟶ pairwiseInfinitesimals R n) :
    T ⟶ pairwiseInfinitesimals R m :=
  liftPairwise R m (fun j ↦ ∑ i, a j i * (x ≫ coord R 1 n i)) (by
    intro j k
    exact sumProducts_mul_eq_zero _ (a j) (a k) (coord_mul_coord R n x))

/-- The `j`-th coordinate of the reparametrized tuple is the sum of the coordinates weighted
by row `j` of the scalar matrix. -/
@[reassoc (attr := simp)]
theorem reparametrize_coord {T : C} (a : Fin m → Fin n → (T ⟶ R))
    (x : T ⟶ pairwiseInfinitesimals R n) (j : Fin m) :
    reparametrize R n m a x ≫ coord R 1 m j = ∑ i, a j i * (x ≫ coord R 1 n i) := by
  simp only [reparametrize, liftPairwise_coord]

/-- Restricting a reparametrization along a stage map simultaneously restricts all its
coefficients and the input tuple. -/
theorem comp_reparametrize {S T : C} (q : S ⟶ T) (a : Fin m → Fin n → (T ⟶ R))
    (x : T ⟶ pairwiseInfinitesimals R n) :
    q ≫ reparametrize R n m a x = reparametrize R n m (fun j i ↦ q ≫ a j i) (q ≫ x) :=
  higherInfinitesimalsTuple.hom_ext R 1 m (fun j ↦ by
    simp only [Category.assoc, reparametrize_coord, comp_sum, MonObj.comp_mul])

/-- For a matrix of coefficients on `S`, the morphism `S ⊗ D(n) ⟶ D(m)` applies that
matrix at the given parameter and infinitesimal tuple. -/
def parameterMap (S : C) (a : Fin m → Fin n → (S ⟶ R)) :
    S ⊗ pairwiseInfinitesimals R n ⟶ pairwiseInfinitesimals R m :=
  reparametrize R n m (fun j i ↦ fst S _ ≫ a j i) (snd S _)

/-- At a generalized parameter `q : T ⟶ S`, the `j`-th output coordinate of `parameterMap`
uses row `j` of the matrix restricted along `q`. -/
theorem lift_parameterMap_coord {S T : C} (q : T ⟶ S) (a : Fin m → Fin n → (S ⟶ R))
    (x : T ⟶ pairwiseInfinitesimals R n) (j : Fin m) :
    CartesianMonoidalCategory.lift q x ≫ parameterMap R n m S a ≫ coord R 1 m j =
      ∑ i, (q ≫ a j i) * (x ≫ coord R 1 n i) := by
  simp only [parameterMap, reparametrize_coord, comp_sum, MonObj.comp_mul,
    CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc]

/-- A zero matrix sends every generalized infinitesimal tuple to the constant basepoint. -/
theorem reparametrize_zero {T : C} (x : T ⟶ pairwiseInfinitesimals R n) :
    reparametrize R n m (fun _ _ ↦ 0) x = toUnit T ≫ basePoint R m :=
  higherInfinitesimalsTuple.hom_ext R 1 m (fun j ↦ by
    simp only [reparametrize_coord, zero_mul, Finset.sum_const_zero,
      Category.assoc, basePoint_coord, AddMonObj.comp_zero])

/-- A selection with repeats or zero padding is a morphism `D(n) ⟶ D(m)`. Output coordinate `j`
reads input coordinate `i` if `f j = some i`, and is zero if `f j = none`. -/
def select (f : Fin m → Option (Fin n)) : pairwiseInfinitesimals R n ⟶ pairwiseInfinitesimals R m :=
  liftPairwise R m (fun j ↦ (f j).elim 0 (coord R 1 n)) (fun j k ↦ by
    cases f j <;> cases f k <;> simp only [Option.elim, zero_mul, mul_zero]
    simpa only [Category.id_comp] using coord_mul_coord R n (𝟙 _) _ _)

/-- The `j`-th coordinate after selection is the prescribed coordinate or zero. -/
@[reassoc (attr := simp)]
theorem select_coord (f : Fin m → Option (Fin n)) (j : Fin m) :
    select R n m f ≫ coord R 1 m j = (f j).elim 0 (coord R 1 n) := by
  simp only [select, liftPairwise_coord]

/-- Selection, repetition and zero padding send the basepoint to the basepoint. -/
@[reassoc (attr := simp)]
theorem basePoint_select (f : Fin m → Option (Fin n)) :
    basePoint R n ≫ select R n m f = basePoint R m :=
  higherInfinitesimalsTuple.hom_ext R 1 m (fun j ↦ by
    cases hj : f j <;> simp [hj, AddMonObj.comp_zero])

section Composition

variable (l : ℕ) [HasProduct (fun _ : Fin l ↦ R)]
  [HasProduct (fun _ : Fin (1 + 1) → Fin l ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations 1 l))
    (toUnit (∏ᶜ fun _ : Fin l ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (1 + 1) → Fin l))]

/-- Two successive reparametrizations at the same stage are the reparametrization with the
matrix product of their coefficients, with the second matrix on the left. -/
theorem reparametrize_reparametrize {T : C} (b : Fin l → Fin m → (T ⟶ R))
    (a : Fin m → Fin n → (T ⟶ R)) (x : T ⟶ pairwiseInfinitesimals R n) :
    reparametrize R m l b (reparametrize R n m a x) =
      reparametrize R n l (fun k i ↦ ∑ j, b k j * a j i) x := by
  apply higherInfinitesimalsTuple.hom_ext R 1 l
  intro k
  simp only [reparametrize_coord]
  calc
    (∑ j, b k j * ∑ i, a j i * (x ≫ coord R 1 n i)) =
      ∑ j, ∑ i, (b k j * a j i) * (x ≫ coord R 1 n i) := by
        simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∑ j, (b k j * a j i) * (x ≫ coord R 1 n i) := Finset.sum_comm
    _ = ∑ i, (∑ j, b k j * a j i) * (x ≫ coord R 1 n i) := by simp only [Finset.sum_mul]

end Composition

end Target

/-- Relabel the coordinates of `D(n)` by a permutation `e`: input coordinate `i` moves to
coordinate `e i`, so an output coordinate reads the input at the inverse label. -/
def permute (e : Equiv.Perm (Fin n)) : pairwiseInfinitesimals R n ⟶ pairwiseInfinitesimals R n :=
  select R n n (fun j ↦ some (e.symm j))

/-- The output coordinate of a permutation reads the input at the inverse label. -/
@[reassoc (attr := simp)]
theorem permute_coord (e : Equiv.Perm (Fin n)) (j : Fin n) :
    permute R n e ≫ coord R 1 n j = coord R 1 n (e.symm j) := by
  simp [permute]

/-- The identity relabelling fixes every tuple. -/
@[simp]
theorem permute_refl : permute R n (Equiv.refl (Fin n)) = 𝟙 _ :=
  higherInfinitesimalsTuple.hom_ext R 1 n (fun _ ↦ by simp)

/-- Successive coordinate relabellings compose in geometric order. -/
@[reassoc]
theorem permute_comp (e f : Equiv.Perm (Fin n)) :
    permute R n e ≫ permute R n f = permute R n (e.trans f) :=
  higherInfinitesimalsTuple.hom_ext R 1 n (fun _ ↦ by simp)

/-- Permutations fix the basepoint. -/
@[reassoc (attr := simp)]
theorem basePoint_permute (e : Equiv.Perm (Fin n)) :
    basePoint R n ≫ permute R n e = basePoint R n :=
  basePoint_select R n n _

section PermuteSquareZero

variable [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

/-- A coordinate permutation carries axis `i` to axis `e i`. -/
@[reassoc (attr := simp)]
theorem axis_permute (e : Equiv.Perm (Fin n)) (i : Fin n) :
    axis R n i ≫ permute R n e = axis R n (e i) :=
  higherInfinitesimalsTuple.hom_ext R 1 n (fun j ↦ by simp [Equiv.symm_apply_eq])

/-- The diagonal has all coordinates equal, so every relabelling fixes it. -/
@[reassoc (attr := simp)]
theorem diagonal_permute (e : Equiv.Perm (Fin n)) : diagonal R n ≫ permute R n e = diagonal R n :=
  higherInfinitesimalsTuple.hom_ext R 1 n (fun _ ↦ by simp)

/-- Relabelling before folding leaves the sum of the coordinates unchanged. -/
@[reassoc (attr := simp)]
theorem permute_fold (e : Equiv.Perm (Fin n)) : permute R n e ≫ fold R n = fold R n := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, comp_fold_ι, fold_ι]
  simp only [permute_coord]
  exact Equiv.sum_comp e.symm _

end PermuteSquareZero

end CategoryTheory.pairwiseInfinitesimals
