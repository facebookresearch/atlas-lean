/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring

/-!
# Internal polynomial loci

Let `R` be a commutative ring object in a braided cartesian monoidal category, and fix a unital
scalar map from a commutative ring `k` to the global elements of `R`. Restricting the scalar map
along the unique map to the tensor unit makes the generalized elements `T ⟶ R` a `k`-algebra
at every stage `T`. Polynomial evaluation in these algebras commutes with change of stage.

Given chosen products of copies of `R` indexed by the variables and by the equations,
coordinatewise evaluation gives a morphism between the two products. The equalizer of this
morphism and the constant zero tuple is also its pullback along the zero point. Its generalized
elements are precisely the tuples satisfying all the equations. Only the indicated products and
equalizer are required; in particular, finite products and equalizers suffice for finite systems.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit toUnit_unique)
open scoped CommRingObj RingObj

namespace CategoryTheory

universe v u uK uI uJ

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {k : Type uK} [CommRing k]

namespace PolynomialLocus

variable (R : C) [CommRingObj R] (σ : k →+* (𝟙_ C ⟶ R))

/-- The `k`-algebra of generalized elements `T ⟶ R` for a global scalar map `σ` into a
commutative ring object `R`. Its structure map sends `a` to `toUnit T ≫ σ a`. -/
@[instance_reducible]
def scalarAlgebra (T : C) : Algebra k (T ⟶ R) :=
  (((yonedaCommRingObj R).map (toUnit T).op).hom.comp σ).toAlgebra

/-- The scalar `a` at stage `T` is the restriction of the global scalar `σ a`. -/
@[simp]
theorem scalarAlgebra_algebraMap (T : C) (a : k) :
    letI := scalarAlgebra R σ T
    algebraMap k (T ⟶ R) a = toUnit T ≫ σ a :=
  rfl

/-- For the algebras induced by the same global scalar map `σ`, restriction along `q : S ⟶ T`
is the `k`-algebra homomorphism taking `x` to `q ≫ x`. -/
def scalarRestriction {S T : C} (q : S ⟶ T) :
    letI := scalarAlgebra R σ T
    letI := scalarAlgebra R σ S
    (T ⟶ R) →ₐ[k] (S ⟶ R) := by
  letI := scalarAlgebra R σ T
  letI := scalarAlgebra R σ S
  exact
    { ((yonedaCommRingObj R).map q.op).hom with
      commutes' := fun a ↦ by
        change q ≫ (toUnit T ≫ σ a) = toUnit S ≫ σ a
        rw [← Category.assoc, toUnit_unique (q ≫ toUnit T) (toUnit S)] }

/-- Restriction of a generalized element is precomposition by the parameter map. -/
@[simp]
theorem scalarRestriction_apply {S T : C} (q : S ⟶ T) (x : T ⟶ R) :
    scalarRestriction R σ q x = q ≫ x :=
  rfl

/-- Evaluate `p` on a tuple of generalized elements of a commutative ring object using the
stagewise `k`-algebra induced by the global scalar map `σ`. -/
def eval {I : Type uI} {T : C} (p : MvPolynomial I k) (x : I → (T ⟶ R)) : T ⟶ R :=
  letI := scalarAlgebra R σ T
  MvPolynomial.aeval x p

/-- Polynomial evaluation on generalized elements commutes with precomposition in the stage. -/
@[simp]
theorem comp_eval {I : Type uI} {S T : C} (q : S ⟶ T) (p : MvPolynomial I k)
    (x : I → (T ⟶ R)) : q ≫ eval R σ p x = eval R σ p (fun i ↦ q ≫ x i) := by
  let _ := scalarAlgebra R σ T
  let _ := scalarAlgebra R σ S
  exact MvPolynomial.comp_aeval_apply x (scalarRestriction R σ q) p

/-- Renaming the variables of `p` by `e` evaluates `p` on the tuple precomposed with `e`. -/
@[simp]
theorem eval_rename {I I' : Type*} {T : C} (e : I → I') (p : MvPolynomial I k)
    (x : I' → (T ⟶ R)) : eval R σ (MvPolynomial.rename e p) x = eval R σ p (x ∘ e) := by
  let _ := scalarAlgebra R σ T
  exact MvPolynomial.aeval_rename e x p

variable {I : Type uI} {J : Type uJ}
  [HasProduct (fun _ : I ↦ R)] [HasProduct (fun _ : J ↦ R)]

/-- With the indicated products of `R`, a family of polynomials defines the morphism
`R^I ⟶ R^J` obtained by evaluating each polynomial on the projections of `R^I`. -/
def tupleMap (p : J → MvPolynomial I k) : (∏ᶜ fun _ : I ↦ R) ⟶ (∏ᶜ fun _ : J ↦ R) :=
  Pi.lift (fun j ↦ eval R σ (p j) (Pi.π (fun _ : I ↦ R)))

/-- After precomposition by a generalized tuple `x`, the `j`-th coordinate of the polynomial
morphism is the evaluation of `p j` on the coordinates of `x`. -/
@[simp]
theorem comp_tupleMap_π (p : J → MvPolynomial I k) {T : C}
    (x : T ⟶ ∏ᶜ fun _ : I ↦ R) (j : J) :
    (x ≫ tupleMap R σ p) ≫ Pi.π (fun _ : J ↦ R) j =
      eval R σ (p j) (fun i ↦ x ≫ Pi.π (fun _ : I ↦ R) i) := by
  rw [Category.assoc, tupleMap, Pi.lift_comp_π, comp_eval]

/-- The global point of the product `R^J` with all coordinates zero. -/
def zeroPoint (J : Type*) [HasProduct (fun _ : J ↦ R)] : 𝟙_ C ⟶ ∏ᶜ fun _ : J ↦ R :=
  Pi.lift (fun _ : J ↦ (0 : 𝟙_ C ⟶ R))

/-- A generalized element of `R^I` maps to the zero tuple exactly when all the polynomials
vanish on its coordinates. -/
theorem comp_tupleMap_eq_zeroPoint_iff (p : J → MvPolynomial I k) {T : C}
    (x : T ⟶ ∏ᶜ fun _ : I ↦ R) :
    x ≫ tupleMap R σ p = toUnit T ≫ zeroPoint R J ↔
      ∀ j, eval R σ (p j) (fun i ↦ x ≫ Pi.π (fun _ : I ↦ R) i) = 0 := by
  have hz (j : J) : (toUnit T ≫ zeroPoint R J) ≫ Pi.π (fun _ : J ↦ R) j = 0 := by
    rw [Category.assoc, zeroPoint, Pi.lift_comp_π, AddMonObj.comp_zero]
  constructor
  · intro h j
    rw [← comp_tupleMap_π, h, hz]
  · intro h
    exact Pi.hom_ext _ _ (fun j ↦ (comp_tupleMap_π R σ p x j).trans ((h j).trans (hz j).symm))

end PolynomialLocus

open CategoryTheory.PolynomialLocus

variable (R : C) [CommRingObj R] (σ : k →+* (𝟙_ C ⟶ R))
  {I : Type uI} {J : Type uJ} [HasProduct (fun _ : I ↦ R)] [HasProduct (fun _ : J ↦ R)]
  (p : J → MvPolynomial I k)
  [HasEqualizer (tupleMap R σ p) (toUnit (∏ᶜ fun _ : I ↦ R) ≫ zeroPoint R J)]

/-- The common zero locus of `p` for a commutative ring object with global scalar map `σ`.
Given the products `R^I`, `R^J` and the indicated equalizer, it is the equalizer of evaluation
`R^I ⟶ R^J` and the constant zero tuple. -/
def polynomialLocus : C :=
  equalizer (tupleMap R σ p) (toUnit (∏ᶜ fun _ : I ↦ R) ≫ zeroPoint R J)

namespace polynomialLocus

/-- The inclusion of the common zero locus in the product of its coordinate objects. -/
def ι : polynomialLocus R σ p ⟶ ∏ᶜ fun _ : I ↦ R :=
  equalizer.ι _ _

/-- The inclusion of the common zero locus is a monomorphism. -/
instance : Mono (ι R σ p) := inferInstanceAs (Mono (equalizer.ι _ _))

/-- The `i`-th coordinate on the common zero locus. -/
def coord (i : I) : polynomialLocus R σ p ⟶ R :=
  ι R σ p ≫ Pi.π (fun _ : I ↦ R) i

/-- The defining square with the evaluation map and the zero point commutes. -/
theorem condition : ι R σ p ≫ tupleMap R σ p =
    toUnit (polynomialLocus R σ p) ≫ zeroPoint R J := by
  rw [← toUnit_unique (ι R σ p ≫ toUnit _) (toUnit (polynomialLocus R σ p)), Category.assoc]
  exact equalizer.condition _ _

/-- The coordinates of any generalized element of the common zero locus annihilate every
polynomial of the system. -/
theorem eval_coord {T : C} (z : T ⟶ polynomialLocus R σ p) (j : J) :
    eval R σ (p j) (fun i ↦ z ≫ coord R σ p i) = 0 := by
  have h : (z ≫ ι R σ p) ≫ tupleMap R σ p = toUnit T ≫ zeroPoint R J := by
    rw [Category.assoc, condition, ← Category.assoc, toUnit_unique (z ≫ toUnit _) (toUnit T)]
  simpa only [coord, Category.assoc] using (comp_tupleMap_eq_zeroPoint_iff R σ p _).mp h j

/-- A tuple of generalized elements annihilating all polynomials defines a morphism into the
locus with those coordinates. -/
def lift {T : C} (x : I → (T ⟶ R)) (hx : ∀ j, eval R σ (p j) x = 0) :
    T ⟶ polynomialLocus R σ p :=
  equalizer.lift (Pi.lift x) (by
    rw [← Category.assoc, toUnit_unique (Pi.lift x ≫ toUnit _) (toUnit T)]
    exact (comp_tupleMap_eq_zeroPoint_iff R σ p _).mpr (by
      simpa only [Pi.lift_comp_π] using hx))

/-- The inclusion composed with the lift of a solution is the product tuple of that solution. -/
@[reassoc (attr := simp)]
theorem lift_ι {T : C} (x : I → (T ⟶ R)) (hx : ∀ j, eval R σ (p j) x = 0) :
    lift R σ p x hx ≫ ι R σ p = Pi.lift x :=
  equalizer.lift_ι _ _

/-- The coordinates of the lift of a solution are the coordinates of the solution. -/
@[reassoc (attr := simp)]
theorem lift_coord {T : C} (x : I → (T ⟶ R)) (hx : ∀ j, eval R σ (p j) x = 0) (i : I) :
    lift R σ p x hx ≫ coord R σ p i = x i := by
  rw [coord, lift_ι_assoc, Pi.lift_comp_π]

/-- Generalized elements of the common zero locus are equal if all their coordinates agree. -/
@[ext]
theorem hom_ext {T : C} {z z' : T ⟶ polynomialLocus R σ p}
    (h : ∀ i, z ≫ coord R σ p i = z' ≫ coord R σ p i) : z = z' :=
  (cancel_mono (ι R σ p)).mp (Pi.hom_ext _ _ (fun i ↦ by
    simpa only [coord, Category.assoc] using h i))

/-- The square formed by the locus inclusion, the map to the terminal tensor unit, evaluation,
and the global zero tuple is a pullback. -/
theorem isPullback : IsPullback (ι R σ p) (toUnit _) (tupleMap R σ p) (zeroPoint R J) := by
  refine IsPullback.mk' (condition R σ p) ?_ ?_
  · intro _ _ _ h _
    exact (cancel_mono (ι R σ p)).mp h
  intro T a b h
  rw [toUnit_unique b (toUnit T)] at h
  refine ⟨lift R σ p _ ((comp_tupleMap_eq_zeroPoint_iff R σ p a).mp h), ?_, toUnit_unique _ _⟩
  rw [lift_ι]
  exact Pi.hom_ext _ _ (fun i ↦ Pi.lift_comp_π _ i)

/-- At any stage `T`, sending a morphism to its coordinates is a bijection from generalized
elements of the common zero locus to tuples annihilating every polynomial. The inverse is the
unique equalizer lift of the tuple. -/
def homEquiv (T : C) : (T ⟶ polynomialLocus R σ p) ≃
    {x : I → (T ⟶ R) // ∀ j, eval R σ (p j) x = 0} where
  toFun z := ⟨fun i ↦ z ≫ coord R σ p i, eval_coord R σ p z⟩
  invFun x := lift R σ p x.1 x.2
  left_inv _ := hom_ext R σ p (fun i ↦ lift_coord R σ p _ _ i)
  right_inv x := Subtype.ext (funext (lift_coord R σ p x.1 x.2))

/-- The forward classifier reads the coordinates of a generalized element. -/
@[simp]
theorem homEquiv_apply {T : C} (z : T ⟶ polynomialLocus R σ p) (i : I) :
    (homEquiv R σ p T z).1 i = z ≫ coord R σ p i :=
  rfl

/-- The inverse classifier has the prescribed solution coordinates. -/
@[simp]
theorem homEquiv_symm_coord {T : C} (x : {x : I → (T ⟶ R) // ∀ j, eval R σ (p j) x = 0})
    (i : I) : (homEquiv R σ p T).symm x ≫ coord R σ p i = x.1 i :=
  lift_coord R σ p x.1 x.2 i

/-- Under the classifier, precomposing by a parameter map restricts every coordinate by that
same map. -/
theorem homEquiv_comp {S T : C} (q : S ⟶ T) (z : T ⟶ polynomialLocus R σ p) :
    (homEquiv R σ p S (q ≫ z)).1 = fun i ↦ q ≫ (homEquiv R σ p T z).1 i :=
  funext (fun _ ↦ Category.assoc _ _ _)

/-- Restricting the lift of a solution gives the lift of the restricted solution. -/
theorem comp_lift {S T : C} (q : S ⟶ T) (x : I → (T ⟶ R))
    (hx : ∀ j, eval R σ (p j) x = 0) :
    q ≫ lift R σ p x hx = lift R σ p (fun i ↦ q ≫ x i) (fun j ↦ by
      rw [← PolynomialLocus.comp_eval, hx j, AddMonObj.comp_zero]) :=
  hom_ext R σ p (fun i ↦ by simp)

section Reindex

variable {I' J' : Type*} [HasProduct (fun _ : I' ↦ R)] [HasProduct (fun _ : J' ↦ R)]
  (e : I ≃ I') (d : J' ≃ J)
  [HasEqualizer (tupleMap R σ (fun j ↦ MvPolynomial.rename e (p (d j))))
    (toUnit (∏ᶜ fun _ : I' ↦ R) ≫ zeroPoint R J')]

/-- Relabelling the variables by `e` and the equations by `d` gives an isomorphism of the
common zero loci. In the forward direction, coordinate `i'` comes from coordinate `e.symm i'`;
in the inverse direction, coordinate `i` comes from coordinate `e i`. -/
def reindexIso : polynomialLocus R σ p ≅
    polynomialLocus R σ (fun j ↦ MvPolynomial.rename e (p (d j))) where
  hom := lift R σ _ (fun i' ↦ coord R σ p (e.symm i')) (fun j ↦ by
    simpa only [eval_rename, Function.comp_def, Equiv.symm_apply_apply, Category.id_comp] using
      eval_coord R σ p (𝟙 _) (d j))
  inv := lift R σ p (fun i ↦ coord R σ (fun j ↦ MvPolynomial.rename e (p (d j))) (e i)) (fun j ↦ by
    simpa only [eval_rename, Function.comp_def, Equiv.apply_symm_apply, Category.id_comp] using
      eval_coord R σ (fun j ↦ MvPolynomial.rename e (p (d j))) (𝟙 _) (d.symm j))
  hom_inv_id := hom_ext R σ p (fun i ↦ by simp)
  inv_hom_id := hom_ext R σ _ (fun i ↦ by simp)

/-- The forward reindexing isomorphism reads an old coordinate at the inverse variable label. -/
@[reassoc (attr := simp)]
theorem reindexIso_hom_coord (i' : I') :
    (reindexIso R σ p e d).hom ≫
        coord R σ (fun j ↦ MvPolynomial.rename e (p (d j))) i' = coord R σ p (e.symm i') := by
  simp only [reindexIso, lift_coord]

/-- The inverse reindexing isomorphism reads a new coordinate at the forward variable label. -/
@[reassoc (attr := simp)]
theorem reindexIso_inv_coord (i : I) :
    (reindexIso R σ p e d).inv ≫ coord R σ p i =
      coord R σ (fun j ↦ MvPolynomial.rename e (p (d j))) (e i) := by
  simp only [reindexIso, lift_coord]

end Reindex

end polynomialLocus

end CategoryTheory
