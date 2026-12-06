/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PolynomialLocus
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZero

/-!
# Higher infinitesimals

The order-`r` infinitesimal object `D_r` is the equalizer of `x ↦ x^(r+1)` and zero in an
internal ring. In an internal commutative ring, `D_r(n)` is the common zero locus of all
products of `r+1` coordinates from `R^n`, with repetitions allowed. Equivalently, every
monomial of total degree `r+1` vanishes. Its first-order case `D(n)` imposes all pairwise
products, not just the square of each coordinate. The comparison from `D_r(n)` to the product
of `n` copies of `D_r` retains coordinates and in general is not invertible.

The constructions require only their displayed products and equalizers; no characteristic
assumption, cartesian closed structure or Kock–Lawvere axiom is used.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Math. Soc. Lecture Note Ser. 333,
  Cambridge University Press, 2006, §§I.3, I.4, I.6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit toUnit_unique)
open scoped CommRingObj RingObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Ring

variable (R : C) [RingObj R] (order : ℕ)
  [HasEqualizer ((𝟙 R : R ⟶ R) ^ (order + 1)) (0 : R ⟶ R)]

/-- For a ring object `R` with the indicated equalizer, `D_r` is the equalizer of
`x ↦ x^(r+1)` and zero, where `r = order`. -/
def higherInfinitesimals : C :=
  equalizer ((𝟙 R : R ⟶ R) ^ (order + 1)) (0 : R ⟶ R)

namespace higherInfinitesimals

/-- The inclusion of the order-`r` infinitesimals `D_r` in the ring object `R`. -/
def ι : higherInfinitesimals R order ⟶ R := equalizer.ι _ _

/-- The inclusion of the order-`r` infinitesimals is monic. -/
instance : Mono (ι R order) := inferInstanceAs (Mono (equalizer.ι _ _))

/-- The coordinate of any generalized element of `D_r` has `(r+1)`-st power zero. -/
theorem comp_ι_pow {T : C} (x : T ⟶ higherInfinitesimals R order) :
    (x ≫ ι R order) ^ (order + 1) = 0 := by
  rw [← Category.comp_id (x ≫ ι R order), ← MonObj.comp_pow, Category.assoc,
    show ι R order ≫ (𝟙 R : R ⟶ R) ^ (order + 1) = ι R order ≫ 0 from equalizer.condition _ _,
    AddMonObj.comp_zero, AddMonObj.comp_zero]

/-- Lift a generalized element with `(r+1)`-st power zero to `D_r`. -/
def lift {T : C} (x : T ⟶ R) (hx : x ^ (order + 1) = 0) : T ⟶ higherInfinitesimals R order :=
  equalizer.lift x (by rw [MonObj.comp_pow, Category.comp_id, hx, AddMonObj.comp_zero])

/-- The lift of a generalized element of `R` to `D_r` has that element as its coordinate. -/
@[reassoc (attr := simp)]
theorem lift_ι {T : C} (x : T ⟶ R) (hx : x ^ (order + 1) = 0) :
    lift R order x hx ≫ ι R order = x := equalizer.lift_ι _ _

/-- At any stage `T`, the generalized elements of `D_r` correspond bijectively to the
morphisms `x : T ⟶ R` with `x^(r+1) = 0`, by the equalizer inclusion and its lift. -/
def homEquiv (T : C) : (T ⟶ higherInfinitesimals R order) ≃
    {x : T ⟶ R // x ^ (order + 1) = 0} where
  toFun x := ⟨x ≫ ι R order, comp_ι_pow R order x⟩
  invFun x := lift R order x.1 x.2
  left_inv _ := (cancel_mono (ι R order)).mp (lift_ι R order _ _)
  right_inv _ := Subtype.ext (lift_ι R order _ _)

/-- The coordinate classifier for `D_r` commutes with precomposition in the stage. -/
theorem homEquiv_comp {S T : C} (q : S ⟶ T) (x : T ⟶ higherInfinitesimals R order) :
    (homEquiv R order S (q ≫ x)).1 = q ≫ (homEquiv R order T x).1 :=
  Category.assoc _ _ _

end higherInfinitesimals

end Ring

namespace higherInfinitesimals

variable (R : C) [RingObj R]

section First

variable [HasEqualizer ((𝟙 R : R ⟶ R) ^ (1 + 1 : ℕ)) (0 : R ⟶ R)]
  [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

/-- With both indicated equalizers, `D_1` is canonically isomorphic to the square-zero object
`D`, via the inclusions into `R`. -/
def oneIso : higherInfinitesimals R 1 ≅ firstOrderInfinitesimals R where
  hom := firstOrderInfinitesimals.lift (ι R 1) (by
    simpa only [show (1 + 1 : ℕ) = 2 from rfl, pow_two, Category.id_comp] using
      comp_ι_pow R 1 (𝟙 _))
  inv := lift R 1 (firstOrderInfinitesimals.ι R) (by
    simpa only [show (1 + 1 : ℕ) = 2 from rfl, pow_two] using
      firstOrderInfinitesimals.ι_mul_ι R)
  hom_inv_id := (cancel_mono (ι R 1)).mp (by simp)
  inv_hom_id := firstOrderInfinitesimals.hom_ext (by simp)

/-- The isomorphism from `D_1` to `D` preserves the coordinate into `R`. -/
@[reassoc (attr := simp)]
theorem oneIso_hom_ι : (oneIso R).hom ≫ firstOrderInfinitesimals.ι R = ι R 1 := by
  simp only [oneIso, firstOrderInfinitesimals.lift_ι]

/-- The inverse isomorphism from `D` to `D_1` preserves the coordinate into `R`. -/
@[reassoc (attr := simp)]
theorem oneIso_inv_ι : (oneIso R).inv ≫ ι R 1 = firstOrderInfinitesimals.ι R := by
  simp only [oneIso, lift_ι]

end First

section Zero

variable [HasEqualizer ((𝟙 R : R ⟶ R) ^ (0 + 1 : ℕ)) (0 : R ⟶ R)]

/-- The inclusion of `D_0` into `R` is the zero coordinate. -/
theorem zero_ι : ι R 0 = 0 := by
  simpa only [show (0 + 1 : ℕ) = 1 from rfl, pow_one, Category.id_comp] using
    comp_ι_pow R 0 (𝟙 _)

/-- The locus `D_0` is the terminal object embedded into `R` at zero. The inverse of the
unique map to the tensor unit is the lift of the global zero. -/
def zeroIso : higherInfinitesimals R 0 ≅ 𝟙_ C where
  hom := toUnit _
  inv := lift R 0 0 (by simp)
  hom_inv_id := (cancel_mono (ι R 0)).mp (by simp [zero_ι, AddMonObj.comp_zero])
  inv_hom_id := toUnit_unique _ _

/-- The inverse of the terminal-object comparison for `D_0` has global coordinate zero. -/
@[reassoc (attr := simp)]
theorem zeroIso_inv_ι : (zeroIso R).inv ≫ ι R 0 = 0 := by
  simp only [zeroIso, lift_ι]

end Zero

end higherInfinitesimals

/-- The equation indexed by `a : Fin (r+1) → Fin n` is the product of the corresponding
variables in the integer polynomial ring. The index function need not be injective. -/
def higherInfinitesimalEquations (order n : ℕ) (a : Fin (order + 1) → Fin n) :
    MvPolynomial (Fin n) ℤ :=
  ∏ index, MvPolynomial.X (a index)

variable (R : C) [CommRingObj R]

/-- Evaluating the equation indexed by `a` multiplies the coordinates selected by `a`,
including all repetitions. -/
@[simp]
theorem eval_higherInfinitesimalEquations (order n : ℕ) {T : C} (x : Fin n → (T ⟶ R))
    (a : Fin (order + 1) → Fin n) :
    PolynomialLocus.eval R (Int.castRingHom (𝟙_ C ⟶ R))
        (higherInfinitesimalEquations order n a) x = ∏ index, x (a index) := by
  let _ := PolynomialLocus.scalarAlgebra R (Int.castRingHom (𝟙_ C ⟶ R)) T
  change MvPolynomial.aeval x (∏ index, MvPolynomial.X (a index)) = _
  simp

section Tuple

variable (order n : ℕ) [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (order + 1) → Fin n ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations order n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (order + 1) → Fin n))]

/-- Given the products indexed by the coordinates and equations, and the equalizer of evaluation
and the zero tuple, `D_r(n)` is the locus in `R^n` where every product of `r+1` coordinates is zero.
It uses one equation per `Fin (r+1) → Fin n`. -/
def higherInfinitesimalsTuple : C :=
  polynomialLocus R (Int.castRingHom (𝟙_ C ⟶ R)) (higherInfinitesimalEquations order n)

namespace higherInfinitesimalsTuple

/-- The `i`-th coordinate of the higher infinitesimal tuple locus, inherited from `R^n`. -/
def coord (i : Fin n) : higherInfinitesimalsTuple R order n ⟶ R :=
  polynomialLocus.coord R _ _ i

/-- All repeated-index products of `r+1` coordinates of a generalized element of `D_r(n)`
vanish. -/
theorem prod_coord {T : C} (z : T ⟶ higherInfinitesimalsTuple R order n)
    (a : Fin (order + 1) → Fin n) : (∏ index, z ≫ coord R order n (a index)) = 0 := by
  rw [← eval_higherInfinitesimalEquations R order n (fun i ↦ z ≫ coord R order n i) a]
  exact polynomialLocus.eval_coord R (Int.castRingHom (𝟙_ C ⟶ R))
    (higherInfinitesimalEquations order n) z a

/-- A tuple of generalized elements whose repeated-index products of length `r+1` all vanish
lifts to `D_r(n)`. -/
def lift {T : C} (x : Fin n → (T ⟶ R)) (h : ∀ a : Fin (order + 1) → Fin n,
    (∏ index, x (a index)) = 0) : T ⟶ higherInfinitesimalsTuple R order n :=
  polynomialLocus.lift R _ _ x (fun a ↦ by simpa only [eval_higherInfinitesimalEquations] using h a)

/-- The lift of a solution tuple to `D_r(n)` has the prescribed coordinates. -/
@[reassoc (attr := simp)]
theorem lift_coord {T : C} (x : Fin n → (T ⟶ R))
    (h : ∀ a : Fin (order + 1) → Fin n, (∏ index, x (a index)) = 0) (i : Fin n) :
    lift R order n x h ≫ coord R order n i = x i :=
  polynomialLocus.lift_coord R _ _ _ _ i

/-- Morphisms into `D_r(n)` are equal when all coordinates agree. -/
@[ext]
theorem hom_ext {T : C} {x y : T ⟶ higherInfinitesimalsTuple R order n}
    (h : ∀ i, x ≫ coord R order n i = y ≫ coord R order n i) : x = y :=
  polynomialLocus.hom_ext R _ _ h

/-- For a generalized element of `D_r(n)` read its coordinates to obtain a tuple whose every
product of `r+1` coordinates vanishes; the inverse is the lift of such a tuple. -/
def homEquiv (T : C) : (T ⟶ higherInfinitesimalsTuple R order n) ≃
    {x : Fin n → (T ⟶ R) // ∀ a : Fin (order + 1) → Fin n, (∏ index, x (a index)) = 0} :=
  (polynomialLocus.homEquiv R _ _ T).trans (Equiv.subtypeEquivRight fun x ↦ by
    simp only [eval_higherInfinitesimalEquations])

/-- The tuple classifier for `D_r(n)` commutes with restriction in the stage. -/
theorem homEquiv_comp {S T : C} (q : S ⟶ T) (z : T ⟶ higherInfinitesimalsTuple R order n) :
    (homEquiv R order n S (q ≫ z)).1 = fun i ↦ q ≫ (homEquiv R order n T z).1 i :=
  polynomialLocus.homEquiv_comp R _ _ q z

/-- The product of the `r+1` copies of one coordinate of a generalized element of `D_r(n)`
vanishes. -/
theorem coord_pow {T : C} (x : T ⟶ higherInfinitesimalsTuple R order n) (i : Fin n) :
    (x ≫ coord R order n i) ^ (order + 1) = 0 := by
  simpa using prod_coord R order n x (fun _ ↦ i)

section Power

variable [HasEqualizer ((𝟙 R : R ⟶ R) ^ (order + 1)) (0 : R ⟶ R)]
  [HasProduct (fun _ : Fin n ↦ higherInfinitesimals R order)]

/-- The map from `D_r(n)` to the product of `n` copies of `D_r` that retains all coordinates,
using just the equations with constant index functions. -/
def toPower : higherInfinitesimalsTuple R order n ⟶
    ∏ᶜ fun _ : Fin n ↦ higherInfinitesimals R order :=
  Pi.lift fun i ↦ higherInfinitesimals.lift R order (coord R order n i) (by
    simpa only [Category.id_comp] using coord_pow R order n (𝟙 _) i)

/-- Projecting the comparison to the `i`-th factor and including that factor in `R` gives the
`i`-th coordinate of the tuple locus. -/
@[reassoc (attr := simp)]
theorem toPower_coord (i : Fin n) :
    toPower R order n ≫ Pi.π (fun _ : Fin n ↦ higherInfinitesimals R order) i ≫
      higherInfinitesimals.ι R order = coord R order n i := by
  rw [toPower, Pi.lift_comp_π_assoc, higherInfinitesimals.lift_ι]

/-- The comparison from `D_r(n)` to the coordinatewise power `(D_r)^n` is monic. -/
instance : Mono (toPower R order n) where
  right_cancellation x y h := hom_ext R order n (fun i ↦ by
    simpa only [Category.assoc, toPower_coord] using
      h =≫ Pi.π (fun _ : Fin n ↦ higherInfinitesimals R order) i ≫ higherInfinitesimals.ι R order)

end Power

end higherInfinitesimalsTuple

end Tuple

namespace higherInfinitesimalsTuple

section ArityOne

variable (order : ℕ) [HasProduct (fun _ : Fin 1 ↦ R)]
  [HasProduct (fun _ : Fin (order + 1) → Fin 1 ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations order 1))
    (toUnit (∏ᶜ fun _ : Fin 1 ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (order + 1) → Fin 1))]
  [HasEqualizer ((𝟙 R : R ⟶ R) ^ (order + 1)) (0 : R ⟶ R)]

/-- In a single coordinate, `D_r(1)` and `D_r` are canonically isomorphic over `R`. -/
def arityOneIso : higherInfinitesimalsTuple R order 1 ≅ higherInfinitesimals R order where
  hom := higherInfinitesimals.lift R order (coord R order 1 0) (by
    simpa only [Category.id_comp] using coord_pow R order 1 (𝟙 _) 0)
  inv := lift R order 1 (fun _ ↦ higherInfinitesimals.ι R order) (fun _ ↦ by
    simpa using higherInfinitesimals.comp_ι_pow R order (𝟙 _))
  hom_inv_id := hom_ext R order 1 (fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp)
  inv_hom_id := (cancel_mono (higherInfinitesimals.ι R order)).mp (by simp)

/-- The isomorphism from `D_r(1)` to `D_r` preserves the coordinate. -/
@[reassoc (attr := simp)]
theorem arityOneIso_hom_ι : (arityOneIso R order).hom ≫ higherInfinitesimals.ι R order =
    coord R order 1 0 := by
  simp only [arityOneIso, higherInfinitesimals.lift_ι]

/-- The inverse isomorphism from `D_r` to `D_r(1)` preserves the sole coordinate. -/
@[reassoc (attr := simp)]
theorem arityOneIso_inv_coord (i : Fin 1) : (arityOneIso R order).inv ≫ coord R order 1 i =
    higherInfinitesimals.ι R order := by
  simp only [arityOneIso, lift_coord]

end ArityOne

section ZeroTuple

variable (n : ℕ) [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (0 + 1) → Fin n ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations 0 n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (0 + 1) → Fin n))]

/-- Every coordinate on `D_0(n)` is zero, by the equation indexed by that coordinate alone. -/
theorem zero_coord (i : Fin n) : coord R 0 n i = 0 := by
  simpa [Fin.prod_univ_one] using prod_coord R 0 n (𝟙 _) (fun _ ↦ i)

/-- The locus `D_0(n)` is terminal, with inverse to the terminal map given by lifting the
all-zero tuple in `R^n`. -/
def zeroIso : higherInfinitesimalsTuple R 0 n ≅ 𝟙_ C where
  hom := toUnit _
  inv := lift R 0 n (fun _ ↦ 0) (fun _ ↦ by simp)
  hom_inv_id := hom_ext R 0 n (fun i ↦ by simp [zero_coord, AddMonObj.comp_zero])
  inv_hom_id := toUnit_unique _ _

/-- The inverse of the terminal comparison for `D_0(n)` gives zero in every coordinate. -/
@[reassoc (attr := simp)]
theorem zeroIso_inv_coord (i : Fin n) : (zeroIso R n).inv ≫ coord R 0 n i = 0 := by
  simp only [zeroIso, lift_coord]

end ZeroTuple

end higherInfinitesimalsTuple

section Pairwise

variable (n : ℕ) [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (1 + 1) → Fin n ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations 1 n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (1 + 1) → Fin n))]

/-- The pairwise locus `D(n)` is the order-one tuple locus `D_1(n)`: its defining length-two
products are all `x_i * x_j`, including `i = j`. -/
abbrev pairwiseInfinitesimals : C := higherInfinitesimalsTuple R 1 n

namespace pairwiseInfinitesimals

/-- Reading the coordinates of a generalized element of `D(n)` gives a tuple with every pairwise
product zero; conversely such a tuple lifts uniquely to `D(n)`. -/
def homEquiv (T : C) : (T ⟶ pairwiseInfinitesimals R n) ≃
    {x : Fin n → (T ⟶ R) // ∀ i j, x i * x j = 0} :=
  (higherInfinitesimalsTuple.homEquiv R 1 n T).trans (Equiv.subtypeEquivRight fun x ↦ by
    constructor
    · intro h i j
      simpa [Fin.prod_univ_two] using h ![i, j]
    · intro h a
      change (∏ index : Fin 2, x (a index)) = 0
      rw [Fin.prod_univ_two]
      exact h (a 0) (a 1))

/-- The coordinate classifier for `D(n)` commutes with restriction in the stage. -/
theorem homEquiv_comp {S T : C} (q : S ⟶ T) (z : T ⟶ pairwiseInfinitesimals R n) :
    (homEquiv R n S (q ≫ z)).1 = fun i ↦ q ≫ (homEquiv R n T z).1 i :=
  higherInfinitesimalsTuple.homEquiv_comp R 1 n q z

variable [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [HasProduct (fun _ : Fin n ↦ firstOrderInfinitesimals R)]

/-- Given the square-zero equalizer and its `n`-fold product, the comparison from `D(n)` to `D^n`
sends each coordinate to its square-zero lift. -/
def toPower : pairwiseInfinitesimals R n ⟶ ∏ᶜ fun _ : Fin n ↦ firstOrderInfinitesimals R :=
  Pi.lift fun i ↦ firstOrderInfinitesimals.lift (higherInfinitesimalsTuple.coord R 1 n i) (by
    simpa only [show (1 + 1 : ℕ) = 2 from rfl, pow_two, Category.id_comp] using
      higherInfinitesimalsTuple.coord_pow R 1 n (𝟙 _) i)

/-- The map from `D(n)` to `D^n` preserves each coordinate into `R`. -/
@[reassoc (attr := simp)]
theorem toPower_coord (i : Fin n) :
    toPower R n ≫ Pi.π (fun _ : Fin n ↦ firstOrderInfinitesimals R) i ≫
      firstOrderInfinitesimals.ι R = higherInfinitesimalsTuple.coord R 1 n i := by
  rw [toPower, Pi.lift_comp_π_assoc, firstOrderInfinitesimals.lift_ι]

end pairwiseInfinitesimals

end Pairwise

end CategoryTheory

/-- For a tuple in a commutative monoid with zero, vanishing of every length-`r+1` product
with repetitions is equivalent to vanishing of every monomial with total degree `r+1`.
The multiplicity of a coordinate is the cardinality of its fiber in the index function. -/
theorem forall_prod_comp_eq_zero_iff_forall_prod_pow_eq_zero {A : Type*} [CommMonoidWithZero A]
    {order n : ℕ} (x : Fin n → A) :
    (∀ a : Fin (order + 1) → Fin n, (∏ index, x (a index)) = 0) ↔
      ∀ α : Fin n → ℕ, (∑ i, α i) = order + 1 → (∏ i, x i ^ α i) = 0 := by
  classical
  constructor
  · intro h α hα
    let e : (Σ i : Fin n, Fin (α i)) ≃ Fin (order + 1) :=
      Fintype.equivFinOfCardEq (by simpa using hα)
    calc
      (∏ i, x i ^ α i) = ∏ label : Σ i : Fin n, Fin (α i), x label.1 := by
        rw [Fintype.prod_sigma (fun label : Σ i : Fin n, Fin (α i) ↦ x label.1)]
        simp
      _ = ∏ index, x (e.symm index).1 :=
        Fintype.prod_equiv e _ _ (fun label ↦ by simp)
      _ = 0 := h (fun index ↦ (e.symm index).1)
  · intro h a
    let α (i : Fin n) := Fintype.card {index : Fin (order + 1) // a index = i}
    have hα : (∑ i, α i) = order + 1 := by
      rw [← Fintype.card_fin (order + 1)]
      exact Fintype.card_sigma.symm.trans (Fintype.card_congr (Equiv.sigmaFiberEquiv a))
    calc
      (∏ index, x (a index)) = ∏ i, ∏ _index : {index // a index = i}, x i :=
        (Fintype.prod_fiberwise' a x).symm
      _ = ∏ i, x i ^ α i := by simp [α]
      _ = 0 := h α hα
