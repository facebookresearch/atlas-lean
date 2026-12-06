/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleConcat
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingRepresentable
public import Mathlib.Algebra.Field.Rat
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Sharpness of additive order over the rationals

In `ℚ[X]/(X^(k+1)) ⊗[ℚ] ℚ[Y]/(Y^(l+1))` the two truncated generators have independent
powers. In particular the product of their top powers survives, as detected by the tensor of
their top coefficient functionals. The concatenation of these one-coordinate infinitesimals
therefore has order `k+l` and cannot have order `k+l-1` for positive `k,l`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite higherInfinitesimalsTuple
open scoped TensorProduct CommRingObj RingObj

namespace HigherTupleConcatSharpness

/-- The native one-variable quotient `ℚ[X]/(X^(k+1))`. -/
abbrev Trunc (k : ℕ) := AdjoinRoot ((Polynomial.X : Polynomial ℚ) ^ (k + 1))

/-- The tensor product of two independently truncated polynomial algebras. -/
abbrev WitnessRing (k l : ℕ) := Trunc k ⊗[ℚ] Trunc l

private abbrev root (k : ℕ) : Trunc k := AdjoinRoot.root _

/-- The first truncated generator, in the left tensor factor. -/
def first (k l : ℕ) : WitnessRing k l :=
  (Algebra.TensorProduct.includeLeft : Trunc k →ₐ[ℚ] WitnessRing k l) (root k)

/-- The second truncated generator, in the right tensor factor. -/
def second (k l : ℕ) : WitnessRing k l := Algebra.TensorProduct.includeRight (root l)

private theorem root_pow_zero (k : ℕ) : root k ^ (k + 1) = 0 := by
  let f := (Polynomial.X : Polynomial ℚ) ^ (k + 1)
  change (AdjoinRoot.mk f Polynomial.X) ^ (k + 1) = 0
  rw [← map_pow, AdjoinRoot.mk_self]

/-- The first generator satisfies its defining truncation relation. -/
theorem first_pow_zero (k l : ℕ) : first k l ^ (k + 1) = 0 := by
  rw [first, ← map_pow, root_pow_zero, map_zero]

/-- The second generator satisfies its defining truncation relation. -/
theorem second_pow_zero (k l : ℕ) : second k l ^ (l + 1) = 0 := by
  rw [second, ← map_pow, root_pow_zero, map_zero]

private def topCoeff (k : ℕ) : Trunc k →ₗ[ℚ] ℚ :=
  (Polynomial.lcoeff ℚ k).comp (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (k + 1)))

private theorem topCoeff_root_pow (k : ℕ) : topCoeff k (root k ^ k) = 1 := by
  let f := (Polynomial.X : Polynomial ℚ) ^ (k + 1)
  change (topCoeff k) ((AdjoinRoot.mk f Polynomial.X) ^ k) = 1
  rw [← map_pow]
  change (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (k + 1))
    (AdjoinRoot.mk f (Polynomial.X ^ k))).coeff k = 1
  rw [AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow (k + 1))).2]
  · simp
  · simp only [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k)

/-- The top mixed monomial survives: its bidegree-`(k,l)` coefficient is one. -/
theorem mixed_top_ne_zero (k l : ℕ) : first k l ^ k * second k l ^ l ≠ 0 := by
  let coefficient : WitnessRing k l →ₗ[ℚ] ℚ :=
    (LinearMap.mul' ℚ ℚ).comp (TensorProduct.map (topCoeff k) (topCoeff l))
  have hm : first k l ^ k * second k l ^ l = (root k ^ k) ⊗ₜ[ℚ] (root l ^ l) := by
    rw [first, second, ← map_pow, ← map_pow, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  have hcoef : coefficient (first k l ^ k * second k l ^ l) = 1 := by
    rw [hm]
    simp [coefficient, topCoeff_root_pow]
  intro h
  rw [h, map_zero] at hcoef
  exact zero_ne_one hcoef

/-- The rational tensor product witness has characteristic zero. -/
theorem witnessCharZero (k l : ℕ) : CharZero (WitnessRing k l) := by
  have : Nontrivial (WitnessRing k l) := nontrivial_of_ne _ _ (mixed_top_ne_zero k l)
  exact Algebra.charZero_of_charZero ℚ _

private def pointwiseRings (A : Type) [CommRing A] : (Type)ᵒᵖ ⥤ CommRingCat where
  obj S := CommRingCat.of (S.unop → A)
  map f := CommRingCat.ofHom
    { toFun := fun a s ↦ a (f.unop s)
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private def pointwiseRep (A : Type) [CommRing A] :
    (pointwiseRings A ⋙ forget CommRingCat).RepresentableBy A where
  homEquiv := by
    intro S
    change (S ⟶ A) ≃ (S → A)
    exact
      { toFun := fun f x ↦ f x
        invFun := fun f ↦ TypeCat.ofHom f
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  homEquiv_comp _ _ := rfl

/-- The witness ring as an internal commutative ring in `Type`, representing the presheaf of
pointwise rings of functions to the witness. -/
@[instance_reducible]
def witnessRingObj (k l : ℕ) : CommRingObj (C := Type) (WitnessRing k l) :=
  CommRingObj.ofRepresentableBy _ (pointwiseRings _) (pointwiseRep _)

attribute [local instance] witnessRingObj

local notation "T" => 𝟙_ Type

/-- Evaluation of a generalized scalar at the terminal element is a ring homomorphism. -/
def evalUnit (k l : ℕ) : (T ⟶ WitnessRing k l) →+* WitnessRing k l where
  toFun f := f PUnit.unit
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable (k l : ℕ)

local notation "R" => WitnessRing k l
local notation "D[" d "," a "]" => higherInfinitesimalsTuple R d a

/-- The coordinate at the unique terminal element of `Type`. -/
@[expose]
def read {d a : ℕ} (x : T ⟶ D[d,a]) (i : Fin a) : R := evalUnit k l (x ≫ coord R d a i)

private def point (d : ℕ) (a : R) (ha : a ^ (d + 1) = 0) : T ⟶ D[d,1] :=
  higherInfinitesimalsTuple.lift R d 1 (fun _ ↦ ↾fun _ ↦ a) (fun word ↦ by
    rw [Fin.prod_const]
    apply ConcreteCategory.hom_ext
    intro t
    cases t
    change evalUnit k l ((↾fun _ ↦ a : T ⟶ R) ^ (d + 1)) = evalUnit k l 0
    rw [map_pow, map_zero]
    exact ha)

private theorem point_read (d : ℕ) (a : R) (ha : a ^ (d + 1) = 0) (i : Fin 1) :
    read k l (point k l d a ha) i = a :=
  ConcreteCategory.congr_hom (lift_coord R d 1 _ _ i) PUnit.unit

/-- The order-`k+l` concatenation of the two independently truncated generators. -/
def joint : T ⟶ D[k + l,2] :=
  CartesianMonoidalCategory.lift (point k l k (first k l) (first_pow_zero k l))
    (point k l l (second k l) (second_pow_zero k l)) ≫ concat R k l 1 1

/-- The first coordinate of the concatenation is the left truncated generator. -/
theorem joint_read_first : read k l (joint k l) 0 = first k l := by
  have h := concat_coord R k l 1 1 (Fin.castAdd 1 0)
  rw [Fin.append_left] at h
  change concat R k l 1 1 ≫ coord R (k + l) 2 0 = _ at h
  unfold joint read
  rw [Category.assoc, h, CartesianMonoidalCategory.lift_fst_assoc]
  exact point_read k l k _ _ 0

/-- The second coordinate of the concatenation is the right truncated generator. -/
theorem joint_read_second : read k l (joint k l) 1 = second k l := by
  have h := concat_coord R k l 1 1 (Fin.natAdd 1 0)
  rw [Fin.append_right] at h
  change concat R k l 1 1 ≫ coord R (k + l) 2 1 = _ at h
  unfold joint read
  rw [Category.assoc, h, CartesianMonoidalCategory.lift_snd_assoc]
  exact point_read k l l _ _ 0

/-- The two coordinates of the concatenation retain the nonzero mixed top monomial. -/
theorem joint_mixed_top_ne_zero :
    read k l (joint k l) 0 ^ k * read k l (joint k l) 1 ^ l ≠ 0 := by
  rw [joint_read_first, joint_read_second]
  exact mixed_top_ne_zero k l

/-- For positive orders `k` and `l`, no order-`k+l-1` tuple has the coordinates of this
concatenation: the word with `k` first labels and `l` second labels would make the mixed top
monomial vanish. -/
theorem joint_not_lower (hk : 0 < k) (hl : 0 < l) :
    ¬ ∃ x : T ⟶ D[k + l - 1,2], ∀ i, read k l x i = read k l (joint k l) i := by
  rintro ⟨x, hx⟩
  let word := Fin.append (fun _ : Fin k ↦ (0 : Fin 2)) (fun _ : Fin l ↦ (1 : Fin 2))
  have hs : k + l - 1 + 1 = k + l := by omega
  have hw : (∏ i : Fin (k + l), x ≫ coord R (k + l - 1) 2 (word i)) = 0 := by
    rw [← Fin.prod_congr' _ hs]
    exact prod_coord R (k + l - 1) 2 x (fun i ↦ word (Fin.cast hs i))
  have hv := congrArg (evalUnit k l) hw
  rw [map_prod, map_zero, Fin.prod_univ_add] at hv
  simp only [word, Fin.append_left, Fin.append_right, Fin.prod_const] at hv
  change read k l x 0 ^ k * read k l x 1 ^ l = 0 at hv
  rw [hx 0, hx 1] at hv
  exact joint_mixed_top_ne_zero k l hv

end HigherTupleConcatSharpness
