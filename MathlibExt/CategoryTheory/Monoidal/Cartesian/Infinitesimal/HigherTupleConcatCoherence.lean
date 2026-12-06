/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleConcat

/-!
# Associativity and block exchange for higher tuple concatenation

The two bracketings of a three-block concatenation agree after applying the Cartesian
associator and transporting the total order and arity. Exchanging the input blocks instead
agrees with selecting coordinates along the finite block permutation, with the total order
transported by commutativity of addition.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u

local notation "HasWords[" R "," k "," n "]" =>
  HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R]

local notation "D[" k "," n "]" => higherInfinitesimalsTuple R k n

section Cast

variable {k k' m m' : ℕ}
  [HasProduct (fun _ : Fin m ↦ R)] [HasWords[R,k,m]] [HasTupleEqualizer[R,k,m]]
  [HasProduct (fun _ : Fin m' ↦ R)] [HasWords[R,k',m']] [HasTupleEqualizer[R,k',m']]

/-- Transport a higher tuple locus along equalities of order and arity. -/
def castIso (hk : k = k') (hm : m = m') : D[k,m] ≅ D[k',m'] := by
  subst k'
  subst m'
  exact Iso.refl _

/-- Transport along equalities of order and arity retains the coordinate at the cast label. -/
@[reassoc (attr := simp)]
theorem castIso_hom_coord (hk : k = k') (hm : m = m') (i : Fin m') :
    (castIso R hk hm).hom ≫ coord R k' m' i = coord R k m (Fin.cast hm.symm i) := by
  subst k'
  subst m'
  simp [castIso]

end Cast

section Binary

variable (k l m n : ℕ)
  [HasProduct (fun _ : Fin m ↦ R)] [HasWords[R,k,m]] [HasTupleEqualizer[R,k,m]]
  [HasProduct (fun _ : Fin n ↦ R)] [HasWords[R,l,n]] [HasTupleEqualizer[R,l,n]]
  [HasProduct (fun _ : Fin (m + n) ↦ R)]
  [HasWords[R,k + l,m + n]] [HasTupleEqualizer[R,k + l,m + n]]

section Swap

variable [HasProduct (fun _ : Fin (n + m) ↦ R)]
  [HasWords[R,k + l,n + m]] [HasTupleEqualizer[R,k + l,n + m]]
  [HasWords[R,l + k,n + m]] [HasTupleEqualizer[R,l + k,n + m]]

/-- Swapping two input blocks before concatenating has the same coordinates as concatenating
first and selecting along the block permutation, with the order identified by `l+k=k+l`. -/
@[reassoc]
theorem concat_swap :
    concat R k l m n ≫ select R (k + l) (finAddFlip (m := n) (n := m)) =
      (β_ D[k,m] D[l,n]).hom ≫ concat R l k n m ≫ (castIso R (Nat.add_comm l k) rfl).hom := by
  apply hom_ext R (k + l) (n + m)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
  · simp [Category.assoc]
  · simp [Category.assoc]

end Swap

section Assoc

variable (p q : ℕ)
  [HasProduct (fun _ : Fin q ↦ R)] [HasWords[R,p,q]] [HasTupleEqualizer[R,p,q]]
  [HasProduct (fun _ : Fin (n + q) ↦ R)]
  [HasWords[R,l + p,n + q]] [HasTupleEqualizer[R,l + p,n + q]]
  [HasProduct (fun _ : Fin ((m + n) + q) ↦ R)]
  [HasWords[R,(k + l) + p,(m + n) + q]] [HasTupleEqualizer[R,(k + l) + p,(m + n) + q]]
  [HasProduct (fun _ : Fin (m + (n + q)) ↦ R)]
  [HasWords[R,k + (l + p),m + (n + q)]] [HasTupleEqualizer[R,k + (l + p),m + (n + q)]]

/-- The two iterated concatenations agree using the Cartesian associator on the source
and the associativity of addition for the total order and arity. -/
@[reassoc]
theorem concat_assoc :
    concat R k l m n ▷ D[p,q] ≫ concat R (k + l) p (m + n) q ≫
        (castIso R (Nat.add_assoc k l p) (Nat.add_assoc m n q)).hom =
      (α_ D[k,m] D[l,n] D[p,q]).hom ≫ D[k,m] ◁ concat R l p n q ≫
        concat R k (l + p) m (n + q) := by
  apply hom_ext R (k + (l + p)) (m + (n + q))
  refine Fin.addCases (fun i ↦ ?_) (Fin.addCases (fun j ↦ ?_) (fun t ↦ ?_))
  · have hi : Fin.cast (Nat.add_assoc m n q).symm (Fin.castAdd (n + q) i) =
        Fin.castAdd q (Fin.castAdd n i) := Fin.ext rfl
    simp [Category.assoc, hi]
  · have hj : Fin.cast (Nat.add_assoc m n q).symm (Fin.natAdd m (Fin.castAdd q j)) =
        Fin.castAdd q (Fin.natAdd m j) := Fin.ext rfl
    simp [Category.assoc, hj]
  · have ht : Fin.cast (Nat.add_assoc m n q).symm (Fin.natAdd m (Fin.natAdd n t)) =
        Fin.natAdd (m + n) t := by
      apply Fin.ext
      simp [Nat.add_assoc]
    simp [Category.assoc, ht]

end Assoc

end Binary

end CategoryTheory.higherInfinitesimalsTuple
