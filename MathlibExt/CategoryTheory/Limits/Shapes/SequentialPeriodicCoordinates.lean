/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodicBackwardFold
public meta import Mathlib.Tactic

/-!
# Actual coordinates of arbitrary-period triangular inverse limits

The actual first coordinate obeys the original triangular recurrence and the
second coordinate is constant. If the word maps have period \(d\), the
\(d\)-step first difference is a coherent element of the original homogeneous
left tower. Zero of that actual left limit therefore earns period \(d\).

Finite backwards iteration recovers every first coordinate from a terminal
coordinate and the original word maps. Positive-period reduction to the
remainder is proved directly by strong induction.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM uA

namespace CategoryTheory.Limits.PeriodicGeneral

variable {R : Type uR} [Ring R]

/-- **Actual first-coordinate leg.** For the original arbitrary-word
tower, compose its chosen limit leg with the original projection to \(M\).

Source: derived here. -/
def firstCoordinate (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (n : ℕ) : limit (tower M N t w) ⟶ M :=
  limit.π (tower M N t w) (op n) ≫ PeriodTwo.first M N

/-- **Actual second-coordinate leg.** Use the same chosen middle-limit
leg followed by the projection to \(N\).

Source: derived here. -/
def secondCoordinate (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (n : ℕ) : limit (tower M N t w) ⟶ N :=
  limit.π (tower M N t w) (op n) ≫ PeriodTwo.second M N

/-- **The original triangular coordinate recurrence.** Every actual
middle-limit element satisfies \(a_n=t(a_{n+1})+w_n(c_{n+1})\).

Source: derived here. -/
theorem first_recurrence (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (n : ℕ) (x : limit (tower M N t w)) :
    (firstCoordinate M N t w n).hom x =
      t.hom ((firstCoordinate M N t w (n + 1)).hom x) +
        (w n).hom ((secondCoordinate M N t w (n + 1)).hom x) := by
  have hw := limit.w (tower M N t w) (homOfLE (Nat.le_succ n)).op
  rw [tower_step] at hw
  have hv := congrArg (fun f : limit (tower M N t w) ⟶ PeriodTwo.middle M N => f.hom x) hw
  exact (congrArg Prod.fst hv).symm

/-- **The original second-coordinate recurrence.** The second
coordinate of the actual limit element agrees with its successor coordinate.

Source: derived here. -/
theorem second_recurrence (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (n : ℕ) (x : limit (tower M N t w)) :
    (secondCoordinate M N t w n).hom x =
      (secondCoordinate M N t w (n + 1)).hom x := by
  have hw := limit.w (tower M N t w) (homOfLE (Nat.le_succ n)).op
  rw [tower_step] at hw
  have hv := congrArg (fun f : limit (tower M N t w) ⟶ PeriodTwo.middle M N => f.hom x) hw
  exact (congrArg Prod.snd hv).symm

/-- **The actual second coordinate is constant.** Every second leg
has the same value as the original index-zero second leg.

Source: derived here. -/
theorem second_constant (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (n : ℕ) (x : limit (tower M N t w)) :
    (secondCoordinate M N t w n).hom x = (secondCoordinate M N t w 0).hom x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (second_recurrence M N t w n x).symm.trans ih

/-- **Actual finite backwards recurrence.** The first coordinate at
\(i\) is the length-\(k\) backward fold evaluated on the first coordinate
at \(i+k\) and the actual constant second coordinate.

Source: derived here. -/
theorem first_backFold (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (k i : ℕ) (x : limit (tower M N t w)) :
    (firstCoordinate M N t w i).hom x =
      (backFold M N t w k i).hom
        ((firstCoordinate M N t w (i + k)).hom x,
          (secondCoordinate M N t w 0).hom x) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hr := first_recurrence M N t w i x
    rw [second_constant M N t w (i + 1) x, ih (i + 1)] at hr
    have hi : (i + 1) + k = i + (k + 1) := by omega
    rw [hi] at hr
    exact hr

/-- **The original period-step first difference.** Subtract the
first-coordinate leg at \(n+d\) from the actual leg at \(n\).

Source: derived here. -/
def firstDifference (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d n : ℕ) : limit (tower M N t w) ⟶ M :=
  firstCoordinate M N t w n - firstCoordinate M N t w (n + d)

/-- **The period difference is homogeneous.** If the actual word maps
satisfy \(w_{n+d}=w_n\), the first difference satisfies
\(a_n-a_{n+d}=t(a_{n+1}-a_{n+1+d})\).

Source: derived here. -/
theorem firstDifference_recurrence (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hw : ∀ n, w (n + d) = w n)
    (n : ℕ) (x : limit (tower M N t w)) :
    (firstDifference M N t w d n).hom x =
      t.hom ((firstDifference M N t w d (n + 1)).hom x) := by
  change (firstCoordinate M N t w n).hom x -
    (firstCoordinate M N t w (n + d)).hom x =
    t.hom ((firstCoordinate M N t w (n + 1)).hom x -
      (firstCoordinate M N t w ((n + 1) + d)).hom x)
  have hi : (n + 1) + d = (n + d) + 1 := by omega
  rw [hi, first_recurrence M N t w n x, first_recurrence M N t w (n + d) x,
    second_constant M N t w (n + 1) x, second_constant M N t w ((n + d) + 1) x,
    hw n, map_sub]
  abel

/-- **The actual homogeneous difference product.** Assemble the
period differences as a map to the product of the original left tower.

Source: derived here. -/
def differenceProduct (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) :
    limit (tower M N t w) ⟶ sequentialProduct (PeriodTwo.leftTower M t) :=
  Pi.lift (firstDifference M N t w d)

/-- **The assembled difference is coherent.** Under actual word
periodicity, its native signed left-tower difference is zero.

Source: derived here. -/
theorem differenceProduct_difference (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hw : ∀ n, w (n + d) = w n) :
    differenceProduct M N t w d ≫ sequentialDifference (PeriodTwo.leftTower M t) = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
    ← Category.assoc, PeriodTwo.leftTower_step, zero_comp]
  simp only [differenceProduct, Pi.lift_comp_π]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (firstDifference M N t w d n).hom x -
    t.hom ((firstDifference M N t w d (n + 1)).hom x) = 0
  rw [firstDifference_recurrence M N t w d hw, sub_self]

/-- **Zero actual left limit earns the stated period.** If the original
homogeneous left limit is zero, every first-coordinate leg has actual period
\(d\), by factoring the coherent difference product through that zero limit.

Source: derived here. -/
theorem first_periodic (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) (hw : ∀ n, w (n + d) = w n)
    (hleft : IsZero (limit (PeriodTwo.leftTower M t)))
    (n : ℕ) (x : limit (tower M N t w)) :
    (firstCoordinate M N t w n).hom x = (firstCoordinate M N t w (n + d)).hom x := by
  let k := (sequentialLimitShortComplex_exact (PeriodTwo.leftTower M t)).lift
    (differenceProduct M N t w d) (differenceProduct_difference M N t w d hw)
  have hk : k = 0 := hleft.eq_zero_of_tgt k
  have hp : k ≫ sequentialLimitToProduct (PeriodTwo.leftTower M t) =
      differenceProduct M N t w d :=
    (sequentialLimitShortComplex_exact (PeriodTwo.leftTower M t)).lift_f _ _
  rw [hk, zero_comp] at hp
  have he := congrArg (fun f => f ≫ Pi.π (fun _ : ℕ => M) n) hp
  simp only [zero_comp, differenceProduct, Pi.lift_comp_π] at he
  have hv := congrArg (fun f : limit (tower M N t w) ⟶ M => f.hom x) he.symm
  change (firstCoordinate M N t w n).hom x -
    (firstCoordinate M N t w (n + d)).hom x = 0 at hv
  exact sub_eq_zero.mp hv

/-- **Positive-period reduction to the remainder.** For any actual
sequence with period \(d>0\), its value at \(n\) is its value at \(n\bmod d\).
This is proved by strong induction using actual period equations.

Source: derived here. -/
theorem periodic_mod {A : Type uA} (f : ℕ → A) (d : ℕ) (hd : 0 < d)
    (hf : ∀ n, f (n + d) = f n) (n : ℕ) : f n = f (n % d) := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hlt : n < d
  · rw [Nat.mod_eq_of_lt hlt]
  have hsub : (n - d) + d = n := by omega
  have hlt' : n - d < n := by omega
  have hm : (n - d) % d = n % d := by
    have he : ((n - d) + d) % d = (n - d) % d := by simp [Nat.add_mod]
    rw [hsub] at he
    exact he.symm
  calc
    f n = f (n - d) := by rw [← hsub, hf]
    _ = f ((n - d) % d) := ih (n - d) hlt'
    _ = f (n % d) := by rw [hm]

end CategoryTheory.Limits.PeriodicGeneral
