/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Collision loads by affine direction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65; Problem 6.3(3), p. 204. Vadhan constructs
affine maps on a finite field and asks about hash agreement as a code parameter. This planar
family and its joint collision law are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PlaneDirectionCollisionLoads
open Finset
variable {F : Type*} [Field F] [DecidableEq F]

/-- **Projection indexed by a slope.** For a point over a field, use its first coordinate plus
a scalar multiple of its second; the extra direction returns just the second coordinate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65; Problem 6.3(3), p. 204. The source uses a
random slope and intercept on one field element. These deterministic plane projections are
defined here. -/
def project : Option F → F × F → F
  | none, x => x.2
  | some t, x => x.1 + t*x.2

/-- **Exceptional direction for two keys.** For two distinct points over a field, the one
direction that identifies them is the extra direction when the second coordinates agree and
a unique finite slope otherwise. The value on equal keys is unused in collision statements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65; Problem 6.3(3), p. 204. Vadhan solves two
affine evaluation constraints over a field. The quotient here instead indexes colliding plane
projections. -/
def direction (x z : F × F) : Option F :=
  if x.2=z.2 then none else some ((z.1-x.1)/(x.2-z.2))

/-- **Exact collision criterion.** Two distinct plane points over a field collide under the
chosen projection exactly when its direction is their exceptional one. In particular the
uniform direction on a finite field of size $q$ gives probability $1/(q+1)$, not $1/q$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65; Problem 6.3(3), p. 204. The source's
pairwise independent field family is different. The unique exceptional direction is proved here.
-/
theorem collision (x z : F × F) (hx : x ≠ z) (t : Option F) :
    project t x = project t z ↔ t = direction x z := by
  cases t with
  | none => by_cases h : x.2=z.2 <;> simp [project,direction,h]
  | some t =>
    by_cases h : x.2=z.2
    · have n : x.1 ≠ z.1 := fun e ↦ hx (Prod.ext e h); simp [project,direction,h,n]
    · simp only [direction,h,ite_false,project,Option.some.injEq,eq_div_iff (sub_ne_zero.mpr h)]
      constructor <;> intro H <;> linear_combination H

/-- **Direction totals.** Accumulate real edge weights for the finite list of queried pairs
whose exceptional projection equals the specified direction. Repeated pairs are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65; Problem 6.3(3), p. 204. The weighted
collision profile is defined here for the planar family, not given by the book's static hashing
analysis. -/
noncomputable def load {E : Type*} [Fintype E] (x z : E → F × F) (w : E → ℝ) (t : Option F) :=
  ∑ e, if direction (x e) (z e) = t then w e else 0

/-- **Total collision load and every observed value.** For distinct endpoints on each of
finitely many weighted pairs over a finite field, summing the loads over all directions gives
the original total weight. The measured collision cost in each individual draw equals the
corresponding bucket load; therefore repeated pair tests cannot be modeled as independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65; Problem 6.3(3), p. 204. The source relates
pair collisions to code agreement. This exact cost in each random direction is derived here. -/
theorem profile [Fintype F] {E : Type*} [Fintype E] (x z : E → F × F) (w : E → ℝ)
    (hne : ∀ e, x e ≠ z e) :
    (∀ t, (∑ e, if project t (x e) = project t (z e) then w e else 0) = load x z w t) ∧
    (∑ t, load x z w t) = ∑ e, w e := by
  constructor
  · intro t; apply sum_congr rfl; intro e _; simp only [collision _ _ (hne e)]; simp [eq_comm]
  · unfold load; rw [sum_comm]; simp

/-- **Variance of weighted planar hash collisions.** Choose one direction uniformly over a
finite field and use it for every tested pair of distinct plane points. The collision cost
has mean total weight divided by $q+1$. Its variance is the average squared direction load
minus the square of that mean; it vanishes precisely when the loads are constant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65; Problem 6.3(3), p. 204. The book's affine
hash guarantee does not imply this variance formula. The shared-direction calculation is proved
here. -/
theorem variance [Fintype F] {E : Type*} [Fintype E] (x z : E → F × F) (w : E → ℝ)
    (hne : ∀ e, x e ≠ z e) :
    let N : ℝ := Fintype.card F + 1; let m := (∑ e, w e)/N; let L := load x z w
    ((∑ t, (L t-m)^2)/N = (∑ t, (L t)^2)/N - m^2) ∧
      ((∑ t, (L t-m)^2)/N = 0 ↔ ∀ t, L t=m) := by
  intro N m L
  have hn : 0 < N := by dsimp [N]; positivity
  have card : (Fintype.card (Option F) : ℝ) = N := by simp [N]
  have e : ∑ t, L t = m*N := by rw [(profile x z w hne).2]; dsimp [m]; field_simp
  constructor
  · have ex t : (L t-m)^2 = (L t)^2 - 2*m*L t + m^2 := by ring
    simp_rw [ex]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,e,sum_const,card_univ,nsmul_eq_mul,card]
    field_simp; ring
  · rw [div_eq_zero_iff]; simp only [hn.ne',or_false]
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp [sub_eq_zero]

end MathlibExt.Probability.PlaneDirectionCollisionLoads
