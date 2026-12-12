/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-!
# The discriminant of the quintic with positive linear and constant terms

## References

* J. S. Milne, *Fields and Galois Theory*, v5.10, Example 4.38.
-/

namespace Polynomial

/-- **The discriminant of the quintic with positive linear and constant terms.**
For $f=X^5+X+1$, division by $f'=5X^4+1$ over the rationals leaves the remainder
$r=4X/5+1$. The resultant calculation gives $\operatorname{disc}(f)=3381$ for the
polynomial over the integers; this is not a field discriminant assertion.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10, Example 4.38, p. 59. -/
public theorem quintic_plus_x_plus_one_discriminant :
    let f : ℤ[X] := X ^ 5 + X + 1
    let F := f.map (Int.castRingHom ℚ)
    let R := C (4/5 : ℚ) * X + 1
    F = C (1/5 : ℚ)*X*F.derivative + R ∧
      resultant F.derivative F 4 5 = 5^4 * resultant F.derivative R 4 1 ∧ f.discr = 3381 := by
  intro f F R
  have shape : F=X^5+X+1 := by simp [F,f]
  have deriv : F.derivative=C 5*X^4+1 := by rw [shape]; norm_num [derivative_X_pow]
  let Q : ℚ[X] := C (1/5 : ℚ)*X
  have eqn : F=R+F.derivative*Q := by
    rw [shape,derivative_add,derivative_add]; dsimp [R,Q]; apply Polynomial.funext; intro x
    norm_num [derivative_X_pow]; ring
  have deg : F.derivative.natDegree≤4 := by rw [deriv]; compute_degree!
  have hd : R.natDegree ≤ 1 := by dsimp [R]; compute_degree!
  have hc : F.derivative.coeff 4=5 := by rw [deriv]; norm_num [coeff_X_pow,coeff_one]
  have res : resultant F.derivative F 4 5 = 5^4*resultant F.derivative R 4 1 := by
    calc
      _ = resultant F.derivative (R+F.derivative*Q) 4 5 :=
        congrArg (fun g => resultant F.derivative g 4 5) eqn
      _ = _ := by
        have dQ : Q.natDegree ≤ 1 := by dsimp [Q]; compute_degree!
        rw [resultant_add_mul_right _ _ Q _ _ (by omega) deg,
          resultant_add_right_deg F.derivative R 4 1 4 hd,hc]
  refine ⟨by calc F = _ := eqn
               _ = _ := by dsimp [Q]; ring,res,?_⟩
  have rshape : R = C (4/5:ℚ)*(X+C (5/4:ℚ)) := by dsimp [R]; rw [mul_add,←map_mul]; norm_num
  have nd : f.natDegree=5 := by dsimp [f]; compute_degree!
  have rd := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp (nd ▸ by decide))
  have mon : f.Monic := by dsimp [f]; monicity!
  rw [nd,mon.leadingCoeff] at rd
  have E := congrArg (Int.castRingHom ℚ) rd
  rw [←resultant_map_map,←derivative_map] at E
  change resultant F F.derivative 5 4 = _ at E
  rw [resultant_comm,res,rshape,resultant_C_mul_right,resultant_X_add_C_right _ _ _ deg,deriv] at E
  norm_num at E; exact_mod_cast E.symm

end Polynomial
