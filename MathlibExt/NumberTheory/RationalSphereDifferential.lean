/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Meromorphic.RiemannSphere
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Orders of a rational differential on the Riemann sphere

## References

* J. S. Milne, *Modular Functions and Modular Forms*, Examples 1.11 and 1.23.
-/

open Filter
open scoped Topology
namespace Polynomial

open Classical in
/-- **A nonzero rational differential has total order minus two on the sphere.**
In the finite chart its orders are the root multiplicity differences of the numerator and
denominator. At infinity the change $z=1/w$ introduces the extra factor $-1/w^2$ in the
coefficient of $dw$. The finite sum is over both root sets, so includes every nonzero order.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, Examples 1.11 and 1.23, pp. 18, 22. The formula for arbitrary $P/Q$ and the total-order calculation are derived from the chart change and Milne's example $dz$. -/
public theorem rational_differential_orders_on_riemann_sphere {P Q : ℂ[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    let f := fun z : ℂ => P.eval z/Q.eval z
    let inf := fun w : ℂ => -(f w⁻¹)/w^2
    let S := P.roots.toFinset ∪ Q.roots.toFinset
    (∀ z : ℂ, meromorphicOrderAt f z=((P.rootMultiplicity z:ℤ)-Q.rootMultiplicity z : ℤ)) ∧
      meromorphicOrderAt inf 0=((Q.natDegree:ℤ)-P.natDegree-2 : ℤ) ∧
        (∑ z ∈ S, (meromorphicOrderAt f z).untop₀)+(meromorphicOrderAt inf 0).untop₀= -2 := by
  classical
  intro f inf S
  have fin := fun z => meromorphicOrderAt_eval_div hP hQ z
  have I : meromorphicOrderAt inf 0=((Q.natDegree:ℤ)-P.natDegree-2 : ℤ) := by
    change meromorphicOrderAt (-(fun w : ℂ => P.eval w⁻¹/Q.eval w⁻¹) / (id:ℂ → ℂ)^2) 0=_
    rw [meromorphicOrderAt_div ((meromorphicAt_eval_div_comp_inv P Q).neg)
      (MeromorphicAt.id 0 |>.pow 2),
      ←meromorphicOrderAt_neg,meromorphicOrderAt_eval_div_comp_inv hP hQ,
      meromorphicOrderAt_pow (MeromorphicAt.id 0),meromorphicOrderAt_id]
    rfl
  refine ⟨fin,I,?_⟩
  have a := sum_rootMultiplicity_eq_natDegree (IsAlgClosed.splits P) (S := S)
    Finset.subset_union_left
  have b := sum_rootMultiplicity_eq_natDegree (IsAlgClosed.splits Q) (S := S)
    Finset.subset_union_right
  simp only [f,fin,I,WithTop.untop₀_coe,Finset.sum_sub_distrib]; omega

end Polynomial
