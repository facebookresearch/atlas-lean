/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic

/-!
# A simultaneous unit obstruction in positive characteristic

Reduction to the constant coefficient in the power series ring annihilates the difference
between the cardinality power and the identity. The rational function itself is nonzero.
-/

namespace MetaMathlibExt
open Polynomial

/-- **A rational function and its Frobenius difference cannot both embed as Laurent units.**
For $K=\mathbb F_q(x)$ there is no field embedding $\iota:K\to\mathbb F_q((t))$ with both $\iota(x)$
and $\iota(x^q-x)$ in $\mathbb F_q[[t]]^\times$. Here unit means a unit of the power series subring,
not merely a nonzero element of its fraction field. No compatibility of the embedding with the
constants is assumed.

Source: the embedding question and counterexample exercise are posed in Pete L. Clark,
*Algebraic Number Theory II: Valuations, Local Fields and Adeles*, Theorem? 4.39 and
Exercise 4.28(a), pp. 149–150. The counterexample $C=\{x,x^q-x\}$ is posed there; its proof is
derived here.
<https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf>. -/
public theorem finite_field_rational_function_pair_cannot_both_map_to_laurent_units
    (k : Type*) [Field k] [Fintype k] (ι : RatFunc k →+* LaurentSeries k) :
    let X := RatFunc.X (K := k)
    let f := X ^ Fintype.card k - X
    f ≠ 0 ∧ ¬ ∃ u v : (PowerSeries k)ˣ,
      ι X = algebraMap (PowerSeries k) (LaurentSeries k) u ∧
      ι f = algebraMap (PowerSeries k) (LaurentSeries k) v := by
  dsimp only
  constructor
  · intro h
    have E : (Polynomial.X : k[X]) ^ Fintype.card k = Polynomial.X := by
      apply IsFractionRing.injective k[X] (RatFunc k)
      simpa [RatFunc.algebraMap_X] using sub_eq_zero.mp h
    have H := congrArg natDegree E
    exact (Fintype.one_lt_card (α := k)).ne' (by simpa using H)
  · rintro ⟨u,v,hu,hv⟩
    have h : (u : PowerSeries k) ^ Fintype.card k - u = (v : PowerSeries k) := by
      apply IsFractionRing.injective (PowerSeries k) (LaurentSeries k)
      simpa only [map_sub,map_pow,hu] using hv
    have eq := congrArg PowerSeries.constantCoeff h
    simp only [map_sub,map_pow,FiniteField.pow_card,sub_self] at eq
    exact (v.isUnit.map (PowerSeries.constantCoeff (R := k))).ne_zero eq.symm

end MetaMathlibExt
