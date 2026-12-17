/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftCompletionComplex

/-!
# Actual nonzero degree-zero class of the completed shift complex

Let $k$ be a commutative ring and $W=\prod_N(\mathbb N\to_0k)$.
The actual completion complex has differential
$\partial(x)_N=sx_{N+1}-x_N$. The upper vector $y_a=(ae_0)_N$
is an actual degree-zero cycle, since the outgoing differential is zero.

Its canonical native homology class is nonzero when $a\ne0$: a zero
class would provide an actual incoming boundary, and the original upper
readout would turn that boundary into a forbidden completed differential
preimage of $y_a$. Scalar actions are those of the actual native class map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Actual upper cycle map into the original completion complex.**

The linear map $j:W\to C^0$ is the inverse upper chart $y\mapsto(0,y)$.
It includes every original completed upper vector into the actual
zero-degree term.

Source: derived here. -/
def directSumShiftCompletionUpperCycleLinear :
    directSumShiftCompletedCoordinates k →ₗ[k] (directSumShiftCompletionComplex k).X 0 :=
  (directSumShiftCompletionUpperIso k).inv.hom

/-- **Actual closedness of every original completed upper vector.**

The outgoing native differential $C^0\to C^1$ is zero, so the original
upper inclusion $j(y)$ is an actual native degree-zero cycle for every $y$.

Source: derived here. -/
theorem directSumShiftCompletionUpperCycleLinear_closed
    (y : directSumShiftCompletedCoordinates k) :
    (directSumShiftCompletionComplex k).d 0 1
      (directSumShiftCompletionUpperCycleLinear k y) = 0 := by
  change (directSumShiftCompletionComplex k).d 0 ((0 : ℤ) + 1) _ = 0
  rw [directSumShiftCompletionComplex_d]
  apply Subtype.ext
  simp [directSumShiftCompletionDegreeDifferential]

/-- **Canonical original completed degree-zero class map.**

The native linear map $c:W\to H^0(C)$ sends $y$ to the class of the
actual upper cycle $j(y)$. The successor witness is the native cochain
shape equality $\operatorname{next}(0)=1$.

Source: derived here. -/
def directSumShiftCompletionClassLinear :
    directSumShiftCompletedCoordinates k →ₗ[k] (directSumShiftCompletionComplex k).homology 0 :=
  (directSumShiftCompletionComplex k).moduleCatHomologyClass
    ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 0 1 rfl))
    (directSumShiftCompletionUpperCycleLinear k)
    (directSumShiftCompletionUpperCycleLinear_closed k)

/-- **Actual native completed coefficient homology class.**

For $a\in k$, define $c_a=c(y_a)$ using the original completed upper
vector $y_a=(ae_0)_N$. Both the cycle and its canonical homology class
belong to the actual completion complex.

Source: derived here. -/
def directSumShiftCompletionCoefficientClass (a : k) :
    (directSumShiftCompletionComplex k).homology 0 :=
  directSumShiftCompletionClassLinear k (directSumShiftCompletedCoefficient k a)

/-- **A zero actual completed coefficient class supplies a literal boundary preimage.**

If $c_a=0$, the native incoming-boundary criterion supplies
$x\in C^{-1}$ with $dx=j(y_a)$. Reading its original lower coordinates
gives an actual solution $\partial x'=y_a$ in $W$.

Source: derived here. -/
theorem directSumShiftCompletionCoefficientClass_zero_preimage (a : k)
    (ha : directSumShiftCompletionCoefficientClass k a = 0) :
    ∃ x : directSumShiftCompletedCoordinates k,
      directSumShiftCompletedDifferential k x = directSumShiftCompletedCoefficient k a := by
  have h := (directSumShiftCompletionComplex k).moduleCatHomologyClass_eq_zero_iff
    ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 0 1 rfl))
    (directSumShiftCompletionUpperCycleLinear k)
    (directSumShiftCompletionUpperCycleLinear_closed k)
    ((ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (-1) 0 rfl))
    (directSumShiftCompletedCoefficient k a)
  obtain ⟨x, hx⟩ := h.1 ha
  let y := (directSumShiftCompletionLowerIso k).hom x
  have hd := congrArg (fun f => f y) (directSumShiftCompletionComplex_d_readout k)
  change (directSumShiftCompletionUpperIso k).hom
      ((directSumShiftCompletionComplex k).d (-1) 0
        ((directSumShiftCompletionLowerIso k).inv y)) =
    directSumShiftCompletedDifferential k y at hd
  have hxy : (directSumShiftCompletionLowerIso k).inv y = x :=
    (directSumShiftCompletionLowerIso k).hom_inv_id_apply x
  rw [hxy, hx] at hd
  change directSumShiftCompletedCoefficient k a = directSumShiftCompletedDifferential k y at hd
  exact ⟨y, hd.symm⟩

/-- **Nonzero actual native completed coefficient homology class.**

For $a\ne0$, the canonical native class $c_a\in H^0(C)$ is nonzero.
A zero class would contradict the actual completed no-preimage theorem
proved from the direct-sum finite-support obstruction.

Source: derived here. -/
theorem directSumShiftCompletionCoefficientClass_ne_zero (a : k) (ha : a ≠ 0) :
    directSumShiftCompletionCoefficientClass k a ≠ 0 := by
  intro hz
  exact directSumShiftCompletedDifferential_no_preimage k a ha
    (directSumShiftCompletionCoefficientClass_zero_preimage k a hz)

/-- **Original scalar action on the completed coefficient vector.**

For $z\in\mathbb Z$, the actual upper vector satisfies $zy_a=y_{za}$
in every original row, using scalar action on the finitely supported
basis vector $ae_0$.

Source: derived here. -/
theorem directSumShiftCompletedCoefficient_zsmul (z : ℤ) (a : k) :
    z • directSumShiftCompletedCoefficient k a = directSumShiftCompletedCoefficient k (z • a) := by
  funext N
  exact Finsupp.smul_single _ _ _

/-- **Original integer-scalar action on the actual completed homology class.**

For the canonical native class, $zc_a=c_{za}$. The equality follows from
linearity of the actual class map and the original coefficient-vector
scalar equation, without a splitting or nonzero-class premise.

Source: derived here. -/
theorem directSumShiftCompletionCoefficientClass_zsmul (z : ℤ) (a : k) :
    z • directSumShiftCompletionCoefficientClass k a =
      directSumShiftCompletionCoefficientClass k (z • a) := by
  unfold directSumShiftCompletionCoefficientClass
  rw [← map_zsmul, directSumShiftCompletedCoefficient_zsmul]

/-- **Zero original coefficient gives the zero actual completed class.**

The coefficient vector $y_0$ is zero, so its canonical native homology
class is zero in the actual completion complex.

Source: derived here. -/
theorem directSumShiftCompletionCoefficientClass_zero :
    directSumShiftCompletionCoefficientClass k 0 = 0 := by
  unfold directSumShiftCompletionCoefficientClass directSumShiftCompletedCoefficient
  have h : (fun _ : ℕ => (Finsupp.single 0 (0 : k) : ℕ →₀ k)) = 0 := by
    funext N
    exact Finsupp.single_zero _
  rw [h, map_zero]

end CochainComplex.NegativeCyclic
