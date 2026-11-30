/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Projected entangled pair states on a finite square lattice

Place the same five-index tensor at every site of a nonempty rectangular patch of a square
lattice. The two ends of each internal horizontal or vertical bond use a common summation
index. The outward legs are closed with an arbitrary boundary vector, not necessarily a
product of one-leg vectors. The result is an unnormalized physical tensor, possibly zero.

## References

G. Scarpa, A. Molnár, Y. Ge, J. J. García-Ripoll, N. Schuch, D. Pérez-García and S. Iblisdir,
*Projected Entangled Pair States: Fundamental Analytical and Numerical Limitations*,
Physical Review Letters 125(21), 210504 (2020), https://doi.org/10.1103/PhysRevLett.125.210504,
Fig. 1 and the review of the PEPS formalism immediately before the tiling problem.
-/

@[expose] public section

open Module
open scoped BigOperators TensorProduct

namespace MathlibExt.QuantumInformation.Finite

variable {h w d D : ℕ}

/-- **Projected entangled pair state.** On a patch with `h + 1` rows and `w + 1` columns,
use one tensor `A` at every site, with natural-number physical dimension `d` and virtual dimension
`D`. Its arguments are the physical, left, up, right and down indices in that order.
In each row the horizontal bond labels are indexed by the column of their left endpoint;
in each column the vertical labels are indexed by the row of their upper endpoint.

The boundary vector `b` has one factor for each outward leg, listed as left, top, right and
bottom. A site on several sides has a separate leg for each of those sides (four on a
one-site patch). The vector can be chosen separately for each patch size.
For each physical assignment, sum the product of the site entries over all internal and boundary
labels, multiplying each summand by the corresponding computational-basis coefficient of `b`
without conjugating it. The resulting coefficients give the physical tensor in the product basis.
When `d = 1` there is just one coefficient. If `d = 0`, there are no physical assignments;
if `D = 0`, there are no boundary assignments. In either case the result is zero.
No normalization or nonvanishing is required.

Source: Scarpa et al., Phys. Rev. Lett. 125, 210504 (2020), Fig. 1 and the review of the PEPS
formalism immediately before the tiling problem. -/
noncomputable def projectedEntangledPairState
    (A : Fin d → Fin D → Fin D → Fin D → Fin D → ℂ)
    (b : ⨂[ℂ] _ : Fin (h + 1) ⊕ Fin (w + 1) ⊕ Fin (h + 1) ⊕ Fin (w + 1), Fin D → ℂ) :
    ⨂[ℂ] _ : Fin (h + 1) × Fin (w + 1), Fin d → ℂ :=
  (Basis.piTensorProduct fun _ ↦ Pi.basisFun ℂ (Fin d)).equivFun.symm fun i ↦
    ∑ a, (Basis.piTensorProduct fun _ ↦ Pi.basisFun ℂ (Fin D)).repr b a *
      ∑ x : Fin (h + 1) × Fin w → Fin D, ∑ y : Fin h × Fin (w + 1) → Fin D,
        ∏ p : Fin (h + 1) × Fin (w + 1), A (i p)
          (Fin.cons (α := fun _ ↦ Fin D) (a (.inl p.1)) (fun j ↦ x (p.1, j)) p.2)
          (Fin.cons (α := fun _ ↦ Fin D) (a (.inr (.inl p.2))) (fun j ↦ y (j, p.2)) p.1)
          (Fin.snoc (α := fun _ ↦ Fin D) (fun j ↦ x (p.1, j)) (a (.inr (.inr (.inl p.1)))) p.2)
          (Fin.snoc (α := fun _ ↦ Fin D) (fun j ↦ y (j, p.2)) (a (.inr (.inr (.inr p.2)))) p.1)

/-- **Coefficients of a projected entangled pair state.** In the product of the standard
bases, a coefficient is a sum over the boundary labeling `a`, weighted by the corresponding
boundary coefficient, of the contraction over horizontal labels `x` and vertical labels `y`.
Prepending the incident boundary label gives the left or up legs, and appending it gives
the right or down legs. -/
theorem repr_projectedEntangledPairState
    (A : Fin d → Fin D → Fin D → Fin D → Fin D → ℂ)
    (b : ⨂[ℂ] _ : Fin (h + 1) ⊕ Fin (w + 1) ⊕ Fin (h + 1) ⊕ Fin (w + 1), Fin D → ℂ)
    (i : Fin (h + 1) × Fin (w + 1) → Fin d) :
    (Basis.piTensorProduct fun _ ↦ Pi.basisFun ℂ (Fin d)).repr (projectedEntangledPairState A b) i =
      ∑ a, (Basis.piTensorProduct fun _ ↦ Pi.basisFun ℂ (Fin D)).repr b a *
        ∑ x : Fin (h + 1) × Fin w → Fin D, ∑ y : Fin h × Fin (w + 1) → Fin D,
          ∏ p : Fin (h + 1) × Fin (w + 1), A (i p)
            (Fin.cons (α := fun _ ↦ Fin D) (a (.inl p.1)) (fun j ↦ x (p.1, j)) p.2)
            (Fin.cons (α := fun _ ↦ Fin D) (a (.inr (.inl p.2))) (fun j ↦ y (j, p.2)) p.1)
            (Fin.snoc (α := fun _ ↦ Fin D) (fun j ↦ x (p.1, j)) (a (.inr (.inr (.inl p.1)))) p.2)
            (Fin.snoc (α := fun _ ↦ Fin D) (fun j ↦ y (j, p.2))
              (a (.inr (.inr (.inr p.2)))) p.1) := by
  rw [← Basis.equivFun_apply]
  simp only [projectedEntangledPairState, LinearEquiv.apply_symm_apply]

end MathlibExt.QuantumInformation.Finite
