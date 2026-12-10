/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.QuantumInformation.Finite.PeriodicDiagonalMPDO

/-!
# Periodic diagonal matrix product density operators

The specification below uses the existing periodic diagonal operator construction.
-/

@[expose] public section

namespace MathlibExt.QuantumInformation.PeriodicDiagonalMPDOWanted

open scoped ComplexOrder

open MathlibExt.QuantumInformation.Finite

/-- **Periodic diagonal matrix product density operators.** For positive physical and bond
dimensions `d` and `D`, an arbitrary family `A` of complex square matrices defines, at every
positive length `L`, an operator on the product basis `Fin L → Fin d`. Its diagonal entries
are traces of the products in increasing site order; its off-diagonal entries are zero.
The same `A` is used at every site, and the trace closes the bond indices periodically.
No normalization or positivity of `A` or of the operator is assumed. The operator is
positive semidefinite exactly when every word's trace has nonnegative real part and zero
imaginary part.

The source reserves the name MPDO for families positive at every positive length; here
`periodicDiagonalMPDO` also denotes the unrestricted operator used in Problem 2. Integer
or rational entry restrictions concern decision inputs, not this complex construction.

Source: G. De las Cuevas, T. S. Cubitt, J. I. Cirac, M. M. Wolf and D. Pérez-García,
*Fundamental limitations in the purifications of tensor networks*, J. Math. Phys. 57(7),
071902 (2016), https://doi.org/10.1063/1.4954983; arXiv:1512.05709v2, Eq. (1) and Problem 2. -/
public theorem_wanted periodicDiagonalMPDO_specification
    (d D : ℕ) [NeZero d] [NeZero D] (A : Fin d → Matrix (Fin D) (Fin D) ℂ) :
    ∀ (L : ℕ) [NeZero L],
      (∀ u v : Fin L → Fin d,
        periodicDiagonalMPDO A u v =
          if u = v then Matrix.trace (List.ofFn fun j ↦ A (u j)).prod else 0) ∧
      ((periodicDiagonalMPDO (L := L) A).PosSemidef ↔ ∀ w : Fin L → Fin d,
        let t := Matrix.trace (List.ofFn fun j ↦ A (w j)).prod
        0 ≤ t.re ∧ t.im = 0)

end MathlibExt.QuantumInformation.PeriodicDiagonalMPDOWanted
