/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactors

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Total local degree of finite adelic tensor factors

Let `E/K` be a finite field extension, let `F/K` be a field extension, and suppose the tensor
algebra `E ⊗[K] F` is presented as a finite product of nontrivial local Artinian Noetherian
`F`-algebras that are finite-dimensional over `F`. The degree of `E/K` equals the sum of the
products of each factor's composition length and its residue-field degree over `F`. The
calculation does not require separability of `E/K` or reducedness of the factors.

## References

* Xinyi Yuan and Shou-Wu Zhang, *Adelic Line Bundles on Quasi-Projective Varieties*, Princeton
  University Press (2026), §3.4 (ch. 3, pp. 58–98) and §5.3.1 (ch. 5, pp. 131–180),
  for the adelic and height context. This theorem is the finite-algebra degree calculation,
  not an analytification or a height theorem from the book.
* The Stacks Project, Lemmas 10.52.10 (Tag 00J2) and 10.53.6 (Tag 00JB), for simple modules
  and finite length of Artinian rings. Mathlib's `IsLocalRing.length_restrictScalars` accounts
  for the residue degree of the simple subquotients.
-/

set_option autoImplicit false

namespace WantedExt.AlgebraicGeometry.FiniteAdelicTensorFactors

open MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactors
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Local length times local residue rank sums to the actual field degree. -/
public theorem totalLocalDegree (K E F : Type) [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [FiniteDimensional K E]
    (D : Factorization K E F) : totalWeight D = Module.finrank K E := by
  calc
    totalWeight D = ∑ i : D.index, Module.finrank F (D.factor i) := by
      unfold totalWeight
      apply Finset.sum_congr rfl
      intro i _
      have h := IsLocalRing.length_restrictScalars F (D.factor i) (D.factor i)
      rw [Module.length_eq_finrank F (D.factor i),
        ← Module.length_eq_of_surjective (M := Residue D i)
          (IsLocalRing.residue_surjective (R := F)),
        Module.length_eq_finrank F (Residue D i)] at h
      simpa [metricWeight, factorLength, residueRank] using (congrArg ENat.toNat h).symm
    _ = Module.finrank F (CompletedTensor K E F) := by
      rw [D.decomposition.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    _ = Module.finrank F (F ⊗[K] E) :=
      (Algebra.TensorProduct.commRight K F E).toLinearEquiv.finrank_eq.symm
    _ = Module.finrank K E := Module.finrank_baseChange

end WantedExt.AlgebraicGeometry.FiniteAdelicTensorFactors
