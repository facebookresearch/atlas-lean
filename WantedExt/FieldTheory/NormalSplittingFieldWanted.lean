/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField

@[expose] public section

namespace WantedExt.FieldTheory.NormalSplittingFieldWanted

/-- **Finite normal extensions are exactly splitting fields.** A finite extension `E/F`
of fields is normal if and only if some nonzero polynomial over `F` splits over `E`
and its roots generate `E` as a field over `F`. The finiteness hypothesis is as in
the source.

Source: Keith Conrad, *The Galois Correspondence*, Theorem 3.18. -/
public theorem_wanted normal_iff_exists_nonzero_splits_adjoin_eq_top
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] :
    Normal F E ↔ ∃ p : Polynomial F, p ≠ 0 ∧
      (Polynomial.map (algebraMap F E) p).Splits ∧
      IntermediateField.adjoin F (Polynomial.rootSet p E) = ⊤

end WantedExt.FieldTheory.NormalSplittingFieldWanted
