/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.SignedMaskCorrelationMatrix

@[expose] public section

open scoped BigOperators

namespace Cslib.Crypto.SymmetricKey.MaskCorrelation

/-- **Composition of signed mask-correlation matrices.** For positive widths and arbitrary
fixed binary maps `S` and `T`, each signed correlation of `T ∘ S` is the sum over all
intermediate masks of the product of the corresponding correlations of `S` and `T`.
Input masks index rows and output masks index columns. Entries are rational and normalized
by each map's own domain size: `2 ^ n` for `S` and `T ∘ S`, and `2 ^ m` for `T`.
The intermediate sum includes zero, and both endpoint masks are unrestricted.

Sources: J. Daemen, R. Govaerts and J. Vandewalle, “Correlation Matrices”, equations
(15)–(16), https://doi.org/10.1007/3-540-60590-8_21, transposed to input-mask-first indexing;
J. Daemen, *Cipher and Hash Function Design*, §5.4.2. -/
theorem_wanted signedMaskCorrelationMatrix_comp (n m ℓ : ℕ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (S : (Fin n → Bool) → (Fin m → Bool))
    (T : (Fin m → Bool) → (Fin ℓ → Bool)) (u : Fin n → Bool) (w : Fin ℓ → Bool) :
    correlationMatrix (T ∘ S) u w =
      ∑ v : Fin m → Bool, correlationMatrix S u v * correlationMatrix T v w

end Cslib.Crypto.SymmetricKey.MaskCorrelation

end
