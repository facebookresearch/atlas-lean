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

/-- **Composition of signed mask-correlation matrices.** Let $n,m,\ell$ be positive widths.
Let $S$ be any fixed map from $n$-bit to $m$-bit vectors, and $T$ any fixed map from
$m$-bit to $\ell$-bit vectors. Write $C_F$ for the rational signed correlation matrix
of a map $F$, with input masks as rows and output masks as columns. For every input mask
$u$ and output mask $w$, the entry $C_{T\circ S}(u,w)$ is the sum of $C_S(u,v)C_T(v,w)$
over all $m$-bit masks $v$, including zero. Each matrix is normalized by its own input
size: $2^n$ for $S$ and $T\circ S$, and $2^m$ for $T$.

Source: J. Daemen, R. Govaerts and J. Vandewalle, “Correlation Matrices”, equations (15)–(16),
https://doi.org/10.1007/3-540-60590-8_21, with the mask indices transposed.

Source: J. Daemen, *Cipher and Hash Function Design*, §5.4.2, equations (5.23)–(5.24),
https://cs.ru.nl/~joan/papers/JDA_Thesis_1995.pdf. -/
theorem_wanted signedMaskCorrelationMatrix_comp (n m ℓ : ℕ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (S : (Fin n → Bool) → (Fin m → Bool))
    (T : (Fin m → Bool) → (Fin ℓ → Bool)) (u : Fin n → Bool) (w : Fin ℓ → Bool) :
    correlationMatrix (T ∘ S) u w =
      ∑ v : Fin m → Bool, correlationMatrix S u v * correlationMatrix T v w

end Cslib.Crypto.SymmetricKey.MaskCorrelation

end
