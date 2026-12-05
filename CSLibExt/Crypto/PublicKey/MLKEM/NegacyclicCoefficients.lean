/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.MLKEM.Compression
public import MathlibExt.RingTheory.Polynomial.Negacyclic

/-!
# ML-KEM compression on negacyclic coefficient vectors

`compressPolynomial` and `decompressPolynomial` act on `AdjoinRoot (X ^ n + 1)` over `ZMod q`, the
negacyclic ring `NegacyclicRing (ZMod q) n`. For `n > 0`, compression applies the scalar
compression map to each entry of the coefficient vector `NegacyclicRing.coeffEquiv (ZMod q) n f`,
and decompression gives the element whose coefficient vector is the entrywise scalar
decompression of its input.

## References

* National Institute of Standards and Technology, *Module-Lattice-Based Key-Encapsulation
  Mechanism Standard*, FIPS 203 (2024), §2.4.4, Eqs. (2.4)–(2.5), §2.4.8, Eq. (2.15), and §4.2.1,
  Eqs. (4.7)–(4.8).
-/

public section

open Polynomial

namespace Cslib.Crypto.PublicKey.MLKEM

variable {q n : ℕ} [NeZero q] [NeZero n]

/-- **ML-KEM compression of negacyclic coefficient vectors.** For nonzero `q`, `n ≥ 1` and natural
width `d`, compressing `f ∈ ℤ_q[X]/(X^n + 1)` with `compressPolynomial` applies the scalar
compression map `(coefficientCompression q d).1` to each entry of the coefficient vector
`NegacyclicRing.coeffEquiv (ZMod q) n f` of `f`.

Source: National Institute of Standards and Technology, FIPS 203 (2024), §2.4.4, Eqs. (2.4)–(2.5)
(an element of `R_q` is represented by the array of its coefficients), §2.4.8, Eq. (2.15)
(`Compress_d` applied to an array acts on each entry) and §4.2.1, Eq. (4.7) (`Compress_d`), at
`q = 3329`, `n = 256` and `d < 12`. -/
theorem compressPolynomial_eq_comp_coeffEquiv (d : ℕ) (f : NegacyclicRing (ZMod q) n) :
    compressPolynomial d (NeZero.pos n) f =
      (coefficientCompression q d).1 ∘ NegacyclicRing.coeffEquiv (ZMod q) n f := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective f
  funext i
  rw [compressPolynomial_mk_apply, Function.comp_apply, NegacyclicRing.coeffEquiv_apply,
    AdjoinRoot.modByMonicHom_mk]

/-- **ML-KEM decompression to negacyclic coefficient vectors.** For nonzero `q`, `n ≥ 1`, natural
width `d` and `a : Fin n → ZMod (2 ^ d)`, the coefficient vector
`NegacyclicRing.coeffEquiv (ZMod q) n` of the element `decompressPolynomial d a` of
`ℤ_q[X]/(X^n + 1)` is the scalar decompression map `(coefficientCompression q d).2` applied to each
entry of `a`.

Source: National Institute of Standards and Technology, FIPS 203 (2024), §2.4.4, Eqs. (2.4)–(2.5)
(an element of `R_q` is represented by the array of its coefficients), §2.4.8 (an algorithm applied
to an array acts on each entry) and §4.2.1, Eq. (4.8) (`Decompress_d`), at `q = 3329`, `n = 256`
and `d < 12`. -/
theorem coeffEquiv_decompressPolynomial (d : ℕ) (a : Fin n → ZMod (2 ^ d)) :
    NegacyclicRing.coeffEquiv (ZMod q) n (decompressPolynomial d a) =
      (coefficientCompression q d).2 ∘ a := by
  funext i
  rw [NegacyclicRing.coeffEquiv_apply, modByMonicHom_decompressPolynomial d (NeZero.pos n)]
  simp [coeff_monomial, Finsupp.single_apply, Fin.val_inj]

end Cslib.Crypto.PublicKey.MLKEM
