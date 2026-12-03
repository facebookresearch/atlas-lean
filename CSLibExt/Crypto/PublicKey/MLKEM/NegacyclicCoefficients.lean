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
-/

public section

open Polynomial

namespace Cslib.Crypto.PublicKey.MLKEM

variable {q n : ℕ} [NeZero q] [NeZero n]

theorem compressPolynomial_eq_comp_coeffEquiv (d : ℕ) (f : NegacyclicRing (ZMod q) n) :
    compressPolynomial d (NeZero.pos n) f =
      (coefficientCompression q d).1 ∘ NegacyclicRing.coeffEquiv (ZMod q) n f := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective f
  funext i
  rw [compressPolynomial_mk_apply, Function.comp_apply, NegacyclicRing.coeffEquiv_apply,
    AdjoinRoot.modByMonicHom_mk]

theorem coeffEquiv_decompressPolynomial (d : ℕ) (a : Fin n → ZMod (2 ^ d)) :
    NegacyclicRing.coeffEquiv (ZMod q) n (decompressPolynomial d a) =
      (coefficientCompression q d).2 ∘ a := by
  funext i
  rw [NegacyclicRing.coeffEquiv_apply, modByMonicHom_decompressPolynomial d (NeZero.pos n)]
  simp [coeff_monomial, Finsupp.single_apply, Fin.val_inj]

end Cslib.Crypto.PublicKey.MLKEM
