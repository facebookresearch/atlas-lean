/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Computability.Partrec

/-!
# Computable subfields

A field is computable when its elements are associated with natural numbers in such a way that
the field operations become computable functions on these numbers. This file states the notion for
a subfield of an arbitrary field with Mathlib's computability API: the numbering is a `Primcodable`
structure on the subfield, and the operations are `Computable`.

## Main definitions

* `Subfield.IsComputable`: a subfield is a computable field.

## References

* M. Harrison-Trainor, A. Melnikov and R. Miller, *On computable field embeddings and difference
  closed fields*, Canad. J. Math. 69 (2017), 1338–1363, Section 1.
* G. Pogudin, T. Scanlon and M. Wibmer, *Solving difference equations in sequences: universality
  and undecidability*, Forum Math. Sigma 8 (2020), e33, Section 3.2.
* M. O. Rabin, *Computable algebra, general theory and theory of computable fields*, Trans. Amer.
  Math. Soc. 95 (1960), 341–360, the original source of the notion, as restated in Section 1 of
  Harrison-Trainor, Melnikov and Miller.
-/

@[expose] public section

namespace Subfield

variable {K : Type*} [Field K]

/-- **Computable subfield.** A subfield `k₀` of a field `K` is computable when it is a computable
field: its elements are associated with natural numbers, by a `Primcodable` structure on `k₀` (an
injective numbering whose decoding is primitive recursive, so that it is decidable which numbers
code elements), in such a way that the field operations of `k₀`, addition, multiplication,
negation and inversion (with $0^{-1} = 0$), become computable functions on these numbers. The
field `K` itself may be uncountable, and a field `F` is computable when `⊤ : Subfield F` is.
(Rabin, *Trans. Amer. Math. Soc.* 95 (1960), the original source of the notion, as restated in
Harrison-Trainor, Melnikov and Miller, *Canad. J. Math.* 69 (2017), Section 1; Pogudin, Scanlon
and Wibmer, *Forum Math. Sigma* 8 (2020), Section 3.2.) -/
def IsComputable (k₀ : Subfield K) : Prop :=
  ∃ _ : Primcodable k₀, Computable₂ ((· + ·) : k₀ → k₀ → k₀) ∧
    Computable₂ ((· * ·) : k₀ → k₀ → k₀) ∧ Computable (fun x : k₀ => -x) ∧
    Computable (fun x : k₀ => x⁻¹)

end Subfield
