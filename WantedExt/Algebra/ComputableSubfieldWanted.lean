/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.ComputableSubfield
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Computability.RE

@[expose] public section

namespace MathlibExt.Algebra.ComputableSubfieldWanted

/-- **Computable subfields.** A subfield `k₀` of a field `K` is computable precisely when
there is a computable set `D` of natural-number codes and a bijection `ν : k₀ ≃ D` such that
addition, multiplication, negation and inversion are computed on these codes by total
computable functions on natural numbers. All four operations use the same bijection; its
injectivity makes equality decidable by comparing codes. The algorithms' values outside
`D` are unrestricted. Computable membership in `D` allows operations defined only on valid
codes to be extended to total algorithms by returning the code of zero on invalid inputs.
Inversion uses the field convention `0⁻¹ = 0`, so its algorithm is defined at the code of zero.

This characterizes the existing `Subfield.IsComputable`, which uses a single `Primcodable`
structure, by an explicit natural-number presentation. The ambient field `K` may be
uncountable. Taking `k₀ = ⊤ : Subfield K` states the notion of a computable field itself.

Sources: M. Harrison-Trainor, A. Melnikov and R. Miller, *On computable field embeddings and
difference closed fields*, arXiv:1506.02791v2, Section 1,
https://doi.org/10.4153/cjm-2016-044-7; M. O. Rabin, *Computable algebra, general theory and
theory of computable fields*, https://doi.org/10.1090/S0002-9947-1960-0113807-4, as cited there;
G. Pogudin, T. Scanlon and M. Wibmer, *Solving difference equations in sequences: universality
and undecidability*, arXiv:1909.03239v2, Section 3.2,
https://doi.org/10.1017/fms.2020.14, where coefficients are taken from a computable subfield. -/
public theorem_wanted isComputable_iff {K : Type*} [Field K] (k₀ : Subfield K) :
    k₀.IsComputable ↔
      ∃ (D : Set ℕ) (ν : k₀ ≃ D) (addCode mulCode : ℕ → ℕ → ℕ)
        (negCode invCode : ℕ → ℕ),
        ComputablePred (fun n => n ∈ D) ∧
        Computable₂ addCode ∧ Computable₂ mulCode ∧
        Computable negCode ∧ Computable invCode ∧
        (∀ x y : k₀, addCode (ν x).val (ν y).val = (ν (x + y)).val) ∧
        (∀ x y : k₀, mulCode (ν x).val (ν y).val = (ν (x * y)).val) ∧
        (∀ x : k₀, negCode (ν x).val = (ν (-x)).val) ∧
        (∀ x : k₀, invCode (ν x).val = (ν x⁻¹).val)

end MathlibExt.Algebra.ComputableSubfieldWanted
