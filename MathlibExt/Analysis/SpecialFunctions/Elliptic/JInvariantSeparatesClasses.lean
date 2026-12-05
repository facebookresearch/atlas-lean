/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariantDeterminesHomothety

/-!
# The `j`-invariant separates lattices in a subfield up to scaling by the subfield

`PeriodPair.jInvariant_eq_iff_exists_mem_subfield`: for a subfield `K` of `ℂ` and period pairs
`L`, `L'` whose lattices lie in `K`, `j(L) = j(L')` if and only if `L' = c L` for a nonzero
`c ∈ K`. By `PeriodPair.jInvariant_eq_iff_isHomothetic`, `j(L) = j(L')` exactly when `L' = c L`
for some nonzero `c ∈ ℂ`; then `c = c ω₁ / ω₁` with `ω₁ ∈ L` and `c ω₁ ∈ L'` both in `K`.

For an imaginary quadratic field `K` and an order `𝒪` of `K`, the proper fractional `𝒪`-ideals are
the lattices in `K` whose endomorphism ring is `𝒪` (`PeriodPair.IsProperIdeal`), and two of them
have the same class in the class group of `𝒪` exactly when one is a nonzero element of `K` times
the other: so the `j`-invariant separates these classes.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 16,
  Definitions 16.10–16.11 and Theorem 16.12, pp. 6–7, and Lecture 20, §20.3 (cited as stated).
-/

@[expose] public section

open scoped Pointwise

namespace PeriodPair

/-- **The `j`-invariant separates lattices in a subfield.** Let `K` be a subfield of `ℂ` and `L`,
`L'` period pairs whose lattices are contained in `K`. Then `L` and `L'` have the same
`j`-invariant if and only if the lattice of `L'` is `c` times the lattice of `L` for some nonzero
`c ∈ K`.

For proper fractional ideals of an order `𝒪` of an imaginary quadratic field `K`, this says that
`j(𝔞) = j(𝔟)` exactly when `𝔞` and `𝔟` have the same class in the class group of `𝒪`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 16,
Definitions 16.10–16.11 and Theorem 16.12, pp. 6–7 (cited as stated). -/
theorem jInvariant_eq_iff_exists_mem_subfield (K : Subfield ℂ) {L L' : PeriodPair}
    (hL : (L.lattice : Set ℂ) ⊆ K) (hL' : (L'.lattice : Set ℂ) ⊆ K) :
    L.jInvariant = L'.jInvariant ↔
      ∃ c ∈ K, c ≠ 0 ∧ (L'.lattice : Set ℂ) = c • (L.lattice : Set ℂ) := by
  rw [jInvariant_eq_iff_isHomothetic]
  refine ⟨fun ⟨c, hc, h⟩ => ⟨c, ?_, hc, h⟩, fun ⟨c, _, hc, h⟩ => ⟨c, hc, h⟩⟩
  have h0 : L.ω₁ ≠ 0 := L.indep.ne_zero 0
  have h1 : L.ω₁ ∈ K := hL L.ω₁_mem_lattice
  have h2 : c * L.ω₁ ∈ K := hL' (h ▸ Set.smul_mem_smul_set L.ω₁_mem_lattice)
  have : c = c * L.ω₁ / L.ω₁ := by field_simp
  rw [this]
  exact K.div_mem h2 h1

end PeriodPair
