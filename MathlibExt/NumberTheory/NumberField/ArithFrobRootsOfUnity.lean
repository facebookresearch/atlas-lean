/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletCharacter.GaloisCharacter

/-!
# An arithmetic Frobenius element on the roots of unity of order prime to `p`

Let `ℤ̄` be the integral closure of `ℤ` in `ℚ̄ = AlgebraicClosure ℚ`, `p` a prime and `𝔭` an ideal
of `ℤ̄` over `p`. An arithmetic Frobenius element `σ ∈ Gal(ℚ̄/ℚ)` at `𝔭` (`IsArithFrobAt ℤ σ 𝔭`)
raises every root of unity of order prime to `p` to the `p`-th power.

This specializes Mathlib's `AlgHom.IsArithFrobAt.apply_of_pow_eq_one`, which gives `σ ζ = ζ ^ q`
with `q = #(ℤ ⧸ 𝔭 ∩ ℤ)` for the roots of unity of `ℤ̄` whose order is not in `𝔭`, to the roots of
unity of `ℚ̄`, with the exponent `p`.

## Main results

* `AlgebraicClosure.apply_eq_pow_of_isArithFrobAt`: `σ ζ = ζ ^ p` when `ζ ^ m = 1` and `p ∤ m`.

## References

* J. S. Milne, *Algebraic Number Theory*, version 3.08 (July 19, 2020),
  https://www.jmilne.org/math/CourseNotes/ANT.pdf: the Frobenius element, p. 141, and
  Example 8.18, p. 143 (for a prime `p ∤ n`, the Frobenius element at `p` of `ℚ(ζ_n)/ℚ` maps
  `ζ_n` to `ζ_n ^ p`).
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §3.1 and footnote (1), p. 513, for the arithmetic Frobenius convention.
-/

@[expose] public section

set_option autoImplicit false

namespace AlgebraicClosure

local notation "ℚ̄" => AlgebraicClosure ℚ

local notation "ℤ̄" => integralClosure ℤ (AlgebraicClosure ℚ)

/-- **An arithmetic Frobenius element raises roots of unity of order prime to `p` to the `p`-th
power.** Let `p` be a prime, `m` a natural number prime to `p` (so `m ≥ 1`), `ℤ̄` the integral
closure of `ℤ` in `ℚ̄ = AlgebraicClosure ℚ`, `𝔭` an ideal of `ℤ̄` over `p` (`𝔭 ∩ ℤ = pℤ`, as for
the maximal ideal of a place of `ℚ̄` above `p`), and `σ ∈ Gal(ℚ̄/ℚ)` an arithmetic Frobenius
element at `𝔭` (`IsArithFrobAt ℤ σ 𝔭`: `σ x ≡ x ^ p mod 𝔭` for all `x ∈ ℤ̄`). Then `σ ζ = ζ ^ p`
for every `ζ ∈ ℚ̄` with `ζ ^ m = 1`.

Source: J. S. Milne, *Algebraic Number Theory*, v3.08, p. 141 and Example 8.18, p. 143: for
$p\nmid n$, Frobenius in $\mathbb Q(\zeta_n)/\mathbb Q$ sends the primitive root $\zeta_n$ to
$\zeta_n^p$. The version for an ideal of the absolute integral closure over $(p)$ is derived here.
-/
theorem apply_eq_pow_of_isArithFrobAt {p : ℕ} (hp : p.Prime) {m : ℕ}
    (hpm : p.Coprime m) (𝔭 : Ideal ℤ̄) (h𝔭 : 𝔭.under ℤ = Ideal.span {(p : ℤ)})
    (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (hσ : IsArithFrobAt ℤ σ 𝔭) {ζ : ℚ̄} (hζ : ζ ^ m = 1) :
    σ ζ = ζ ^ p := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne' (Nat.coprime_zero_right p |>.mp hpm)
  have : NeZero m := ⟨hm⟩
  -- the root of unity `ζ` as an element of `ℤ̄`
  set z : ℤ̄ := ⟨ζ, MetaMathlibExt.DirichletGalois.isIntegral_of_pow_eq_one hζ⟩
  have hz : z ^ m = 1 := Subtype.ext (by simpa [z] using hζ)
  -- `p ∈ 𝔭` and `𝔭 ≠ ⊤`, so `m ∉ 𝔭`
  have hp𝔭 : (p : ℤ̄) ∈ 𝔭 := by
    have h : (p : ℤ) ∈ 𝔭.under ℤ := h𝔭 ▸ Ideal.mem_span_singleton_self _
    rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at h
  have htop : 𝔭 ≠ ⊤ := by
    rintro rfl
    apply (Nat.prime_iff_prime_int.mp hp).not_isUnit
    rw [← Ideal.span_singleton_eq_top, ← h𝔭, Ideal.under_def]
    exact Ideal.comap_top
  have hm𝔭 : (m : ℤ̄) ∉ 𝔭 :=
    MetaMathlibExt.DirichletGalois.natCast_notMem htop hp
      ((Nat.Prime.coprime_iff_not_dvd hp).mp hpm) hp𝔭
  -- the residue field of `ℤ` at `𝔭 ∩ ℤ = pℤ` has `p` elements
  have hcard : Nat.card (ℤ ⧸ 𝔭.under ℤ) = p := by
    rw [h𝔭, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have h := hσ.apply_of_pow_eq_one hz hm𝔭
  rw [hcard] at h
  exact congrArg Subtype.val h

end AlgebraicClosure
