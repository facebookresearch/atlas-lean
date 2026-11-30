/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.GroupTheory.Subgroup.Saturated

/-!
# `p`-adic independence of a family whose integer combinations detect divisibility by `p`

Let `p` be a prime, `N` a `ℤ_p`-module with no `p`-torsion, and `e : ι → N` a finite family such
that an integer combination `∑ nᵢ eᵢ` lies in `p N` only when every `nᵢ` is divisible by `p`. Then
`e` is linearly independent over `ℤ_p` and the `ℤ_p`-span of `e` is `p`-saturated in `N`
(`PadicInt.linearIndependent_and_saturated_of_dvd`), hence saturated as an additive subgroup in the
sense of `AddSubgroup.NSMulSaturated` (`PadicInt.nsmulSaturated_span_of_dvd`); if `N` is finite
over `ℤ_p`, the family has at most `finrank ℤ_p N` members.

For `e` the images under `α ↦ T_ℓ α` of a `ℤ`-basis of `Hom(A, B)` and `N = Hom(T_ℓ A, T_ℓ B)`, the
hypothesis is the divisibility of homomorphisms detected on Tate modules, and the conclusion is the
injectivity of `Hom(A, B) ⊗ ℤ_ℓ → Hom(T_ℓ A, T_ℓ B)` with torsion-free cokernel and the bound on the
rank of `Hom(A, B)`.

## References

* J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Storrs, 1984), Springer, 1986,
  103–150, Theorem 12.5, p. 123, and its proof with Lemma 12.6, p. 124,
  <https://www.jmilne.org/math/articles/1986b.pdf>.
* J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), Chapter I, Theorem 10.15
  and Lemma 10.16, p. 49, <https://www.jmilne.org/math/CourseNotes/AV.pdf>.
-/

@[expose] public section

namespace PadicInt

open Submodule

variable {p : ℕ} [Fact p.Prime]

-- Every `p`-adic integer is congruent modulo `p` to an integer.
theorem exists_sub_intCast_mem_span_p (x : ℤ_[p]) :
    ∃ n : ℤ, x - n ∈ Ideal.span {(p : ℤ_[p])} := by
  obtain ⟨n, -, hn⟩ := exists_mem_range x
  exact ⟨n, by rw [← maximalIdeal_eq_span_p]; simpa using hn⟩

variable {ι : Type*} [Fintype ι] {N : Type*} [AddCommGroup N] [Module ℤ_[p] N]

-- If integer combinations of `e` detect divisibility by `p`, so do `p`-adic ones.
theorem dvd_of_sum_smul_eq_smul {e : ι → N}
    (he : ∀ n : ι → ℤ, (∃ y : N, ∑ i, (n i : ℤ_[p]) • e i = (p : ℤ_[p]) • y) →
      ∀ i, (p : ℤ) ∣ n i)
    (b : ι → ℤ_[p]) (hb : ∃ y : N, ∑ i, b i • e i = (p : ℤ_[p]) • y) :
    ∀ i, (p : ℤ_[p]) ∣ b i := by
  choose n hn using fun i => exists_sub_intCast_mem_span_p (b i)
  choose c hc using fun i => Ideal.mem_span_singleton'.1 (hn i)
  obtain ⟨y, hy⟩ := hb
  have hn' : ∀ i, (n i : ℤ_[p]) • e i = b i • e i - (p : ℤ_[p]) • (c i • e i) := by
    intro i
    rw [smul_smul, ← sub_smul]
    congr 1
    linear_combination hc i
  have hdiv := he n ⟨y - ∑ i, c i • e i, by
    simp only [hn', Finset.sum_sub_distrib, hy, ← Finset.smul_sum, smul_sub]⟩
  intro i
  obtain ⟨t, ht⟩ := hdiv i
  have ht' : (n i : ℤ_[p]) = p * t := by rw [ht]; push_cast; ring
  exact ⟨t + c i, by linear_combination -(hc i) + ht'⟩

/-- **A family whose integer combinations detect divisibility by `p` is `p`-adically independent,
with `p`-saturated span.** Let `p` be a prime, `N` a `ℤ_p`-module with no `p`-torsion
(`p • x = 0` only for `x = 0`), and `e : ι → N` a finite family such that an integer combination
`∑ nᵢ eᵢ` lies in `p N` only when every `nᵢ` is divisible by `p`. Then `e` is linearly independent
over `ℤ_p`, and its `ℤ_p`-span is `p`-saturated: if `p • ψ` lies in the span, so does `ψ`. As every
nonzero `p`-adic integer is a unit times a power of `p`, the quotient of `N` by the span is then
torsion-free.

For `e` the images under `α ↦ T_ℓ α` of a `ℤ`-basis of `Hom(A, B)`, for abelian varieties `A` and
`B` and `N = Hom(T_ℓ A, T_ℓ B)`, the hypothesis is the divisibility of homomorphisms detected on
Tate modules, and the conclusion is that `Hom(A, B) ⊗ ℤ_ℓ → Hom(T_ℓ A, T_ℓ B)` is injective with
torsion-free cokernel.

Source: J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Storrs, 1984), Springer, 1986,
Theorem 12.5, p. 123, and its proof with Lemma 12.6, p. 124; J. S. Milne, *Abelian Varieties*,
course notes, version 2.00 (2008), Chapter I, Theorem 10.15 and Lemma 10.16, p. 49. -/
theorem linearIndependent_and_saturated_of_dvd
    (hN : ∀ x : N, (p : ℤ_[p]) • x = 0 → x = 0) (e : ι → N)
    (he : ∀ n : ι → ℤ, (∃ y : N, ∑ i, (n i : ℤ_[p]) • e i = (p : ℤ_[p]) • y) →
      ∀ i, (p : ℤ) ∣ n i) :
    LinearIndependent ℤ_[p] e ∧
      ∀ ψ : N, (p : ℤ_[p]) • ψ ∈ span ℤ_[p] (Set.range e) → ψ ∈ span ℤ_[p] (Set.range e) := by
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg => ?_, fun ψ hψ => ?_⟩
  · have key : ∀ (k : ℕ) (g : ι → ℤ_[p]), ∑ i, g i • e i = 0 → ∀ i, (p : ℤ_[p]) ^ k ∣ g i := by
      intro k
      induction k with
      | zero => intro g _ i; simp
      | succ k ih =>
        intro g hg
        choose g' hg' using dvd_of_sum_smul_eq_smul he g ⟨0, by simp [hg]⟩
        have hsum : ∑ i, g' i • e i = 0 := by
          apply hN
          simp only [Finset.smul_sum, smul_smul, ← hg']
          exact hg
        intro i
        obtain ⟨c, hc⟩ := ih g' hsum i
        exact ⟨c, by rw [hg' i, hc]; ring⟩
    intro i
    by_contra h
    have hmem := (mem_span_pow_iff_le_valuation (g i) h ((g i).valuation + 1)).1
      (Ideal.mem_span_singleton.2 (key _ g hg i))
    omega
  · obtain ⟨c, hc⟩ := mem_span_range_iff_exists_fun ℤ_[p] |>.1 hψ
    choose c' hc' using dvd_of_sum_smul_eq_smul he c ⟨ψ, hc⟩
    refine mem_span_range_iff_exists_fun ℤ_[p] |>.2 ⟨c', ?_⟩
    have h0 : (p : ℤ_[p]) • (∑ i, c' i • e i - ψ) = 0 := by
      rw [smul_sub, Finset.smul_sum]
      simp only [smul_smul, ← hc', hc, sub_self]
    exact sub_eq_zero.1 (hN _ h0)

-- The rank bound: such a family has at most `finrank ℤ_p N` members.
theorem card_le_finrank_of_dvd [Module.Finite ℤ_[p] N]
    (hN : ∀ x : N, (p : ℤ_[p]) • x = 0 → x = 0) (e : ι → N)
    (he : ∀ n : ι → ℤ, (∃ y : N, ∑ i, (n i : ℤ_[p]) • e i = (p : ℤ_[p]) • y) →
      ∀ i, (p : ℤ) ∣ n i) :
    Fintype.card ι ≤ Module.finrank ℤ_[p] N :=
  (linearIndependent_and_saturated_of_dvd hN e he).1.fintype_card_le_finrank

-- The span is also saturated in the sense of Mathlib's `AddSubgroup.NSMulSaturated`: if `n • ψ`
-- lies in the span for a positive integer `n`, so does `ψ`. Write `n = p ^ k * u` with `p ∤ u`;
-- the factor `u` is a unit of `ℤ_p`, and the `p`-saturation above removes `p ^ k`.
theorem nsmulSaturated_span_of_dvd
    (hN : ∀ x : N, (p : ℤ_[p]) • x = 0 → x = 0) (e : ι → N)
    (he : ∀ n : ι → ℤ, (∃ y : N, ∑ i, (n i : ℤ_[p]) • e i = (p : ℤ_[p]) • y) →
      ∀ i, (p : ℤ) ∣ n i) :
    (span ℤ_[p] (Set.range e)).toAddSubgroup.NSMulSaturated := by
  have hsat := (linearIndependent_and_saturated_of_dvd hN e he).2
  have key : ∀ (k : ℕ) (φ : N), (p : ℤ_[p]) ^ k • φ ∈ span ℤ_[p] (Set.range e) →
      φ ∈ span ℤ_[p] (Set.range e) := by
    intro k
    induction k with
    | zero => intro φ h; simpa using h
    | succ k ih =>
      intro φ h
      apply hsat
      apply ih
      rwa [smul_smul, ← pow_succ]
  intro n ψ hψ
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl rfl
  right
  obtain ⟨k, u, hu, rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn p (Fact.out : p.Prime).ne_one
  have hunit : IsUnit (u : ℤ_[p]) :=
    isUnit_iff.2 (norm_natCast_eq_one_iff.2 (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hu))
  change (p ^ k * u) • ψ ∈ span ℤ_[p] (Set.range e) at hψ
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_mul, Nat.cast_pow, mul_smul] at hψ
  change ψ ∈ span ℤ_[p] (Set.range e)
  exact (Submodule.smul_mem_iff_of_isUnit _ hunit).1 (key k _ hψ)

end PadicInt
