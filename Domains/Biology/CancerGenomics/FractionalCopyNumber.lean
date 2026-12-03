/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.Absolute
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fractional copy numbers from read-depth ratios

A tumour is described by genomic segments `s : S`, a finite type `ι` of clones and bulk samples
`p : P` (`CopyNumberMixture`). Clone `i` has at segment `s` the copy-number state
`(a s i, b s i)`, the numbers of copies of the alleles A and B, so that its total copy number
there is `a s i + b s i`; a distinguished normal clone has the state `(1, 1)` at every segment.
Sample `p` mixes the clones with proportions `u i p`, the weights of a point `u p` of the
standard simplex on `ι`. The fractional copy numbers of segment `s` in sample `p` are

* `f s p = ∑ i, (a s i + b s i) * u i p` (`fractionalCopyNumber`),
* `f^A s p = ∑ i, a s i * u i p` and `f^B s p = ∑ i, b s i * u i p`
  (`fractionalCopyNumberA`, `fractionalCopyNumberB`),

and the B-allele frequency is `β s p = f^B s p / f s p` (`bAlleleFrequency`, `0` when
`f s p = 0`).

The read-depth ratio `r s p` of a segment against a matched normal sample is proportional to its
fractional copy number: `f s p = γ p * r s p`, with a factor `γ p` for each sample that is not
observed. In the source's read-count model the length of a segment cancels from its read-depth
ratio (Supplementary Method 1, Supplementary Equations 6 to 8), so segment lengths do not enter
here. Zaccaria and Raphael show that segments of known clonal state fix `γ p`, and with it
every `f s p` (Theorem 1):

* a segment `s'` of total copy number `2` in every clone has `f s' p = 2`, so
  `γ p = 2 / r s' p`;
* in a sample where the normal clone has proportion `u₀`, a segment of total copy number `ω` in
  every tumour clone (every clone other than the normal one) has fractional copy number
  `mixCopy (1 - u₀) ω = (1 - u₀) * ω + 2 * u₀`, ABSOLUTE's mixture copy number at purity
  `1 - u₀` (`fractionalCopyNumber_eq_mixCopy`). For two such segments `s'` and `z'`, of total
  copy numbers `ωs` and `ωz`, eliminating `u₀` from the two equations
  `γ p * r s' p = mixCopy (1 - u₀) ωs` and `γ p * r z' p = mixCopy (1 - u₀) ωz` gives
  `γ p * D = 2 * (ωz - ωs)` for `D = r s' p * (ωz - 2) - r z' p * (ωs - 2)`
  (`scale_mul_det_eq`), so that `γ p = 2 * (ωz - ωs) / D` when `D ≠ 0`.

By the same identity, when `γ p ≠ 0` the condition `D ≠ 0` holds exactly when `ωs ≠ ωz`
(`det_ne_zero_iff`). The statement of Theorem 1 in the source's Methods assumes only `D ≠ 0`;
its statement in Supplementary Method 3 assumes `ωs ≠ ωz` as well.

## Main results

* `fractionalCopyNumber_eq_of_readDepthRatio`: let `f s p = γ p * r s p` for every segment and
  sample. The B-allele frequency splits `f` into `f^A = (1 - β) * f` and `f^B = β * f`. A segment
  `s'` of total copy number `2` in every clone gives `γ p = 2 / r s' p` and
  `f s p = 2 * r s p / r s' p` in every sample. Two segments `s'`, `z'` of total copy numbers
  `ωs`, `ωz` in every tumour clone give, in every sample where `D ≠ 0`,
  `γ p = 2 * (ωz - ωs) / D` and `f s p = 2 * (ωz - ωs) * r s p / D`.

## References

* S. Zaccaria and B. J. Raphael, *Accurate quantification of copy-number aberrations and
  whole-genome duplications in multi-sample tumor sequencing data*, Nature Communications 11
  (2020), 4301, Methods (HATCHet algorithm; inference of allele-specific fractional copy
  numbers), Theorem 1, and Supplementary Methods 1 and 3.
  https://doi.org/10.1038/s41467-020-17967-y
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.FractionalCopyNumber

open Convexity MathlibExt.Biology.CancerGenomics.Absolute

/-- **Allele-specific copy-number mixture of clones in tumour samples.** For segments `s : S`,
clones `i : ι` and samples `p : P`: clone `i` carries `a s i` copies of allele A and `b s i`
copies of allele B of segment `s`; the clone `normal` has `a s normal = b s normal = 1` at every
segment; and the proportions of the clones in sample `p` are the weights `(u p).weights i` of a
point `u p` of the standard simplex on `ι`, which are nonnegative and sum to `1`.

Source: S. Zaccaria and B. J. Raphael, Nature Communications 11 (2020) 4301, Methods, section
"HATCHet algorithm", for `m` segments, `n` clones, of which clone 1 is the normal one, and `k`
samples; indexing by arbitrary types is original to this formalization. -/
structure CopyNumberMixture (S ι P : Type*) where
  /-- The number of copies of allele A of segment `s` in clone `i`. -/
  a : Matrix S ι ℕ
  /-- The number of copies of allele B of segment `s` in clone `i`. -/
  b : Matrix S ι ℕ
  /-- The normal clone. -/
  normal : ι
  /-- The normal clone has one copy of allele A of every segment. -/
  a_normal : ∀ s, a s normal = 1
  /-- The normal clone has one copy of allele B of every segment. -/
  b_normal : ∀ s, b s normal = 1
  /-- The clone proportions in sample `p`. -/
  u : P → StdSimplex ℝ ι

namespace CopyNumberMixture

variable {S ι P : Type*} [Fintype ι] (X : CopyNumberMixture S ι P)

/-- **Fractional copy number of a copy-number mixture.** The fractional copy number of segment
`s` in sample `p` is `∑ i, (a s i + b s i) * (u p).weights i`: the total copy number
`a s i + b s i` of `s` in clone `i`, times the proportion `(u p).weights i` of clone `i` in
sample `p`, summed over the clones.

Source: S. Zaccaria and B. J. Raphael (2020), Methods, section "HATCHet algorithm", and
Supplementary Method 1, Supplementary Equation 5. -/
def fractionalCopyNumber (s : S) (p : P) : ℝ :=
  ∑ i, ((X.a s i + X.b s i : ℕ) : ℝ) * (X.u p).weights i

/-- **A-allele fractional copy number of a copy-number mixture.** The A-allele fractional copy
number of segment `s` in sample `p` is `∑ i, a s i * (u p).weights i`: the number `a s i` of
copies of allele A of `s` in clone `i`, times the proportion `(u p).weights i` of clone `i` in
sample `p`, summed over the clones.

Source: S. Zaccaria and B. J. Raphael (2020), Methods, section "HATCHet algorithm". -/
def fractionalCopyNumberA (s : S) (p : P) : ℝ :=
  ∑ i, (X.a s i : ℝ) * (X.u p).weights i

/-- **B-allele fractional copy number of a copy-number mixture.** The B-allele fractional copy
number of segment `s` in sample `p` is `∑ i, b s i * (u p).weights i`: the number `b s i` of
copies of allele B of `s` in clone `i`, times the proportion `(u p).weights i` of clone `i` in
sample `p`, summed over the clones.

Source: S. Zaccaria and B. J. Raphael (2020), Methods, section "HATCHet algorithm", and
Supplementary Method 1, Supplementary Equation 11. -/
def fractionalCopyNumberB (s : S) (p : P) : ℝ :=
  ∑ i, (X.b s i : ℝ) * (X.u p).weights i

/-- **B-allele frequency of a copy-number mixture.** The B-allele frequency of segment `s` in
sample `p` is `fractionalCopyNumberB s p / fractionalCopyNumber s p`, which is `0` when
`fractionalCopyNumber s p = 0`, as Lean's `x / 0 = 0`.

Source: S. Zaccaria and B. J. Raphael (2020), Supplementary Method 1, Supplementary Equation 13,
where the B-allele frequency of the read counts equals this ratio under the source's read-count
model; the value `0` at a zero fractional copy number is original to this formalization. -/
def bAlleleFrequency (s : S) (p : P) : ℝ :=
  X.fractionalCopyNumberB s p / X.fractionalCopyNumber s p

-- The fractional copy number is the sum of the two allele-specific ones, as the source defines it.
theorem fractionalCopyNumber_eq_add (s : S) (p : P) :
    X.fractionalCopyNumber s p = X.fractionalCopyNumberA s p + X.fractionalCopyNumberB s p := by
  simp only [fractionalCopyNumber, fractionalCopyNumberA, fractionalCopyNumberB, Nat.cast_add,
    add_mul, Finset.sum_add_distrib]

-- Copy numbers and clone proportions are nonnegative, so are the allele-specific fractional copy
-- numbers.
theorem fractionalCopyNumberA_nonneg (s : S) (p : P) : 0 ≤ X.fractionalCopyNumberA s p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (StdSimplex.weights_nonneg _)

theorem fractionalCopyNumberB_nonneg (s : S) (p : P) : 0 ≤ X.fractionalCopyNumberB s p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (StdSimplex.weights_nonneg _)

-- `f^B = β * f`; when `f = 0`, the nonnegative `f^A` and `f^B` are both `0`.
theorem fractionalCopyNumberB_eq_mul (s : S) (p : P) :
    X.fractionalCopyNumberB s p = X.bAlleleFrequency s p * X.fractionalCopyNumber s p := by
  rcases eq_or_ne (X.fractionalCopyNumber s p) 0 with h | h
  · have hA := X.fractionalCopyNumberA_nonneg s p
    have hB := X.fractionalCopyNumberB_nonneg s p
    have hf := X.fractionalCopyNumber_eq_add s p
    rw [h, mul_zero]
    linarith
  · rw [bAlleleFrequency, div_mul_cancel₀ _ h]

-- `f^A = (1 - β) * f`.
theorem fractionalCopyNumberA_eq_mul (s : S) (p : P) :
    X.fractionalCopyNumberA s p = (1 - X.bAlleleFrequency s p) * X.fractionalCopyNumber s p := by
  linear_combination -X.fractionalCopyNumber_eq_add s p - X.fractionalCopyNumberB_eq_mul s p

/- In a sample where the normal clone has proportion `u₀`, a segment of total copy number `ω` in
every tumour clone has fractional copy number `mixCopy (1 - u₀) ω`, ABSOLUTE's mixture copy
number at purity `1 - u₀`. -/
theorem fractionalCopyNumber_eq_mixCopy {s : S} {ω : ℕ}
    (hs : ∀ i ≠ X.normal, X.a s i + X.b s i = ω) (p : P) :
    X.fractionalCopyNumber s p = mixCopy (1 - (X.u p).weights X.normal) ω := by
  classical
  set w := (X.u p).weights
  have htot : w X.normal + ∑ i ∈ Finset.univ.erase X.normal, w i = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    exact (X.u p).total_of_fintype
  have hrest : ∑ i ∈ Finset.univ.erase X.normal, ((X.a s i + X.b s i : ℕ) : ℝ) * w i =
      ω * ∑ i ∈ Finset.univ.erase X.normal, w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hs i (Finset.ne_of_mem_erase hi)]
  rw [fractionalCopyNumber, ← Finset.add_sum_erase _ _ (Finset.mem_univ X.normal), hrest,
    X.a_normal, X.b_normal, mixCopy]
  have hsum : ∑ i ∈ Finset.univ.erase X.normal, w i = 1 - w X.normal := by linarith
  rw [hsum]
  push_cast
  ring

/- For two segments `s'` and `z'` of total copy numbers `ωs` and `ωz` in every tumour clone, and
read-depth ratios `r` with `f s p = γ p * r s p`, the factor `γ p` times the determinant
`D = r s' p * (ωz - 2) - r z' p * (ωs - 2)` of the linear system
`γ p * r s' p + (ωs - 2) * u₀ = ωs`, `γ p * r z' p + (ωz - 2) * u₀ = ωz` in `γ p` and the
proportion `u₀` of the normal clone is `2 * (ωz - ωs)`. -/
theorem scale_mul_det_eq {r : S → P → ℝ} {γ : P → ℝ}
    (hr : ∀ s p, X.fractionalCopyNumber s p = γ p * r s p) {s' z' : S} {ωs ωz : ℕ}
    (hs : ∀ i ≠ X.normal, X.a s' i + X.b s' i = ωs)
    (hz : ∀ i ≠ X.normal, X.a z' i + X.b z' i = ωz) (p : P) :
    γ p * (r s' p * ((ωz : ℝ) - 2) - r z' p * ((ωs : ℝ) - 2)) = 2 * ((ωz : ℝ) - ωs) := by
  have h₁ := X.fractionalCopyNumber_eq_mixCopy hs p
  have h₂ := X.fractionalCopyNumber_eq_mixCopy hz p
  rw [hr, mixCopy] at h₁ h₂
  linear_combination ((ωz : ℝ) - 2) * h₁ - ((ωs : ℝ) - 2) * h₂

/- When `γ p ≠ 0`, the determinant of `scale_mul_det_eq` is nonzero exactly when `ωs ≠ ωz`. -/
theorem det_ne_zero_iff {r : S → P → ℝ} {γ : P → ℝ}
    (hr : ∀ s p, X.fractionalCopyNumber s p = γ p * r s p) {s' z' : S} {ωs ωz : ℕ}
    (hs : ∀ i ≠ X.normal, X.a s' i + X.b s' i = ωs)
    (hz : ∀ i ≠ X.normal, X.a z' i + X.b z' i = ωz) {p : P} (hγ : γ p ≠ 0) :
    r s' p * ((ωz : ℝ) - 2) ≠ r z' p * ((ωs : ℝ) - 2) ↔ ωs ≠ ωz := by
  have h := X.scale_mul_det_eq hr hs hz p
  rw [ne_eq, ne_eq, not_iff_not, ← sub_eq_zero]
  constructor
  · intro hD
    rw [hD, mul_zero] at h
    exact_mod_cast (by linarith : (ωs : ℝ) = ωz)
  · rintro rfl
    rw [sub_self, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hγ

/-- **Fractional copy numbers of a copy-number mixture from read-depth ratios.** Let `r` be
read-depth ratios proportional to the fractional copy numbers `f = fractionalCopyNumber` of the
mixture, with a factor `γ p` for each sample `p`: `f s p = γ p * r s p` for every segment `s` and
sample `p`. Write `f^A = fractionalCopyNumberA`, `f^B = fractionalCopyNumberB` and
`β = bAlleleFrequency`. Then the B-allele frequency splits `f`: `f^A s p = (1 - β s p) * f s p`
and `f^B s p = β s p * f s p` for every segment `s` and sample `p`. Moreover the read-depth
ratios fix `γ p` and every `f s p` together with either

1. a segment `s'` of total copy number `a s' i + b s' i = 2` in every clone `i`: then in every
   sample `p`, `γ p = 2 / r s' p` and `f s p = 2 * r s p / r s' p` for every segment `s`; or
2. two segments `s'` and `z'` of total copy numbers `ωs` and `ωz` in every tumour clone, that is
   in every clone other than the normal one: then in every sample `p` with
   `r s' p * (ωz - 2) ≠ r z' p * (ωs - 2)`, writing `D = r s' p * (ωz - 2) - r z' p * (ωs - 2)`
   (with `ωz - 2` and `ωs - 2` computed in `ℝ`), `γ p = 2 * (ωz - ωs) / D` and
   `f s p = 2 * (ωz - ωs) * r s p / D` for every segment `s`.

In both cases the expression for `γ p` involves only the read-depth ratios of sample `p` and the
data `s'`, or `s'`, `z'`, `ωs` and `ωz`: the same expression holds for every mixture that satisfies
the hypotheses, whatever its other copy numbers and its clone proportions.

Source: S. Zaccaria and B. J. Raphael, Nature Communications 11 (2020) 4301: Methods, Theorem 1
(the fractional copy numbers are determined in cases 1 and 2, the second under its condition in
all samples at once); Supplementary Method 3, Theorem 1 and its proof (the formulas for `γ p`,
the second case also assuming `ωs ≠ ωz`), and the paragraph after Corollary 2 (`f^B` from `β`
and `f`, and `f^A = f - f^B`); Supplementary Method 1, Supplementary Equation 8
(`f s p = γ p * r s p`). Case 2 for a single sample, the split where `f s p = 0`, and all of it
without a sign condition on `γ p`, are original to this formalization. -/
theorem fractionalCopyNumber_eq_of_readDepthRatio {r : S → P → ℝ} {γ : P → ℝ}
    (hr : ∀ s p, X.fractionalCopyNumber s p = γ p * r s p) :
    (∀ s p, X.fractionalCopyNumberA s p =
        (1 - X.bAlleleFrequency s p) * X.fractionalCopyNumber s p ∧
      X.fractionalCopyNumberB s p = X.bAlleleFrequency s p * X.fractionalCopyNumber s p) ∧
    (∀ s', (∀ i, X.a s' i + X.b s' i = 2) → ∀ p,
      γ p = 2 / r s' p ∧ ∀ s, X.fractionalCopyNumber s p = 2 * r s p / r s' p) ∧
    ∀ (s' z' : S) (ωs ωz : ℕ), (∀ i ≠ X.normal, X.a s' i + X.b s' i = ωs) →
      (∀ i ≠ X.normal, X.a z' i + X.b z' i = ωz) → ∀ p,
      r s' p * ((ωz : ℝ) - 2) ≠ r z' p * ((ωs : ℝ) - 2) →
      γ p = 2 * ((ωz : ℝ) - ωs) / (r s' p * ((ωz : ℝ) - 2) - r z' p * ((ωs : ℝ) - 2)) ∧
      ∀ s, X.fractionalCopyNumber s p =
        2 * ((ωz : ℝ) - ωs) * r s p / (r s' p * ((ωz : ℝ) - 2) - r z' p * ((ωs : ℝ) - 2)) := by
  refine ⟨fun s p => ⟨X.fractionalCopyNumberA_eq_mul s p, X.fractionalCopyNumberB_eq_mul s p⟩,
    fun s' hs' p => ?_, fun s' z' ωs ωz hs hz p hD => ?_⟩
  · -- A segment of total copy number `2` in every clone has fractional copy number `2`.
    have h₂ : γ p * r s' p = 2 := by
      rw [← hr, X.fractionalCopyNumber_eq_mixCopy (fun i _ => hs' i) p, mixCopy]
      push_cast
      ring
    have hne : r s' p ≠ 0 := by
      rintro h
      rw [h, mul_zero] at h₂
      norm_num at h₂
    refine ⟨(eq_div_iff hne).2 h₂, fun s => ?_⟩
    rw [hr, eq_div_iff hne]
    linear_combination r s p * h₂
  · have hD' : r s' p * ((ωz : ℝ) - 2) - r z' p * ((ωs : ℝ) - 2) ≠ 0 := sub_ne_zero.2 hD
    have h := X.scale_mul_det_eq hr hs hz p
    refine ⟨(eq_div_iff hD').2 h, fun s => ?_⟩
    rw [hr, eq_div_iff hD']
    linear_combination r s p * h

end CopyNumberMixture

end Domains.Biology.CancerGenomics.FractionalCopyNumber
