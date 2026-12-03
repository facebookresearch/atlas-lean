/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.FractionalCopyNumber
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for fractional copy numbers from read-depth ratios

Mixtures of two segments (`0`, `1`), two clones (`0` normal, `1` tumour) and two samples, in
which the normal clone has proportion `1/4` in sample `0` and `1/2` in sample `1`:

* without a whole-genome duplication, the tumour clone has states `(1, 1)` and `(2, 1)`, so
  segment `0` has total copy number `2` in every clone (case 1 of the theorem);
* after one, it has states `(2, 2)` and `(2, 1)`, of total copy numbers `4` and `3` (case 2).

The read-depth ratios use the factors `γ 0 = 2` and `γ 1 = 4`. -/

noncomputable section

namespace DomainsTest.Biology.CancerGenomics.FractionalCopyNumber

open Convexity Domains.Biology.CancerGenomics.FractionalCopyNumber
open Domains.Biology.CancerGenomics.FractionalCopyNumber.CopyNumberMixture

-- Two clones with proportions `x` (clone `0`) and `1 - x` (clone `1`).
private def twoCloneProportions (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![x, 1 - x] (fun i => by fin_cases i <;> simp [hx0, hx1])
    (by simp [Fin.sum_univ_two])

-- The normal clone has proportion `1/4` in sample `0` and `1/2` in sample `1`.
private def sampleProportions : Fin 2 → StdSimplex ℝ (Fin 2) :=
  ![twoCloneProportions (1 / 4) (by norm_num) (by norm_num),
    twoCloneProportions (1 / 2) (by norm_num) (by norm_num)]

-- The clone proportions of `sampleProportions`, indexed by sample then clone.
private theorem sampleProportions_weights (p i : Fin 2) :
    (sampleProportions p).weights i = ![![1 / 4, 3 / 4], ![1 / 2, 1 / 2]] p i := by
  fin_cases p <;> fin_cases i <;> norm_num [sampleProportions, twoCloneProportions]

-- No whole-genome duplication: the tumour clone has states `(1, 1)` and `(2, 1)`.
private def noWgdMixture : CopyNumberMixture (Fin 2) (Fin 2) (Fin 2) where
  a := !![1, 1; 1, 2]
  b := !![1, 1; 1, 1]
  normal := 0
  a_normal s := by fin_cases s <;> rfl
  b_normal s := by fin_cases s <;> rfl
  u := sampleProportions

-- After a whole-genome duplication: the tumour clone has states `(2, 2)` and `(2, 1)`.
private def wgdMixture : CopyNumberMixture (Fin 2) (Fin 2) (Fin 2) where
  a := !![1, 2; 1, 2]
  b := !![1, 2; 1, 1]
  normal := 0
  a_normal s := by fin_cases s <;> rfl
  b_normal s := by fin_cases s <;> rfl
  u := sampleProportions

-- The factors of the read-depth ratios in the two samples.
private def ratioFactor : Fin 2 → ℝ := ![2, 4]

-- Read-depth ratios `f s p / ratioFactor p` of `noWgdMixture`, indexed by segment then sample.
private def noWgdRatio : Fin 2 → Fin 2 → ℝ := ![![1, 1 / 2], ![11 / 8, 5 / 8]]

-- Read-depth ratios `f s p / ratioFactor p` of `wgdMixture`, indexed by segment then sample.
private def wgdRatio : Fin 2 → Fin 2 → ℝ := ![![7 / 4, 3 / 4], ![11 / 8, 5 / 8]]

-- `noWgdRatio` is proportional to the fractional copy numbers of `noWgdMixture`, with factors
-- `ratioFactor`.
private theorem noWgdRatio_spec (s p : Fin 2) :
    noWgdMixture.fractionalCopyNumber s p = ratioFactor p * noWgdRatio s p := by
  fin_cases s <;> fin_cases p <;>
    norm_num [fractionalCopyNumber, Fin.sum_univ_two, sampleProportions_weights, noWgdMixture,
      ratioFactor, noWgdRatio]

-- `wgdRatio` is proportional to the fractional copy numbers of `wgdMixture`, with factors
-- `ratioFactor`.
private theorem wgdRatio_spec (s p : Fin 2) :
    wgdMixture.fractionalCopyNumber s p = ratioFactor p * wgdRatio s p := by
  fin_cases s <;> fin_cases p <;>
    norm_num [fractionalCopyNumber, Fin.sum_univ_two, sampleProportions_weights, wgdMixture,
      ratioFactor, wgdRatio]

/-! ### The definitions on concrete values -/

/-- In sample `0`, segment `1` of the mixture without duplication has `f = 2/4 + 3 * 3/4 = 11/4`,
`f^A = 1/4 + 2 * 3/4 = 7/4`, `f^B = 1/4 + 3/4 = 1` and B-allele frequency `1 / (11/4) = 4/11`. -/
example : noWgdMixture.fractionalCopyNumber 1 0 = 11 / 4 ∧
    noWgdMixture.fractionalCopyNumberA 1 0 = 7 / 4 ∧
    noWgdMixture.fractionalCopyNumberB 1 0 = 1 ∧
    noWgdMixture.bAlleleFrequency 1 0 = 4 / 11 := by
  norm_num [bAlleleFrequency, fractionalCopyNumber, fractionalCopyNumberA, fractionalCopyNumberB,
    Fin.sum_univ_two, sampleProportions_weights, noWgdMixture]

/-- A homozygous deletion `(0, 0)` in a pure tumour sample has fractional copy number `0`, so its
B-allele frequency is `0 / 0 = 0`; the split `f^B = β * f`, `f^A = (1 - β) * f` still holds. -/
example :
    let X : CopyNumberMixture (Fin 1) (Fin 2) Unit :=
      { a := !![1, 0], b := !![1, 0], normal := 0, a_normal := fun s => by fin_cases s; rfl,
        b_normal := fun s => by fin_cases s; rfl,
        u := fun _ => twoCloneProportions 0 le_rfl zero_le_one }
    X.fractionalCopyNumber 0 () = 0 ∧ X.bAlleleFrequency 0 () = 0 ∧
      X.fractionalCopyNumberB 0 () = X.bAlleleFrequency 0 () * X.fractionalCopyNumber 0 () ∧
      X.fractionalCopyNumberA 0 () =
        (1 - X.bAlleleFrequency 0 ()) * X.fractionalCopyNumber 0 () := by
  intro X
  have hf : X.fractionalCopyNumber 0 () = 0 := by
    norm_num [X, fractionalCopyNumber, Fin.sum_univ_two, twoCloneProportions]
  refine ⟨hf, by rw [bAlleleFrequency, hf, div_zero], ?_⟩
  exact ((X.fractionalCopyNumber_eq_of_readDepthRatio (r := fun _ _ => 0) (γ := fun _ => 0)
    (fun s p => by rw [Subsingleton.elim s 0, hf, zero_mul])).1 0 ()).symm

/-! ### A diploid segment fixes the scale -/

/-- Segment `0` has total copy number `2` in both clones, so the read-depth ratios give
`γ 1 = 2 / r 0 1 = 4` and `f 1 1 = 2 * r 1 1 / r 0 1 = 2 * (5/8) / (1/2) = 5/2`, the value of
`2/2 + 3 * 1/2`. -/
example : ratioFactor 1 = 4 ∧ noWgdMixture.fractionalCopyNumber 1 1 = 5 / 2 := by
  obtain ⟨hγ, hf⟩ := (noWgdMixture.fractionalCopyNumber_eq_of_readDepthRatio
    noWgdRatio_spec).2.1 0 (by decide) 1
  rw [hγ, hf 1]
  norm_num [noWgdRatio]

/-! ### Two tumour-clonal segments fix the scale after a duplication -/

/-- Segments `0` and `1` have total copy numbers `ωs = 4` and `ωz = 3` in the tumour clone. In
sample `0` the determinant is `r 0 0 * (3 - 2) - r 1 0 * (4 - 2) = 7/4 - 11/4 = -1`, so
`γ 0 = 2 * (3 - 4) / (-1) = 2` and `f 0 0 = 2 * (3 - 4) * (7/4) / (-1) = 7/2`, the value of
`2/4 + 4 * 3/4`. -/
example : ratioFactor 0 = 2 ∧ wgdMixture.fractionalCopyNumber 0 0 = 7 / 2 := by
  obtain ⟨hγ, hf⟩ := (wgdMixture.fractionalCopyNumber_eq_of_readDepthRatio wgdRatio_spec).2.2
    0 1 4 3 (by decide) (by decide) 0 (by norm_num [wgdRatio])
  rw [hγ, hf 0]
  norm_num [wgdRatio]

/-- In sample `1` the factor times the determinant is
`4 * (r 0 1 * (3 - 2) - r 1 1 * (4 - 2)) = 4 * (3/4 - 5/4) = -2 = 2 * (3 - 4)`. -/
example : ratioFactor 1 * (wgdRatio 0 1 * ((3 : ℕ) - 2) - wgdRatio 1 1 * ((4 : ℕ) - 2)) =
    2 * ((3 : ℕ) - (4 : ℕ) : ℝ) :=
  wgdMixture.scale_mul_det_eq wgdRatio_spec (by decide) (by decide) 1

/-- With `γ 1 = 4 ≠ 0`, the determinant in sample `1` is nonzero for segments `0` and `1`, whose
total copy numbers `4` and `3` differ, and zero for segment `0` taken twice. -/
example : wgdRatio 0 1 * ((3 : ℕ) - 2) ≠ wgdRatio 1 1 * ((4 : ℕ) - 2 : ℝ) ∧
    ¬ wgdRatio 0 1 * ((4 : ℕ) - 2) ≠ wgdRatio 0 1 * ((4 : ℕ) - 2 : ℝ) := by
  refine ⟨(wgdMixture.det_ne_zero_iff wgdRatio_spec (by decide) (by decide)
    (by norm_num [ratioFactor])).2 (by decide), ?_⟩
  rw [wgdMixture.det_ne_zero_iff wgdRatio_spec (by decide) (by decide)
    (by norm_num [ratioFactor])]
  exact not_not.mpr rfl

/-! ### Read-depth ratios alone do not fix the scale -/

/-- A diploid tumour clone with `γ = 2` and a pure tetraploid tumour with `γ = 4` both have
read-depth ratio `1` at every segment, with fractional copy numbers `2` and `4`. Only the first
has a segment of total copy number `2` in every clone. -/
example :
    let X : CopyNumberMixture (Fin 2) (Fin 2) Unit :=
      { a := !![1, 1; 1, 1], b := !![1, 1; 1, 1], normal := 0,
        a_normal := fun s => by fin_cases s <;> rfl, b_normal := fun s => by fin_cases s <;> rfl,
        u := fun _ => twoCloneProportions (1 / 4) (by norm_num) (by norm_num) }
    let Y : CopyNumberMixture (Fin 2) (Fin 2) Unit :=
      { a := !![1, 2; 1, 2], b := !![1, 2; 1, 2], normal := 0,
        a_normal := fun s => by fin_cases s <;> rfl, b_normal := fun s => by fin_cases s <;> rfl,
        u := fun _ => twoCloneProportions 0 le_rfl zero_le_one }
    (∀ s p, X.fractionalCopyNumber s p = 2 * 1) ∧ (∀ s p, Y.fractionalCopyNumber s p = 4 * 1) ∧
      (∀ i, X.a 0 i + X.b 0 i = 2) ∧ ¬ ∀ i, Y.a 0 i + Y.b 0 i = 2 := by
  intro X Y
  refine ⟨fun s p => ?_, fun s p => ?_, by decide, by decide⟩ <;> fin_cases s <;>
    norm_num [X, Y, fractionalCopyNumber, Fin.sum_univ_two, twoCloneProportions]

/-! ### Uniqueness -/

/-- Two mixtures, with any clones and proportions, that share the read-depth ratios `r` and a
segment of total copy number `2` in every clone have the same fractional copy numbers. -/
example {S ι κ P : Type*} [Fintype ι] [Fintype κ] (X : CopyNumberMixture S ι P)
    (Y : CopyNumberMixture S κ P) {r : S → P → ℝ} {γ δ : P → ℝ}
    (hX : ∀ s p, X.fractionalCopyNumber s p = γ p * r s p)
    (hY : ∀ s p, Y.fractionalCopyNumber s p = δ p * r s p) {s' : S}
    (hXs : ∀ i, X.a s' i + X.b s' i = 2) (hYs : ∀ i, Y.a s' i + Y.b s' i = 2) :
    X.fractionalCopyNumber = Y.fractionalCopyNumber := by
  funext s p
  rw [((X.fractionalCopyNumber_eq_of_readDepthRatio hX).2.1 s' hXs p).2 s,
    ((Y.fractionalCopyNumber_eq_of_readDepthRatio hY).2.1 s' hYs p).2 s]

/-- Two mixtures that share the read-depth ratios `r` and two segments `s'`, `z'` of total copy
numbers `ωs`, `ωz` in every tumour clone, with `r s' p * (ωz - 2) ≠ r z' p * (ωs - 2)` in every
sample, have the same fractional copy numbers and the same factors. -/
example {S ι κ P : Type*} [Fintype ι] [Fintype κ] (X : CopyNumberMixture S ι P)
    (Y : CopyNumberMixture S κ P) {r : S → P → ℝ} {γ δ : P → ℝ}
    (hX : ∀ s p, X.fractionalCopyNumber s p = γ p * r s p)
    (hY : ∀ s p, Y.fractionalCopyNumber s p = δ p * r s p) {s' z' : S} {ωs ωz : ℕ}
    (hXs : ∀ i ≠ X.normal, X.a s' i + X.b s' i = ωs)
    (hXz : ∀ i ≠ X.normal, X.a z' i + X.b z' i = ωz)
    (hYs : ∀ i ≠ Y.normal, Y.a s' i + Y.b s' i = ωs)
    (hYz : ∀ i ≠ Y.normal, Y.a z' i + Y.b z' i = ωz)
    (hD : ∀ p, r s' p * ((ωz : ℝ) - 2) ≠ r z' p * ((ωs : ℝ) - 2)) :
    γ = δ ∧ X.fractionalCopyNumber = Y.fractionalCopyNumber := by
  have hX' := (X.fractionalCopyNumber_eq_of_readDepthRatio hX).2.2 s' z' ωs ωz hXs hXz
  have hY' := (Y.fractionalCopyNumber_eq_of_readDepthRatio hY).2.2 s' z' ωs ωz hYs hYz
  refine ⟨funext fun p => (hX' p (hD p)).1.trans (hY' p (hD p)).1.symm, funext fun s => ?_⟩
  funext p
  rw [(hX' p (hD p)).2 s, (hY' p (hD p)).2 s]

end DomainsTest.Biology.CancerGenomics.FractionalCopyNumber
