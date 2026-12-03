/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability

/-!
# Moving-average chromosomal expression profile

Chung, Eum, Lee et al., *Single-cell RNA-seq enables comprehensive tumour and immune cell
profiling in primary breast cancer*, Nature Communications 8, 15081 (2017), Methods,
“Copy number inference from RNA-seq data” (DOI: 10.1038/ncomms15081; PMCID: PMC5424158).
They standardize expression against normal breast tissue on the same log₂(TPM + 1) scale,
sort genes by chromosome and start position, average over 150 genes, and center across genes.

The Methods do not specify the variance divisor, the treatment of zero variance, or how to
handle even widths, chromosome boundaries and ends. Here the variance divisor is the number
of reference samples. We drop zero-variance genes before assigning ranks. Within each annotated
chromosome, ranks begin at zero and start coordinates are nondecreasing; ties may go either way.
A window spans ranks, not base-pair distances. Only full windows on one chromosome contribute:
width 150 takes 74 genes before the reported gene and 75 after it. The final mean weights every
valid position equally, not every chromosome equally.
-/

@[expose] public section

namespace Domains.Biology.Omics.ChromosomalMovingAverage

open Finset MathlibExt.Probability.FiniteProbability
variable {ι G : Type*} [Fintype ι]

/-- For finite `ι` and `i : ι`, center `x i` by subtracting the uniform mean:
`recenter x i = x i − (∑ r, x r) / card ι`. -/
noncomputable def recenter (x : ι → ℝ) (i : ι) : ℝ := x i - univ.expect x

/-- For nonempty finite `ι`, the mean of the centered values is zero:
`(∑ i, recenter x i) / card ι = 0`. -/
theorem expect_recenter [Nonempty ι] (x : ι → ℝ) : univ.expect (recenter x) = 0 := by
  change (univ.expect fun i ↦ x i - univ.expect x) = 0
  rw [expect_sub_distrib, Fintype.expect_const, sub_self]

/-- For nonempty finite `ι` and any real `b`, subtracting the uniform mean (divisor `card ι`)
from `x i + b` gives `recenter x i` at every `i`. -/
theorem recenter_add_const [Nonempty ι] (x : ι → ℝ) (b : ℝ) :
    recenter (fun i ↦ x i + b) = recenter x := by
  funext i
  simp [recenter, expect_add_distrib]

/-- The genes `g` for which `0 < sampleVar (ref g)`: writing `N = card ι` for the size of the
finite reference panel and `μ = (∑ i, ref g i) / N`, this variance is `∑ᵢ (ref g i − μ)² / N`
(the sum is divided by `N`, not `N − 1`). -/
abbrev RetainedGene (ref : G → ι → ℝ) := {g : G // 0 < sampleVar (ref g)}

/-- For a retained gene `g`, its query-cell z-score is `(y g − μ) / √v`. Here `μ` is the mean
of `ref g` over the finite reference panel, and `v > 0` is its mean squared deviation from `μ`;
both means divide by `card ι`. The query `y` is on the same expression scale as the panel. -/
noncomputable def zScore (ref : G → ι → ℝ) (y : G → ℝ) (g : RetainedGene ref) : ℝ :=
  (y g - sampleMean (ref g)) / √(sampleVar (ref g))

/-- For a retained gene in a finite panel, using its own reference observations as queries gives
`standardize (ref g)`: at `i` the value is `(ref g i − μ) / √v`, where `μ` and `v > 0` are
the reference mean and population variance, both with divisor `card ι`. -/
theorem zScore_reference_eq_standardize (ref : G → ι → ℝ) (g : RetainedGene ref) :
    (fun i ↦ zScore ref (fun k ↦ ref k i) g) = standardize (ref g) := rfl

/-- For a retained gene (`sampleVar (ref g) > 0`), the average of its reference z-scores is
zero: `(∑ i, standardize (ref g) i) / card ι = 0`. -/
theorem expect_zScore (ref : G → ι → ℝ) (g : RetainedGene ref) :
    (univ.expect fun i ↦ zScore ref (fun k ↦ ref k i) g) = 0 := by
  rw [zScore_reference_eq_standardize, Fintype.expect_eq_sum_div_card, ← sampleMean_eq_sum_div,
    sampleMean_standardize]

/-- For a retained gene (`sampleVar (ref g) > 0`), its reference z-scores have variance one:
`sampleVar (standardize (ref g)) = 1`, with divisor `card ι` in both variances. -/
theorem sampleVar_zScore (ref : G → ι → ℝ) (g : RetainedGene ref) :
    sampleVar (fun i ↦ zScore ref (fun k ↦ ref k i) g) = 1 :=
  sampleVar_standardize g.property.ne'

/-- On a nonempty finite panel, `sampleVar (a * x + b) = a² * sampleVar x` for real `a, b`;
both variances divide by `card ι`. -/
private theorem sampleVar_affine [Nonempty ι] (x : ι → ℝ) (a b : ℝ) :
    sampleVar (fun i ↦ a * x i + b) = a ^ 2 * sampleVar x := by
  simpa only [sampleVar_eq_variance] using variance_affine (sum_inv_card_eq_one (ι := ι)) x a b

/-- On a nonempty finite panel, let `a k > 0` for every gene `k` and let `b k` be any offset.
Applying `u ↦ a k * u + b k` to both panel and query preserves each retained gene's positive
variance and z-score: the variance (divisor `card ι`) scales by `(a k)²`, so both numerator and
denominator of `(y k − μ) / √v` scale by `a k`. -/
theorem zScore_affine [Nonempty ι] (ref : G → ι → ℝ) (y a b : G → ℝ)
    (ha : ∀ k, 0 < a k) (g : RetainedGene ref) :
    zScore (fun k i ↦ a k * ref k i + b k) (fun k ↦ a k * y k + b k)
      ⟨g, by rw [sampleVar_affine]; exact mul_pos (sq_pos_of_pos (ha g)) g.property⟩ =
      zScore ref y g := by
  have hm := sampleMean_affine (ref g) (b g) (a g)
  simp only [add_comm (b g)] at hm
  simp only [zScore, hm, sampleVar_affine, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha g).le,
    add_sub_add_right_eq_sub, ← mul_sub]
  exact mul_div_mul_left _ _ (ha g).ne'

/-- The left radius is `h = ⌊(w − 1)/2⌋`, using natural subtraction (`h = 0` if `w = 0`).
For positive `w`, a full window has `h` ranks before its center and `w − 1 − h` after it. -/
def leftRadius (w : ℕ) : ℕ := (w - 1) / 2

/-- For every natural `k`, width `w = 2k + 1` gives left radius `h = ⌊(w − 1)/2⌋ = k`
and right radius `w − 1 − h = k`. -/
theorem radii_odd (k : ℕ) : leftRadius (2 * k + 1) = k ∧
    (2 * k + 1) - 1 - leftRadius (2 * k + 1) = k := by
  unfold leftRadius
  omega

/-- For every natural `k`, width `w = 2k + 2` gives left radius `h = ⌊(w − 1)/2⌋ = k`
and right radius `w − 1 − h = k + 1`: the extra rank is on the right. -/
theorem radii_even (k : ℕ) : leftRadius (2 * k + 2) = k ∧
    (2 * k + 2) - 1 - leftRadius (2 * k + 2) = k + 1 := by
  unfold leftRadius
  omega

/-- With `h = ⌊(w − 1)/2⌋`, rank `t` on a chromosome of length `n` has a full window exactly
when `0 < w`, `h ≤ t`, and `t − h + w ≤ n`. It covers `[t − h, t − h + w)` in zero-based ranks:
the first endpoint is included, the second excluded; neither end is truncated. -/
abbrev FullWindow (n w t : ℕ) : Prop :=
  0 < w ∧ leftRadius w ≤ t ∧ t - leftRadius w + w ≤ n

/-- Offset `0 ≤ j < w` has chromosome rank `t − h + j`, with `h = ⌊(w − 1)/2⌋`. The full-window
hypotheses `0 < w`, `h ≤ t` and `t − h + w ≤ n` put this rank in `[0, n)`. -/
def windowIndex {n w t : ℕ} (h : FullWindow n w t) (j : Fin w) : Fin n :=
  ⟨t - leftRadius w + j, by have := h.2.2; omega⟩

/-- The raw average is `(∑_{0 ≤ j < w} z(t − h + j)) / w`, where `h = ⌊(w − 1)/2⌋`.
It uses ranks on one chromosome of length `n` and requires `0 < w`, `h ≤ t`, `t − h + w ≤ n`;
the last included rank is `t − h + w − 1`. -/
noncomputable def movingAverage {n w t : ℕ} (z : Fin n → ℝ) (h : FullWindow n w t) : ℝ :=
  univ.expect fun j ↦ z (windowIndex h j)

/-- Set `h = ⌊(w − 1)/2⌋`. If `0 < w`, `h ≤ t` and `t − h + w ≤ n`, `movingAverage z` at `t`
equals `(∑_{j < w} z(t − h + j)) / w`, with natural offsets starting at zero. -/
theorem movingAverage_eq_sum_div {n w t : ℕ} (z : Fin n → ℝ) (h : FullWindow n w t) :
    movingAverage z h = (∑ j : Fin w, z (windowIndex h j)) / w := by
  simp [movingAverage, expect_eq_sum_div_card]

variable {n w t : ℕ}

/-- On a full window `[t − h, t − h + w)` of `w > 0` ranks within `[0, n)`, where
`h = ⌊(w − 1)/2⌋ ≤ t`, the window mean `A` (divisor `w`) satisfies
`A(a x + b y) = a A(x) + b A(y)` for all real `a, b` and rank profiles `x, y`. -/
theorem movingAverage_linear (x y : Fin n → ℝ) (a b : ℝ) (h : FullWindow n w t) :
    movingAverage (fun i ↦ a * x i + b * y i) h =
      a * movingAverage x h + b * movingAverage y h := by
  simp only [movingAverage, expect_add_distrib, ← mul_expect]

/-- Adding the same real `b` at every rank gives `A(z + b) = A(z) + b` for the mean `A`
(divisor `w`) on `[t − h, t − h + w)`, if `w > 0`, `h = ⌊(w − 1)/2⌋ ≤ t` and `t − h + w ≤ n`. -/
theorem movingAverage_add_const (z : Fin n → ℝ) (b : ℝ) (h : FullWindow n w t) :
    movingAverage (fun i ↦ z i + b) h = movingAverage z h + b := by
  let : Nonempty (Fin w) := ⟨⟨0, h.1⟩⟩
  simp [movingAverage, expect_add_distrib]

/-- Let `s = t − h`, `h = ⌊(w − 1)/2⌋ ≤ t`, `0 < w` and `s + w ≤ n`. If every `z(s + j)`
for `0 ≤ j < w` lies in the closed interval `[lo, hi]`, then so does `(∑_{j < w} z(s + j)) / w`. -/
theorem movingAverage_mem_Icc (z : Fin n → ℝ) (h : FullWindow n w t) {lo hi : ℝ}
    (hz : ∀ j, z (windowIndex h j) ∈ Set.Icc lo hi) : movingAverage z h ∈ Set.Icc lo hi := by
  let : Nonempty (Fin w) := ⟨⟨0, h.1⟩⟩
  exact ⟨le_expect univ_nonempty fun j _ ↦ (hz j).1, expect_le univ_nonempty fun j _ ↦ (hz j).2⟩

/-- Let `s = t − h`, `h = ⌊(w − 1)/2⌋ ≤ t`, `0 < w` and `s + w ≤ n`. On ranks `s ≤ i < s + w`,
the minimum and maximum of `z i` bound `(∑_{j < w} z(s + j)) / w`, inclusively. -/
theorem movingAverage_mem_windowBounds (z : Fin n → ℝ) (h : FullWindow n w t) :
    let f := fun j ↦ z (windowIndex h j)
    let hs : (univ : Finset (Fin w)).Nonempty := ⟨⟨0, h.1⟩, mem_univ _⟩
    movingAverage z h ∈ Set.Icc (univ.inf' hs f) (univ.sup' hs f) :=
  movingAverage_mem_Icc z h fun j ↦
    ⟨inf'_le _ (mem_univ j), le_sup' (fun k ↦ z (windowIndex h k)) (mem_univ j)⟩

/-- Put `s = t − h` with `h = ⌊(w − 1)/2⌋`. If the windows at `t` and `t + 1` are both full
(`0 < w`, `h ≤ t`, `s + w + 1 ≤ n`), their means satisfy
`A(t + 1) − A(t) = (z(s + w) − z(s)) / w`: rank `s` leaves and rank `s + w` enters. -/
theorem movingAverage_slide (z : Fin n → ℝ) (h : FullWindow n w t)
    (h' : FullWindow n w (t + 1)) :
    movingAverage z h' - movingAverage z h =
      (z (windowIndex h' ⟨w - 1, by have := h.1; omega⟩) - z (windowIndex h ⟨0, h.1⟩)) / w := by
  obtain _ | k := w
  · exact False.elim (Nat.lt_irrefl 0 h.1)
  simp only [movingAverage_eq_sum_div, ← sub_div]
  congr 1
  rw [Fin.sum_univ_castSucc (fun j ↦ z (windowIndex h' j)),
    Fin.sum_univ_succ (fun j ↦ z (windowIndex h j))]
  have hidx (j : Fin k) : windowIndex h' j.castSucc = windowIndex h j.succ := by
    apply Fin.ext
    change t + 1 - leftRadius (k + 1) + j.val = t - leftRadius (k + 1) + (j.val + 1)
    have := h.2.1
    omega
  simp only [hidx]
  change _ + z (windowIndex h' (Fin.last k)) - (_ + _) =
    z (windowIndex h' (Fin.last k)) - z (windowIndex h 0)
  ring

/-- For `s = t − h`, `h = ⌊(w − 1)/2⌋ ≤ t`, `0 < w` and `s + w ≤ n`, the same window bounds
its mean by its root mean square: `|(∑_{j < w} z(s + j)) / w| ≤ √((∑_{j < w} z(s + j)²) / w)`. -/
theorem abs_movingAverage_le_rms (z : Fin n → ℝ) (h : FullWindow n w t) :
    |movingAverage z h| ≤ √(movingAverage (fun i ↦ z i ^ 2) h) := by
  let : Nonempty (Fin w) := ⟨⟨0, h.1⟩⟩
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  simpa [movingAverage] using
    univ.expect_mul_sq_le_sq_mul_sq (fun j ↦ z (windowIndex h j)) (fun _ ↦ (1 : ℝ))

/-- For `s = t − h`, `h = ⌊(w − 1)/2⌋ ≤ t`, `0 < w` and `s + w ≤ n`, adding `a` on a finite
set of ranks `S` changes the window mean by `(k / w) * a`, where `k` counts exactly the offsets
`0 ≤ j < w` with `s + j ∈ S`. -/
theorem movingAverage_segment (z : Fin n → ℝ) (h : FullWindow n w t)
    (segment : Finset (Fin n)) (a : ℝ) :
    movingAverage (fun i ↦ z i + if i ∈ segment then a else 0) h = movingAverage z h +
      ((univ.filter fun j ↦ windowIndex h j ∈ segment).card : ℝ) / w * a := by
  simp only [movingAverage, expect_add_distrib]
  congr 1
  rw [expect_eq_sum_div_card, ← sum_filter]
  simp [div_mul_eq_mul_div]

/-- At any sample `i` of a finite panel, `A(zᵢ) − meanᵣ A(zᵣ) = A(zᵢ − meanᵣ zᵣ)`.
The sample means divide by `card ι`; `A` averages the `w` ranks `[t − h, t − h + w)` with
`0 < w`, `h = ⌊(w − 1)/2⌋ ≤ t` and `t − h + w ≤ n`. -/
theorem recenter_movingAverage (z : ι → Fin n → ℝ) (h : FullWindow n w t) (i : ι) :
    recenter (fun r ↦ movingAverage (z r) h) i =
      movingAverage (fun g ↦ recenter (fun r ↦ z r g) i) h := by
  simp only [recenter, movingAverage, expect_sub_distrib]
  rw [expect_comm (univ : Finset ι) (univ : Finset (Fin w))]

/-- Let `s = t − h`, `h = ⌊(w − 1)/2⌋ ≤ t`, `0 < w` and `s + w ≤ n`. In a finite panel, assume
that each gene at ranks `[s, s + w)` has variance `1` and each distinct pair has covariance `0`,
using uniform weights `1 / card ι`. Then the population variance (divisor `card ι`) of the
per-sample window mean `(∑_{j < w} zᵣ(s + j)) / w` is `1 / w`. -/
theorem sampleVar_movingAverage (z : ι → Fin n → ℝ) (h : FullWindow n w t)
    (hunit : ∀ j, sampleVar (fun r ↦ z r (windowIndex h j)) = 1)
    (huncorr : ∀ j k, j ≠ k → covariance (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)
      (fun r ↦ z r (windowIndex h j)) (fun r ↦ z r (windowIndex h k)) = 0) :
    sampleVar (fun r ↦ movingAverage (z r) h) = 1 / w := by
  let p := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹
  let X := fun (j : Fin w) (r : ι) ↦ z r (windowIndex h j)
  have raw (r : ι) : movingAverage (z r) h = ∑ j, (w : ℝ)⁻¹ * X j r := by
    rw [movingAverage_eq_sum_div, div_eq_inv_mul, Finset.mul_sum]
  have cov (j k : Fin w) : covariance p (X j) (X k) = if j = k then 1 else 0 := by
    split_ifs with hjk
    · subst k
      exact (covariance_self p (X j)).trans ((sampleVar_eq_variance (X j)).symm.trans (hunit j))
    · exact huncorr j k hjk
  rw [sampleVar_eq_variance, ← covariance_self, show (fun r ↦ movingAverage (z r) h) = _
    from funext raw, covariance_sum_mul_sum]
  simp only [show (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) = p from rfl, cov]
  have hw : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  simp [mul_ite, hw]

variable {C : Type*}

/-- A genomic order for a finite reference panel enumerates exactly the genes with positive
variance (divisor `card ι`). Rank `i` with `0 ≤ i < length c` must name a gene annotated with
chromosome `c`; if `i ≤ j` on that chromosome, its start must be at most the start at `j`.
The enumeration may break ties in either order. -/
structure GenomicOrder (ref : G → ι → ℝ) (length : C → ℕ) where
  /-- `chrom g` is the annotated chromosome of gene `g`. -/
  chrom : G → C
  /-- `start g` is the annotated natural-number start coordinate of `g`, not its window rank. -/
  start : G → ℕ
  /-- `order (c, i)` enumerates the retained genes bijectively for `0 ≤ i < length c`. -/
  order : ((c : C) × Fin (length c)) ≃ RetainedGene ref
  /-- For every chromosome `c` and rank `i < length c`, `chrom (order (c, i)) = c`. -/
  chrom_order : ∀ c i, chrom (order ⟨c, i⟩).val = c
  /-- For ranks `i ≤ j` on chromosome `c`, `start (order (c, i)) ≤ start (order (c, j))`. -/
  start_mono : ∀ c, Monotone fun i ↦ start (order ⟨c, i⟩).val

/-- The valid positions are pairs `(c, t)` with `0 ≤ t < length c`. For `h = ⌊(w − 1)/2⌋`,
they require `0 < w`, `h ≤ t` and `t − h + w ≤ length c`: all `w` ranks in `[t − h, t − h + w)`
belong to the same chromosome `c`. -/
abbrev ProfilePosition (length : C → ℕ) (w : ℕ) :=
  (c : C) × {t : Fin (length c) // FullWindow (length c) w t.val}

/-- For finitely many chromosomes and a valid position `p`, return `A(p) − (∑ q, A(q)) / N`,
where `q` ranges over all `N` valid positions, not just those on `p`'s chromosome. At `(c, t)`,
`A` averages `w > 0` values on ranks `[t − h, t − h + w)` of `c`, with `h = ⌊(w − 1)/2⌋ ≤ t`
and `t − h + w ≤ length c`. -/
noncomputable def centeredProfile [Fintype C] {length : C → ℕ}
    (z : (c : C) → Fin (length c) → ℝ) (p : ProfilePosition length w) : ℝ :=
  recenter (fun q : ProfilePosition length w ↦ movingAverage (z q.1) q.2.property) p

/-- With finite chromosomes, let `P` be the nonempty set of valid positions: `(c,t)` with `w > 0`,
`h = ⌊(w − 1)/2⌋ ≤ t` and `t − h + w ≤ length c`. If `A(p)` is the mean of the `w` values in
`[t − h, t − h + w)`, then the mean over `P` of `A(p) − (∑ q ∈ P, A(q)) / |P|` is zero. -/
theorem expect_centeredProfile [Fintype C] {length : C → ℕ} [Nonempty (ProfilePosition length w)]
    (z : (c : C) → Fin (length c) → ℝ) :
    univ.expect (centeredProfile (w := w) z) = 0 := expect_recenter _

/-- For finite chromosomes, real `b` and any valid `(c,t)`, adding `b` at every rank leaves the
centered profile unchanged. Each window `[t − h, t − h + w)` has `w > 0`, `h = ⌊(w − 1)/2⌋ ≤ t`
and `t − h + w ≤ length c`. Both its width-`w` mean and the mean over all valid positions
(divisor their count) increase by `b`, so their difference is unchanged. -/
theorem centeredProfile_add_const [Fintype C] {length : C → ℕ}
    (z : (c : C) → Fin (length c) → ℝ) (b : ℝ) (p : ProfilePosition length w) :
    centeredProfile (fun c i ↦ z c i + b) p = centeredProfile z p := by
  let : Nonempty (ProfilePosition length w) := ⟨p⟩
  simp only [centeredProfile, movingAverage_add_const, recenter_add_const]

/-- For one cell on finitely many chromosomes, return `A(p) − (∑ q, A(q)) / N` at a valid
position `p`, averaging over all `N` valid positions of the cell. For gene `g`, let `μ` and `v`
be its reference mean and variance (both with divisor `card ι`); exclude `v = 0`. The genomic
order lists the retained genes once, on their annotated chromosomes by nondecreasing start.
At `(c, t)`, `A` is the sum of the z-scores `(y g − μ) / √v` over ranks `[t − h, t − h + w)`
on `c`, divided by `w`, with `0 < w`, `h = ⌊(w − 1)/2⌋ ≤ t` and `t − h + w ≤ length c`. -/
noncomputable def chromosomalExpressionProfile [Fintype C] (ref : G → ι → ℝ) (y : G → ℝ)
    {length : C → ℕ} (genome : GenomicOrder ref length) (p : ProfilePosition length w) : ℝ :=
  centeredProfile (fun c i ↦ zScore ref y (genome.order ⟨c, i⟩)) p

end Domains.Biology.Omics.ChromosomalMovingAverage
