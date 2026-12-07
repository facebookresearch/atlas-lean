/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The k-mer size selection score for assembly graphs

To choose a k-mer size, a short-read assembler builds a de Bruijn assembly graph `G_k` for each
candidate `k` in a finite set `K` and keeps the graph of highest score
`score(G_k) = 1 / (c_k (d_k + 1) ^ 2)`, where `c_k ≥ 1` is the number of contigs of `G_k` and
`d_k` its number of dead ends, the contig ends with no outgoing connection. The score depends on a
graph only through these two counts. It is strictly decreasing in each of them, and one more dead
end, from `d` to `d + 1`, is offset only by reducing the contig count by the factor
`((d + 1) / (d + 2)) ^ 2`: a graph with `c` contigs and no dead ends scores higher than one with
`c'` contigs and one dead end exactly when `c' > c / 4`.

## Main definitions and results

* `graphScore`: the score `1 / (c (d + 1) ^ 2)` of a graph with `c` contigs and `d` dead ends.
* `graphScore_spec`: a nonempty finite set of candidates has a graph of highest score; the score
  is strictly decreasing in `c` and in `d`; the trade-off between one more dead end and the contig
  count, with the comparison against `c / 4` for no dead end against one.

## References

* R. R. Wick, L. M. Judd, C. L. Gorrie and K. E. Holt, "Unicycler: Resolving bacterial genome
  assemblies from short and long sequencing reads", *PLoS Computational Biology* 13(6) (2017),
  e1005595, Design and implementation, "Short-read assembly".
  https://doi.org/10.1371/journal.pcbi.1005595
-/

namespace Domains.Biology.ComputationalBiology.KmerSizeSelection

/-- **Graph score for k-mer size selection** (Wick et al. 2017, "Short-read assembly"). For each
candidate k-mer size `k` in a finite set `K` (in the source, ten values spanning 20–95% of the
read length, at most 127), a de Bruijn assembly graph `G_k` is built; with `c ≥ 1` its number of
contigs and `d ≥ 0` its number of dead ends, the contig ends with no outgoing connection, its
score is

`score(G_k) = 1 / (c (d + 1) ^ 2)`,

and the selected graph is `G_{k*}` for a `k* ∈ K` of highest score. The score depends on a graph
only through `c` and `d`, the arguments here. It is strictly decreasing in `c` for fixed `d` and in
`d` for fixed `c`, and one more dead end, from `d` to `d + 1`, is offset only by reducing the
contig count by the factor `((d + 1) / (d + 2)) ^ 2`; `graphScore_spec` proves these. At `c = 0`,
Lean's convention `x / 0 = 0` gives `0`. -/
@[expose] public noncomputable def graphScore (c d : ℕ) : ℝ := 1 / (c * (d + 1) ^ 2)

/-- **k-mer size selection score** (Wick et al. 2017, "Short-read assembly"). Let
`score(c, d) = 1 / (c (d + 1) ^ 2)` be the score of a de Bruijn assembly graph with `c ≥ 1`
contigs and `d ≥ 0` dead ends (`graphScore`). Then:

1. for every nonempty finite set `K` of candidate k-mer sizes, with graphs `G_k` of `c_k ≥ 1`
   contigs and `d_k` dead ends, some `k* ∈ K` maximizes `score(c_k, d_k)` over `K`, so a graph
   `G_{k*}` can be selected;
2. the score is strictly decreasing in `c ≥ 1` for fixed `d`, and in `d` for fixed `c ≥ 1`;
3. one more dead end, from `d` to `d + 1`, is offset only by reducing the contig count by the
   factor `((d + 1) / (d + 2)) ^ 2`: for `c, c' ≥ 1`, `score(c, d) ≤ score(c', d + 1)` if and only
   if `c' ≤ c ((d + 1) / (d + 2)) ^ 2`, with equality of the scores exactly when
   `c' = c ((d + 1) / (d + 2)) ^ 2`;
4. in particular, for `c, c' ≥ 1`, a graph with `c` contigs and no dead ends scores strictly
   higher than a graph with `c'` contigs and one dead end when `c' > c / 4`, the same when
   `c' = c / 4`, and strictly lower when `c' < c / 4`; for example `score(4, 0) = score(1, 1) =
   1 / 4`. -/
public theorem graphScore_spec :
    (∀ (K : Finset ℕ) (c d : ℕ → ℕ), (∀ k ∈ K, 1 ≤ c k) → K.Nonempty →
      ∃ k₀ ∈ K, ∀ k ∈ K, graphScore (c k) (d k) ≤ graphScore (c k₀) (d k₀)) ∧
      ((∀ c c' d : ℕ, 1 ≤ c → c < c' → graphScore c' d < graphScore c d) ∧
        ∀ c d d' : ℕ, 1 ≤ c → d < d' → graphScore c d' < graphScore c d) ∧
      (∀ c c' d : ℕ, 1 ≤ c → 1 ≤ c' →
        (graphScore c d ≤ graphScore c' (d + 1) ↔
          (c' : ℝ) ≤ c * ((d + 1) / (d + 2)) ^ 2) ∧
        (graphScore c' (d + 1) = graphScore c d ↔ (c' : ℝ) = c * ((d + 1) / (d + 2)) ^ 2)) ∧
      ((∀ c c' : ℕ, 1 ≤ c → 1 ≤ c' →
        ((c : ℝ) / 4 < c' → graphScore c' 1 < graphScore c 0) ∧
        ((c' : ℝ) = c / 4 → graphScore c' 1 = graphScore c 0) ∧
        ((c' : ℝ) < c / 4 → graphScore c 0 < graphScore c' 1)) ∧
        graphScore 4 0 = 1 / 4 ∧ graphScore 1 1 = 1 / 4) := by
  -- With `c ≥ 1`, the denominator `c (d + 1) ^ 2` is positive.
  have hden : ∀ c d : ℕ, 1 ≤ c → (0 : ℝ) < c * (d + 1) ^ 2 := fun c d hc ↦ by
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    positivity
  -- Item 3, as an inequality and an equality between `c' (d + 2) ^ 2` and `c (d + 1) ^ 2`.
  have hle : ∀ c c' d : ℕ, 1 ≤ c → 1 ≤ c' →
      (graphScore c d ≤ graphScore c' (d + 1) ↔ (c' : ℝ) ≤ c * ((d + 1) / (d + 2)) ^ 2) := by
    intro c c' d hc hc'
    have h := hden c' (d + 1) hc'
    push_cast at h
    rw [graphScore, graphScore, one_div_le_one_div (hden c d hc) (by push_cast; exact h), div_pow,
      mul_div_assoc', le_div_iff₀ (by positivity)]
    push_cast
    ring_nf
  have heq : ∀ c c' d : ℕ, 1 ≤ c → 1 ≤ c' →
      (graphScore c' (d + 1) = graphScore c d ↔ (c' : ℝ) = c * ((d + 1) / (d + 2)) ^ 2) := by
    intro c c' d hc hc'
    have h := hden c' (d + 1) hc'
    push_cast at h
    rw [graphScore, graphScore, one_div, one_div, inv_inj, div_pow, mul_div_assoc',
      eq_div_iff (by positivity)]
    push_cast
    constructor <;> intro h' <;> linarith
  refine ⟨fun K c d _ hK ↦ K.exists_max_image (fun k ↦ graphScore (c k) (d k)) hK,
    ⟨fun c c' d hc hcc' ↦ ?_, fun c d d' hc hdd' ↦ ?_⟩, fun c c' d hc hc' ↦
    ⟨hle c c' d hc hc', heq c c' d hc hc'⟩, ⟨fun c c' hc hc' ↦ ⟨fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ ?_⟩, by norm_num [graphScore], by norm_num [graphScore]⟩⟩
  · -- Item 2, in `c`.
    have : (c : ℝ) < c' := by exact_mod_cast hcc'
    refine one_div_lt_one_div_of_lt (hden c d hc) ?_
    gcongr
  · -- Item 2, in `d`.
    have : (d : ℝ) < d' := by exact_mod_cast hdd'
    refine one_div_lt_one_div_of_lt (hden c d hc) ?_
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    gcongr
  · -- Item 4: the factor is `(1 / 2) ^ 2 = 1 / 4` at `d = 0`.
    have := (hle c c' 0 hc hc').not
    rw [not_le, not_le] at this
    exact this.2 (by norm_num; linarith)
  · exact (heq c c' 0 hc hc').2 (by norm_num; linarith)
  · refine lt_of_le_of_ne ((hle c c' 0 hc hc').2 (by norm_num; linarith)) fun h' ↦ ?_
    have := (heq c c' 0 hc hc').1 h'.symm
    norm_num at this
    linarith

end Domains.Biology.ComputationalBiology.KmerSizeSelection
