/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ClonalSubclonalPassengers

/-!
# Comparing clonal and subclonal passenger counts

Bozic, Gerold and Nowak study neutral, infinitely-many-alleles passenger mutations acquired
as a tumour expands from one cell. In their large-population model conditioned on survival,
`δ = d / b` is the death-to-birth rate ratio and `u` is the passenger probability per division.
The imported `IsFirstStepSolution` encodes their one-cell boundary equation, the birth–death
recursion at two or more cells, and decay at infinity. The imported
`expected_clonal_subclonal_passengers` gives the convergent series and their closed forms for
cell fractions in `(α, 1)` and at `{1}`, and the diploid allele-frequency law on `(f, 1/4)`.

At cell-fraction threshold `1/2`, the subclonal minus clonal count equals `u`, and for fixed
`u > 0` the two counts become close in *relative* terms as turnover approaches one. A single
interior allele-frequency
window already determines the same scaled mutation probability as the whole frequency curve.
These are consequences of the first-step equations, not estimates from tumour data.

Source: I. Bozic, J. M. Gerold and M. A. Nowak, “Quantifying clonal and subclonal passenger
mutations in cancer evolution”, PLoS Computational Biology 12 (2016), e1004731,
Results (5)–(7) and Methods (37)–(46).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.CancerGenomics.ClonalSubclonalPassengerMutations

open Domains.Biology.CancerGenomics.ClonalSubclonalPassengers
open Set Filter Topology

/-- Let $0 \le u \le 1$ be the passenger probability and $0 \le \delta < 1$ the
death-to-birth ratio. If $s$ and $c$ solve the passenger first-step equations for cell fractions
in $(1/2, 1)$ and at $\{1\}$, respectively, their one-founder counts satisfy
$c(1) = \delta \, s(1)$ and $s(1) - c(1) = u$. If $u \neq 0$, their ratio $c(1) / s(1)$ is
$\delta$. These identities are derived here from the expected counts of Bozic, Gerold and
Nowak (2016), Eqs. (5)–(6); the threshold is a cell fraction, not a diploid allele frequency. -/
theorem passengerCounts_at_half {u : Icc (0 : ℝ) 1} {δ : ℝ} (hδ : δ ∈ Ico 0 1)
    {s c : ℕ → ℝ} (hs : IsFirstStepSolution u δ (Ioo (1 / 2) 1) s)
    (hc : IsFirstStepSolution u δ {1} c) :
    c 1 = δ * s 1 ∧ s 1 - c 1 = u ∧ ((u : ℝ) ≠ 0 → c 1 / s 1 = δ) := by
  have h := expected_clonal_subclonal_passengers (b := 1) hδ.1 hδ.2 u
  simp only [div_one] at h
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hden := (sub_pos.mpr hδ.2).ne'
  have hs' : s 1 = (u : ℝ) / (1 - δ) := by
    rw [((h.2.1 _ hhalf).2.2 s hs).2]
    field_simp [hden]
    ring
  have hc' := (h.2.2.1.2.2 c hc).2
  rw [hs', hc']
  refine ⟨by ring, ?_, fun hu ↦ ?_⟩
  · field_simp [hden]
  · field_simp [hden, hu]

/-- Fix a passenger probability $0 < u \le 1$. Suppose that for each $0 \le \delta < 1$,
$s_\delta$ and $c_\delta$ solve the passenger first-step equations for cell fractions in
$(1/2, 1)$ and at $\{1\}$, respectively. As the death-to-birth ratio $\delta$ approaches one
from below, the one-founder ratio $c_\delta(1) / s_\delta(1)$ tends to one. This relative
limit is derived here from Bozic, Gerold and Nowak (2016), Eqs. (5)–(6); it does not assert
that the absolute difference tends to zero. -/
theorem tendsto_clonal_div_subclonal_at_half (u : Ioc (0 : ℝ) 1) {s c : ℝ → ℕ → ℝ}
    (hs : ∀ δ ∈ Ico (0 : ℝ) 1, IsFirstStepSolution u δ (Ioo (1 / 2) 1) (s δ))
    (hc : ∀ δ ∈ Ico (0 : ℝ) 1, IsFirstStepSolution u δ {1} (c δ)) :
    Tendsto (fun δ ↦ c δ 1 / s δ 1) (𝓝[<] 1) (𝓝 1) := by
  refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
  have hd : δ ∈ Ico 0 1 := ⟨hδ.1.le, hδ.2⟩
  exact ((passengerCounts_at_half (u := ⟨u, u.2.1.le, u.2.2⟩) hd (hs δ hd) (hc δ hd)).2.2
    u.2.1.ne').symm

/-- Let $0 \le u \le 1$, $0 \le \delta < 1$ and $0 < f < 1/4$. If $m$ solves the first-step
equations for passenger cell fractions $x$ with $f < x/2 < 1/4$, where $x/2$ is the allele
frequency of a heterozygous passenger in a copy-neutral diploid tumour, then
$2 m(1) / (1/f - 4)$ equals $u / (1 - \delta)$. This single-window recovery formula is derived
here by inverting the allele-frequency law of Bozic, Gerold and Nowak (2016), Eq. (7). -/
theorem alleleWindow_recovers_passengerRatio {u : Icc (0 : ℝ) 1} {δ f : ℝ}
    (hδ : δ ∈ Ico 0 1) (hf : f ∈ Ioo 0 (1 / 4)) {m : ℕ → ℝ}
    (hm : IsFirstStepSolution u δ {x | x / 2 ∈ Ioo f (1 / 4)} m) :
    2 * m 1 / (1 / f - 4) = (u : ℝ) / (1 - δ) := by
  have h := expected_clonal_subclonal_passengers (b := 1) hδ.1 hδ.2 u
  simp only [div_one] at h
  have hw : (1 / f - 4 : ℝ) ≠ 0 :=
    (sub_pos.mpr ((show (4 : ℝ) = 1 / (1 / 4) by norm_num).trans_lt
      (one_div_lt_one_div_of_lt hf.1 hf.2))).ne'
  rw [div_eq_iff hw, (h.2.2.2.1 f hf).2 m hm]
  norm_num
  field_simp [hf.1.ne', (sub_pos.mpr hδ.2).ne']

end Domains.Biology.CancerGenomics.ClonalSubclonalPassengerMutations
