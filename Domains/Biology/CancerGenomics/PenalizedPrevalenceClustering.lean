/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionPower
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Penalized pairwise-difference clustering of cellular prevalence

For a variant with $r$ supporting reads out of $n>0$, let $C$ be its clonal total copy number.
At purity $0<\rho\le1$, CliP uses the mixture copy number $D=\rho C+2(1-\rho)$, the
multiplicity $m=\max\{1,\operatorname{round}(rD/(n\rho))\}$, and the cellular prevalence
$\phi=\operatorname{sigmoid}(\omega)=1/(1+e^{-\omega})$. The binomial success parameter is
$\theta=\phi m/D$, not $\rho\phi m/D$: cellular prevalence is not cancer cell fraction.

CliP fits the logits using the fitted binomial variances. Equal fitted logits give equal
prevalences and conversely. Its pair penalty can be lasso, MCP or SCAD and need not be convex.
The source chooses the tuning parameter by an information criterion or a bootstrap likelihood-ratio
test, then merges clusters containing fewer than 1% of the variants into the nearest larger
cluster. Neither step is part of the objective. The fixed-weight quadratic fusion model, with
its weighted-mean and complete-fusion results, is a different optimization problem.

## Reference

S. C. Dentro, I. Leshchiner, K. Haase et al., “Characterizing genetic intra-tumor
heterogeneity across 2,658 human cancer genomes”, *Cell* 184(8) (2021), 2239–2254.e39,
<https://doi.org/10.1016/j.cell.2021.03.009>. STAR Methods, “CliP (Clonal structure
identification through Penalizing on pairwise difference)”, by K. Yu, H. Zhu and W. Wang.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering

open Finset Set MathlibExt.Biology.CancerGenomics.Absolute

noncomputable section

/-- Read data for one variant: $(n,r,C)\in\mathbb N^3$ with depth $n>0$, variant count
$r\le n$, and clonal total copy number $C$. No positive lower bound is imposed on $C$. -/
structure Variant where
  /-- Total read depth $n\in\mathbb N$ at the variant, with $n>0$. -/
  depth : ℕ
  /-- Variant-supporting read count $r\in\mathbb N$, with $0\le r\le n$ for total depth $n$. -/
  reads : ℕ
  /-- Clonal total copy number $C\in\mathbb N$ at the variant; $C=0$ is allowed. -/
  copies : ℕ
  /-- The total read depth satisfies $0<n$, so the empirical fraction $r/n$ is defined. -/
  depth_pos : 0 < depth
  /-- The variant-supporting read count does not exceed the total depth: $r\le n$. -/
  reads_le : reads ≤ depth

/-- For depth $n>0$, variant count $0\le r\le n$, copy number $C\in\mathbb N$ and real $\rho$,
the integer multiplicity is $m=\max\{1,\operatorname{round}((r/(n\rho))(\rho C+2(1-\rho)))\}$.
Rounding chooses the nearest integer, with half-integer ties rounded up. The intended purity
range is $0<\rho\le1$; the formula is total, with $m=1$ at $\rho=0$. -/
def multiplicity (ρ : ℝ) (v : Variant) : ℤ :=
  max 1 (round (v.reads / ((v.depth : ℝ) * ρ) * mixCopy ρ v.copies))

/-- For a variant of multiplicity $m$ (`multiplicity`) and clonal copy number $C$, real purity
parameter $\rho$ and logit $\omega$, the model variant allele fraction is
$\theta=\operatorname{sigmoid}(\omega)\,m/(\rho C+2(1-\rho))$, where
$\operatorname{sigmoid}(\omega)=1/(1+e^{-\omega})$. There is no extra factor of $\rho$ in the
numerator. Division by zero gives $0$; even for $0<\rho\le1$, the result can exceed $1$. -/
def expectedVAF (ρ : ℝ) (v : Variant) (ω : ℝ) : ℝ :=
  Real.sigmoid ω * (multiplicity ρ v : ℝ) / mixCopy ρ v.copies

/-- For $r$ variant reads out of $n>0$ with $0\le r\le n$, let $\theta$ be `expectedVAF` at
real parameters $\rho,\omega$. Given $0\le\theta\le1$, the binomial probability of observing $r$
is $\binom{n}{r}\theta^r(1-\theta)^{n-r}$. Both endpoints are allowed, with $0^0=1$. -/
def readLikelihood (ρ : ℝ) (v : Variant) (ω : ℝ) (_h : expectedVAF ρ v ω ∈ Set.Icc 0 1) : ℝ :=
  MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf v.depth (expectedVAF ρ v ω) v.reads

/-- For a variant with $n>0$ and $0\le r\le n$, if its fitted fraction $\theta$ (`expectedVAF`
at real $\rho,\omega$) lies in $[0,1]$, then its likelihood satisfies
$\binom{n}{r}\theta^r(1-\theta)^{n-r}\ge0$. -/
theorem readLikelihood_nonneg {ρ ω : ℝ} (v : Variant) (h : expectedVAF ρ v ω ∈ Set.Icc 0 1) :
    0 ≤ readLikelihood ρ v ω h :=
  MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf_nonneg h.1 h.2 v.reads

/-- For a variant with $n>0$ and $0\le r\le n$, if its fitted fraction $\theta$ (`expectedVAF`
at real $\rho,\omega$) satisfies $0<\theta<1$, then
$\binom{n}{r}\theta^r(1-\theta)^{n-r}>0$, including when $r=0$ or $r=n$. -/
theorem readLikelihood_pos {ρ ω : ℝ} (v : Variant) (h : expectedVAF ρ v ω ∈ Set.Ioo 0 1) :
    0 < readLikelihood ρ v ω ⟨h.1.le, h.2.le⟩ :=
  MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf_pos h.1 h.2 v.reads_le

/-- For $n>0$ reads of which $0\le r\le n$ support the variant, the profile loss before the
factor $1/2$ is $n(\theta-r/n)^2/(\theta(1-\theta))$. It is a statistical loss only for
$0<\theta<1$. The total real-valued formula gives $0$ at $\theta=0,1$ by division by zero,
and is strictly negative for $\theta<0$ or $\theta>1$ since $r/n\in[0,1]$. -/
def profileTerm (v : Variant) (θ : ℝ) : ℝ :=
  v.depth * (θ - v.reads / (v.depth : ℝ)) ^ 2 / (θ * (1 - θ))

/-- For $N$ variants with depths $n_i>0$ and counts $0\le r_i\le n_i$, write $\theta_i$ for
`expectedVAF` at real $\rho$ and logit $\omega_i$. For any penalty $p:\mathbb R\to\mathbb R$,

$$F(\omega)=\frac12\sum_i\frac{n_i(\theta_i-r_i/n_i)^2}{\theta_i(1-\theta_i)}
  +\sum_{i\le j}p(|\omega_i-\omega_j|).$$

The sum includes each diagonal term $p(0)$; these vanish for lasso, MCP and SCAD, not for
arbitrary $p$. The formula uses total real division; `IsClipFit` restricts the fit to interior
fractions.

Source: S. C. Dentro et al., “Characterizing genetic intra-tumor heterogeneity across 2,658
human cancer genomes”, STAR Methods, “CliP”, displayed penalized profile likelihood
(<https://doi.org/10.1016/j.cell.2021.03.009>). -/
def clipObjective {n : ℕ} (ρ : ℝ) (v : Fin n → Variant) (penalty : ℝ → ℝ)
    (ω : Fin n → ℝ) : ℝ :=
  (∑ i, profileTerm (v i) (expectedVAF ρ (v i) (ω i))) / 2 +
    ∑ i, ∑ j ∈ Finset.Ici i, penalty |ω i - ω j|

/-- For $N$ variants, a real purity parameter $\rho$ and any penalty $p:\mathbb R\to\mathbb R$,
let $F$ be `clipObjective` and $D=\{u\in\mathbb R^N : 0<\theta_i(u_i)<1\text{ for every }i\}$,
where $\theta_i$ is `expectedVAF` at $\rho$ for variant $i$. A logit vector $\omega$ is a fit
exactly when $0<\rho\le1$, $\omega\in D$, and $F(\omega)\le F(u)$ for every $u\in D$. -/
def IsClipFit {n : ℕ} (ρ : ℝ) (v : Fin n → Variant) (penalty : ℝ → ℝ)
    (ω : Fin n → ℝ) : Prop :=
  let D := {u : Fin n → ℝ | ∀ i, expectedVAF ρ (v i) (u i) ∈ Set.Ioo 0 1}
  ρ ∈ Set.Ioc 0 1 ∧ ω ∈ D ∧ IsMinOn (clipObjective ρ v penalty) D ω

/-- Fix $0<\rho\le1$ and $N$ variants with depths $n_i>0$ and counts $0\le r_i\le n_i$.
Write $\theta_i(t)$ for `expectedVAF` at logit $t$ for variant $i$. Suppose logits $u_i$ attain
$0<\theta_i(u_i)=r_i/n_i<1$ for every $i$. For any candidate $\omega$ with
$0<\theta_i(\omega_i)<1$ for every $i$, $\omega$ is a CliP fit with $p\equiv0$ if and only if
$\theta_i(\omega_i)=r_i/n_i$ for every $i$. -/
theorem clipFit_zero_iff {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 1) (v : Fin n → Variant)
    (u : Fin n → ℝ) (hu : ∀ i, expectedVAF ρ (v i) (u i) ∈ Set.Ioo 0 1)
    (hy : ∀ i, expectedVAF ρ (v i) (u i) = (v i).reads / ((v i).depth : ℝ))
    (ω : Fin n → ℝ) (hω : ∀ i, expectedVAF ρ (v i) (ω i) ∈ Set.Ioo 0 1) :
    IsClipFit ρ v (fun _ => 0) ω ↔
      ∀ i, expectedVAF ρ (v i) (ω i) = (v i).reads / ((v i).depth : ℝ) := by
  have hn (z : Fin n → ℝ) (hz : ∀ i, expectedVAF ρ (v i) (z i) ∈ Set.Ioo 0 1) (i : Fin n) :
      0 ≤ profileTerm (v i) (expectedVAF ρ (v i) (z i)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (mul_nonneg (hz i).1.le (sub_nonneg.mpr (hz i).2.le))
  constructor
  · intro h i
    have hle : clipObjective ρ v (fun _ => 0) ω ≤ clipObjective ρ v (fun _ => 0) u := h.2.2 hu
    simp only [clipObjective, profileTerm, hy, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_div, sum_const_zero, add_zero] at hle
    have hterm := single_le_sum (fun j _ => hn ω hω j) (mem_univ i)
    have hzero : profileTerm (v i) (expectedVAF ρ (v i) (ω i)) = 0 := by
      apply le_antisymm _ (hn ω hω i); unfold profileTerm at *; linarith only [hle, hterm]
    have hd := mul_pos (hω i).1 (sub_pos.mpr (hω i).2)
    have hh := (div_eq_zero_iff.mp hzero).resolve_right hd.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left
      (Nat.cast_ne_zero.mpr (v i).depth_pos.ne')))
  · intro h
    refine ⟨hρ, hω, ?_⟩
    intro z hz
    simpa [clipObjective, profileTerm, h] using div_nonneg (sum_nonneg fun i _ => hn z hz i)
      (by norm_num : (0 : ℝ) ≤ 2)

end

end Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering
