/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.MutationalSignatures.ARDNMF
public import CSLibExt.MachineLearning.Factorization.NMF
public import MathlibExt.Probability.Distributions.StudentT
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Joint pleiotropic and epigenomic partitioning of disease loci

J-PEP (Kerner, Kamitaki, Strober and Price 2026) groups the fine-mapped SNPs of a focal disease
into clusters by factorizing two non-negative matrices with one shared SNP-to-cluster membership
matrix $W$: a SNP-to-trait matrix $V_{\mathrm{trait}}$ of products of posterior inclusion
probabilities, and a SNP-to-tissue matrix $V_{\mathrm{tissue}}$ of epigenomic association scores.
Its objective adds to the two squared Frobenius distances of non-negative matrix factorization a
penalty $\lambda$ for each cluster, the reciprocal of $-\log_{10}$ of the one-sided Pearson
correlation $p$-value between the cluster's memberships $V_{\mathrm{trait}} H_{\mathrm{trait}}^\top$
and $V_{\mathrm{tissue}} H_{\mathrm{tissue}}^\top$ computed from the two modalities, and it
allows each tissue in at most one cluster.

## Main definitions

* `IsJPEPSolution`: the factorizations $(W, H_{\mathrm{trait}}, H_{\mathrm{tissue}})$ that minimize
  the J-PEP objective over the non-negative matrices whose tissue profiles have at most one nonzero
  entry in each column. The fine-mapped SNPs (`FineMapped`), the SNP-to-trait matrix
  (`traitMatrix`), the Pearson correlation (`pearson`), its one-sided $p$-value (`pCorr`), the
  penalty (`penalty`), the objective (`objective`) and the constraints (`Feasible`) are helpers that
  its docstring states in full.

## Main results

* `objective_eq`: the objective is the sum of half the squared Frobenius distances of the two
  reconstructions `ARDNMF.recon` and of the penalties of the clusters.
* `pCorr_mem_Icc_and_penalty`: $0 \le p_{\mathrm{corr}} \le 1$, and the penalty is $\infty$
  exactly at $p_{\mathrm{corr}} = 1$ and $0$ exactly at $p_{\mathrm{corr}} = 0$.
* `objective_lt_top_iff`: the objective is finite exactly when no cluster has
  $p_{\mathrm{corr}} = 1$.
* `mul_transpose_eq_of_eq_mul`: for an exact factorization $V = W H$ with $H H^\top = I$, the
  projection $V H^\top$ is $W$.

## Implementation notes

* The concordant and discordant columns of an auxiliary trait are indexed by `(a, true)` and
  `(a, false)`, and the sign of each SNP's pleiotropic effect is an input, `conc`.
* The penalty takes values in $[0, \infty]$: $\lambda = \infty$ at $p_{\mathrm{corr}} = 1$, where
  $-\log_{10} p_{\mathrm{corr}} = 0$, and $\lambda = 0$ at $p_{\mathrm{corr}} = 0$, where
  $-\log_{10} p_{\mathrm{corr}} = \infty$. The objective then takes values in $[0, \infty]$.
* The Pearson correlation of two vectors is taken as $0$ when either is constant, by $x / 0 = 0$.
  For $M \le 2$ SNPs a correlation other than $\pm 1$ occurs only for a constant vector, and the
  $p$-value is then taken as $1/2$; for $M \ge 3$ it is the $t$-test $p$-value.
* A cluster whose trait or tissue profile vanishes has a constant membership column $0$, with
  correlation $0$ and a finite penalty.
* The source computes the penalty from the factorization at each iteration of its optimization
  and scales it by a parameter chosen by the user; here, as on the page, the penalty is a fixed
  part of the objective, at the factorization itself, without a scaling parameter.

## References

* G. Kerner, N. Kamitaki, B. Strober and A. L. Price, *Mapping disease loci to biological
  processes via joint pleiotropic and epigenomic partitioning*, Cell Genomics 6 (2026), 101138,
  <https://doi.org/10.1016/j.xgen.2025.101138>, read as the Europe PMC full text (PMC13069866):
  STAR Methods, "J-PEP method: Input matrices" and "J-PEP method: Objective function",
  Equations (1)–(5).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.StatisticalGenetics.JointPleiotropicEpigenomicPartitioning

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {σ α τ κ ι : Type*}

-- The fine-mapped SNPs of the focal trait: those with posterior inclusion probability above 0.01.
@[nolint docBlame]
abbrev FineMapped (pf : σ → ℝ) : Type _ := {s : σ // 1 / 100 < pf s}

-- The SNP-to-trait matrix: the column `(a, b)` holds `pf s * pa s a` when `conc s a = b`, and `0`
-- otherwise, so that `(a, true)` is the concordant and `(a, false)` the discordant column of `a`.
@[nolint docBlame]
noncomputable def traitMatrix (pf : σ → ℝ) (pa : σ → α → ℝ) (conc : σ → α → Bool) :
    Matrix (FineMapped pf) (α × Bool) ℝ :=
  fun s c => if conc s.1 c.1 = c.2 then pf s.1 * pa s.1 c.1 else 0

-- The Pearson correlation of `u` and `v`, `0` when either is constant (by `x / 0 = 0`).
@[nolint docBlame]
noncomputable def pearson [Fintype ι] (u v : ι → ℝ) : ℝ :=
  (∑ i, (u i - (∑ j, u j) / Fintype.card ι) * (v i - (∑ j, v j) / Fintype.card ι)) /
    √((∑ i, (u i - (∑ j, u j) / Fintype.card ι) ^ 2) *
      (∑ i, (v i - (∑ j, v j) / Fintype.card ι) ^ 2))

-- The one-sided Pearson correlation p-value for positive correlation: `0` at `r = 1`, `1` at
-- `r = -1`, `1 / 2` for at most two entries, and otherwise the mass of `[t, ∞)` under Student's
-- t law with `n - 2` degrees of freedom, `t = r √((n - 2) / (1 - r²))`.
@[nolint docBlame]
noncomputable def pCorr [Fintype ι] (u v : ι → ℝ) : ℝ :=
  if pearson u v = 1 then 0 else if pearson u v = -1 then 1 else
    if Fintype.card ι ≤ 2 then 1 / 2 else
      (studentTMeasure (Fintype.card ι - 2)).real
        (Set.Ici (pearson u v * √(((Fintype.card ι - 2 : ℕ) : ℝ) / (1 - pearson u v ^ 2))))

-- The penalty `(-log₁₀ p)⁻¹` in `[0, ∞]`: `0` at `p = 0` and `∞` at `p = 1`.
@[nolint docBlame]
noncomputable def penalty [Fintype ι] (u v : ι → ℝ) : ℝ≥0∞ :=
  if pCorr u v = 0 then 0 else (ENNReal.ofReal (-Real.logb 10 (pCorr u v)))⁻¹

-- The J-PEP objective: half of each squared Frobenius distance plus the penalties of the clusters.
@[nolint docBlame]
noncomputable def objective [Fintype ι] [Fintype α] [Fintype τ] [Fintype κ]
    (Vt : Matrix ι α ℝ) (Vs : Matrix ι τ ℝ) (W : Matrix ι κ ℝ) (Ht : Matrix κ α ℝ)
    (Hs : Matrix κ τ ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Cslib.MachineLearning.NMF.objective Vt W Ht / 2 +
      Cslib.MachineLearning.NMF.objective Vs W Hs / 2) +
    ∑ k, penalty (fun i => (Vt * Htᵀ) i k) (fun i => (Vs * Hsᵀ) i k)

-- The constraints: non-negative matrices, and at most one nonzero entry in each column of `Hs`.
@[nolint docBlame]
def Feasible (W : Matrix ι κ ℝ) (Ht : Matrix κ α ℝ) (Hs : Matrix κ τ ℝ) : Prop :=
  (∀ i k, 0 ≤ W i k) ∧ (∀ k a, 0 ≤ Ht k a) ∧ (∀ k t, 0 ≤ Hs k t) ∧
    ∀ t k k', Hs k t ≠ 0 → Hs k' t ≠ 0 → k = k'

/-- **Joint non-negative matrix factorization with shared locus memberships (J-PEP).** Let $\sigma$
be a finite set of SNPs, $\alpha$ a finite set of auxiliary traits, $\tau$ a finite set of tissues
and $\kappa$ a finite set of $K$ clusters. For a focal trait $f$, let $\mathrm{PIP}_{sf}$ and
$\mathrm{PIP}_{sa}$ be real numbers, the fine-mapping PIPs of SNP $s$ for $f$ and for each
auxiliary trait $a$, let $c_{sa} \in \{\mathrm{true}, \mathrm{false}\}$ say whether the
effects of $s$ on $f$ and on $a$ are concordant, and let $(\hat a_{st})$ be a real SNP-to-tissue
matrix. The fine-mapped SNPs are the $M$ SNPs $s$ with $\mathrm{PIP}_{sf} > 0.01$. On them, the
SNP-to-trait matrix $V_{\mathrm{trait}}$ has a concordant column $(a, \mathrm{true})$ and a
discordant column $(a, \mathrm{false})$ for each auxiliary trait $a$, with
$(V_{\mathrm{trait}})_{s,(a,b)} = \mathrm{PIP}_{sf}\,\mathrm{PIP}_{sa}$ when $c_{sa} = b$ and
$0$ otherwise, and the SNP-to-tissue matrix is $(V_{\mathrm{tissue}})_{st} = \hat a_{st}$.

For vectors $u, v \in \mathbb R^M$ with means $\bar u$ and $\bar v$, let
$r = \sum_i (u_i - \bar u)(v_i - \bar v) / \sqrt{\sum_i (u_i - \bar u)^2 \sum_i (v_i - \bar v)^2}$
be their Pearson correlation, with $r = 0$ when the denominator is $0$, that is, when $u$ or $v$ is
constant. Their one-sided Pearson correlation $p$-value for positive correlation is
$p_{\mathrm{corr}}(u, v) = 0$ if $r = 1$, $1$ if $r = -1$, $1/2$ if $M \le 2$ and
$r \notin \{-1, 1\}$, and otherwise $\nu_{M-2}([t, \infty))$, where $\nu_{M-2}$ is Student's $t$
distribution with $M - 2$ degrees of freedom and $t = r \sqrt{(M - 2)/(1 - r^2)}$. The penalty is
$\lambda(u, v) = (-\log_{10} p_{\mathrm{corr}}(u, v))^{-1} \in [0, \infty]$, with $\lambda = 0$ when
$p_{\mathrm{corr}} = 0$ and $\lambda = \infty$ when $-\log_{10} p_{\mathrm{corr}} \le 0$. For real
matrices $W \in \mathbb R^{M \times K}$, $H_{\mathrm{trait}}$ with $K$ rows and the columns of
$V_{\mathrm{trait}}$, and $H_{\mathrm{tissue}} \in \mathbb R^{K \times \tau}$, the objective is

$$J = \tfrac12 \|V_{\mathrm{trait}} - W H_{\mathrm{trait}}\|_F^2
  + \tfrac12 \|V_{\mathrm{tissue}} - W H_{\mathrm{tissue}}\|_F^2
  + \sum_{k \in \kappa} \lambda\bigl((V_{\mathrm{trait}} H_{\mathrm{trait}}^\top)_{\cdot k},
    (V_{\mathrm{tissue}} H_{\mathrm{tissue}}^\top)_{\cdot k}\bigr) \in [0, \infty],$$

where $X_{\cdot k}$ is the column $k$ of $X$. A triple
$(W, H_{\mathrm{trait}}, H_{\mathrm{tissue}})$ is a J-PEP solution when

* its three matrices have non-negative entries, and each column of $H_{\mathrm{tissue}}$ has at
  most one nonzero entry; and
* its objective is at most the objective of every triple of matrices with these properties.

Source: G. Kerner, N. Kamitaki, B. Strober and A. L. Price, "Mapping disease loci to biological
processes via joint pleiotropic and epigenomic partitioning", Cell Genomics 6 (2026), 101138,
https://doi.org/10.1016/j.xgen.2025.101138, STAR Methods, "J-PEP method: Input matrices" and
"J-PEP method: Objective function", Equations (1)–(5), which are stated there for the fine-mapped
SNPs of a focal trait, with the penalty taken from the current iteration of the optimization and
scaled by a parameter of the user; here the signs $c_{sa}$ are inputs, the penalty is evaluated at
the factorization itself and is not scaled, and the conventions for $r$, $p_{\mathrm{corr}}$ and
$\lambda$ above are taken. -/
def IsJPEPSolution [Fintype σ] [Fintype α] [Fintype τ] [Fintype κ] (pf : σ → ℝ)
    (pa : σ → α → ℝ) (conc : σ → α → Bool) (Vs : Matrix σ τ ℝ)
    (W : Matrix (FineMapped pf) κ ℝ) (Ht : Matrix κ (α × Bool) ℝ) (Hs : Matrix κ τ ℝ) : Prop :=
  Feasible W Ht Hs ∧ ∀ (W' : Matrix (FineMapped pf) κ ℝ) (Ht' : Matrix κ (α × Bool) ℝ)
    (Hs' : Matrix κ τ ℝ), Feasible W' Ht' Hs' →
      objective (traitMatrix pf pa conc) (Vs.submatrix Subtype.val id) W Ht Hs ≤
        objective (traitMatrix pf pa conc) (Vs.submatrix Subtype.val id) W' Ht' Hs'

/-- **The J-PEP objective in terms of the reconstructions.** For finite sets $\iota$ of SNPs,
$\alpha$ of trait columns, $\tau$ of tissues and $\kappa$ of clusters, real matrices
$V_{\mathrm{trait}} \in \mathbb R^{\iota \times \alpha}$, $V_{\mathrm{tissue}} \in
\mathbb R^{\iota \times \tau}$, $W \in \mathbb R^{\iota \times \kappa}$,
$H_{\mathrm{trait}} \in \mathbb R^{\kappa \times \alpha}$ and $H_{\mathrm{tissue}} \in
\mathbb R^{\kappa \times \tau}$, and the reconstructions $(W H)_{in} = \sum_k W_{ik} H_{kn}$, the
J-PEP objective of `IsJPEPSolution`, with its penalty $\lambda$ of two vectors valued in
$[0, \infty]$, is

$$\tfrac12 \sum_{i, a} \bigl((V_{\mathrm{trait}})_{ia} - (W H_{\mathrm{trait}})_{ia}\bigr)^2
  + \tfrac12 \sum_{i, t} \bigl((V_{\mathrm{tissue}})_{it} - (W H_{\mathrm{tissue}})_{it}\bigr)^2
  + \sum_{k} \lambda\bigl((V_{\mathrm{trait}} H_{\mathrm{trait}}^\top)_{\cdot k},
    (V_{\mathrm{tissue}} H_{\mathrm{tissue}}^\top)_{\cdot k}\bigr),$$

the first two terms read in $[0, \infty)$.

Source: G. Kerner, N. Kamitaki, B. Strober and A. L. Price, "Mapping disease loci to biological
processes via joint pleiotropic and epigenomic partitioning", Cell Genomics 6 (2026), 101138,
https://doi.org/10.1016/j.xgen.2025.101138, STAR Methods, "J-PEP method: Objective function",
Equation (4), which is stated there for the input matrices of J-PEP; here the matrices are any real
matrices, and the proof is derived here. -/
theorem objective_eq [Fintype ι] [Fintype α] [Fintype τ] [Fintype κ] (Vt : Matrix ι α ℝ)
    (Vs : Matrix ι τ ℝ) (W : Matrix ι κ ℝ) (Ht : Matrix κ α ℝ) (Hs : Matrix κ τ ℝ) :
    objective Vt Vs W Ht Hs =
      ENNReal.ofReal ((∑ i, ∑ a, (Vt i a - Cslib.Bioinformatics.MutationalSignatures.ARDNMF.recon
          W Ht i a) ^ 2) / 2 +
        (∑ i, ∑ t, (Vs i t - Cslib.Bioinformatics.MutationalSignatures.ARDNMF.recon
          W Hs i t) ^ 2) / 2) +
      ∑ k, penalty (fun i => (Vt * Htᵀ) i k) (fun i => (Vs * Hsᵀ) i k) := by
  rfl

private theorem pCorr_mem_Icc [Fintype ι] (u v : ι → ℝ) : 0 ≤ pCorr u v ∧ pCorr u v ≤ 1 := by
  unfold pCorr
  split_ifs with h1 h2 h3
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · norm_num
  · have : IsProbabilityMeasure (studentTMeasure (Fintype.card ι - 2)) :=
      isProbabilityMeasure_studentTMeasure (by omega)
    exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- **The range of the J-PEP $p$-value and the zeros and infinite values of its penalty.** For a
finite set $\iota$ of $M$ entries and vectors $u, v \in \mathbb R^\iota$ with means $\bar u$ and
$\bar v$, let
$r = \sum_i (u_i - \bar u)(v_i - \bar v) / \sqrt{\sum_i (u_i - \bar u)^2 \sum_i (v_i - \bar v)^2}$
be their Pearson correlation, with $r = 0$ when the denominator is $0$, and let
$p_{\mathrm{corr}}(u, v)$ be $0$ if $r = 1$, $1$ if $r = -1$, $1/2$ if $M \le 2$ and
$r \notin \{-1, 1\}$, and otherwise $\nu_{M-2}([t, \infty))$ for Student's $t$ distribution
$\nu_{M-2}$ with $M - 2$ degrees of freedom and $t = r\sqrt{(M - 2)/(1 - r^2)}$. Let
$\lambda(u, v) = 0$ if $p_{\mathrm{corr}}(u, v) = 0$, and otherwise
$\lambda(u, v) = (-\log_{10} p_{\mathrm{corr}}(u, v))^{-1} \in [0, \infty]$, read as $\infty$ when
$-\log_{10} p_{\mathrm{corr}}(u, v) \le 0$. Then:

* $0 \le p_{\mathrm{corr}}(u, v) \le 1$;
* $\lambda(u, v) = \infty$ if and only if $p_{\mathrm{corr}}(u, v) = 1$;
* $\lambda(u, v) = 0$ if and only if $p_{\mathrm{corr}}(u, v) = 0$.

Source: G. Kerner, N. Kamitaki, B. Strober and A. L. Price, "Mapping disease loci to biological
processes via joint pleiotropic and epigenomic partitioning", Cell Genomics 6 (2026), 101138,
https://doi.org/10.1016/j.xgen.2025.101138, STAR Methods, "J-PEP method: Objective function",
Equation (5), which is stated there for the membership columns of J-PEP; here $u$ and $v$ are any
real vectors, and the statement and its proof are derived here. -/
theorem pCorr_mem_Icc_and_penalty [Fintype ι] (u v : ι → ℝ) :
    (0 ≤ pCorr u v ∧ pCorr u v ≤ 1) ∧ (penalty u v = ⊤ ↔ pCorr u v = 1) ∧
      (penalty u v = 0 ↔ pCorr u v = 0) := by
  obtain ⟨h0, h1⟩ := pCorr_mem_Icc u v
  refine ⟨⟨h0, h1⟩, ?_, ?_⟩
  · unfold penalty
    split_ifs with hp
    · simp [hp]
    · rw [ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, neg_nonpos]
      constructor
      · intro h
        by_contra hne
        have hlt : pCorr u v < 1 := lt_of_le_of_ne h1 hne
        have : Real.logb 10 (pCorr u v) < 0 :=
          Real.logb_neg (by norm_num) (lt_of_le_of_ne h0 (Ne.symm hp)) hlt
        linarith
      · intro h
        rw [h, Real.logb_one]
  · unfold penalty
    split_ifs with hp
    · simp [hp]
    · simp only [ENNReal.inv_eq_zero, ENNReal.ofReal_ne_top, hp]

/-- **The J-PEP objective is finite exactly when no cluster has $p$-value $1$.** For finite sets
$\iota$ of $M$ SNPs, $\alpha$ of trait columns, $\tau$ of tissues and $\kappa$ of clusters and real
matrices $V_{\mathrm{trait}}$, $V_{\mathrm{tissue}}$, $W$, $H_{\mathrm{trait}}$ and
$H_{\mathrm{tissue}}$ of these sizes, the J-PEP objective of `IsJPEPSolution`,

$$\tfrac12 \|V_{\mathrm{trait}} - W H_{\mathrm{trait}}\|_F^2
  + \tfrac12 \|V_{\mathrm{tissue}} - W H_{\mathrm{tissue}}\|_F^2
  + \sum_{k} \lambda\bigl((V_{\mathrm{trait}} H_{\mathrm{trait}}^\top)_{\cdot k},
    (V_{\mathrm{tissue}} H_{\mathrm{tissue}}^\top)_{\cdot k}\bigr) \in [0, \infty],$$

is finite if and only if
$p_{\mathrm{corr}}((V_{\mathrm{trait}} H_{\mathrm{trait}}^\top)_{\cdot k},
(V_{\mathrm{tissue}} H_{\mathrm{tissue}}^\top)_{\cdot k}) \ne 1$ for every cluster $k$, with
$p_{\mathrm{corr}}$ and $\lambda$ as in `pCorr_mem_Icc_and_penalty`.

Source: G. Kerner, N. Kamitaki, B. Strober and A. L. Price, "Mapping disease loci to biological
processes via joint pleiotropic and epigenomic partitioning", Cell Genomics 6 (2026), 101138,
https://doi.org/10.1016/j.xgen.2025.101138, STAR Methods, "J-PEP method: Objective function",
Equations (4) and (5), which are stated there for the input matrices of J-PEP; here the matrices
are any real matrices, and the statement and its proof are derived here. -/
theorem objective_lt_top_iff [Fintype ι] [Fintype α] [Fintype τ] [Fintype κ]
    (Vt : Matrix ι α ℝ) (Vs : Matrix ι τ ℝ) (W : Matrix ι κ ℝ) (Ht : Matrix κ α ℝ)
    (Hs : Matrix κ τ ℝ) :
    objective Vt Vs W Ht Hs < ⊤ ↔
      ∀ k, pCorr (fun i => (Vt * Htᵀ) i k) (fun i => (Vs * Hsᵀ) i k) ≠ 1 := by
  unfold objective
  rw [ENNReal.add_lt_top, ENNReal.sum_lt_top]
  refine ⟨fun h k h1 => ?_, fun h => ⟨ENNReal.ofReal_lt_top, fun k _ => ?_⟩⟩
  · exact (h.2 k (Finset.mem_univ k)).ne ((pCorr_mem_Icc_and_penalty _ _).2.1.2 h1)
  · exact lt_top_iff_ne_top.2 fun ht => h k ((pCorr_mem_Icc_and_penalty _ _).2.1.1 ht)

/-- **Projecting an exact factorization onto orthonormal profiles recovers the memberships.** For
finite sets $\iota$, $\kappa$ and $\nu$, real matrices
$W \in \mathbb R^{\iota \times \kappa}$ and $H \in \mathbb R^{\kappa \times \nu}$ whose rows are
orthonormal, $H H^\top = I$, and $V = W H$, the projection $V H^\top$ is $W$.

Source: G. Kerner, N. Kamitaki, B. Strober and A. L. Price, "Mapping disease loci to biological
processes via joint pleiotropic and epigenomic partitioning", Cell Genomics 6 (2026), 101138,
https://doi.org/10.1016/j.xgen.2025.101138, STAR Methods, "J-PEP method: Objective function", the
remark after Equation (5) that $V H^\top$ equals $W$ for orthogonal $H$, which is stated there for
the matrices of J-PEP; here $V = W H$ exactly and $H H^\top = I$, and the proof is derived
here. -/
theorem mul_transpose_eq_of_eq_mul {ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ]
    {V : Matrix ι ν ℝ} {W : Matrix ι κ ℝ} {H : Matrix κ ν ℝ} (hV : V = W * H)
    (hH : H * Hᵀ = 1) : V * Hᵀ = W := by
  rw [hV, Matrix.mul_assoc, hH, Matrix.mul_one]

end Domains.Biology.StatisticalGenetics.JointPleiotropicEpigenomicPartitioning
