/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Selection
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Dynamics.FixedPointStability
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Fluctuating and spatial selection

Target statements on the maintenance of genetic variation by selection that varies in time or in
space. Unless stated otherwise there is one diploid locus with alleles $A$ and $a$, random mating,
and genotype viabilities relative to the heterozygote $Aa$.

1. **Periodic selection.** With viabilities $W_t$, $1$, $w_t$ of $AA$, $Aa$, $aa$ periodic in the
   generation $t$, a product of the $w_t$ over one period below $1$ protects $A$ and one above $1$
   makes $A$ lost when rare, and symmetrically with the $W_t$ for $a$. Both alleles can be
   protected although some homozygote is fitter than the heterozygote in every generation.
2. **Hard selection.** When several niches contribute adults in proportion to their mean
   fitnesses, selection acts as in one population with the weighted arithmetic means of the niche
   viabilities. For all two-niche viabilities near suitable values, soft selection protects both
   alleles while hard selection fixes $A$.
3. **Random selection.** With independent, identically distributed viabilities $U_t$, $1$, $V_t$,
   the fixation of $a$ is stochastically locally stable when $\mathbb E \log V_0 > 0$, and is
   almost surely not approached from any interior frequency when $\mathbb E \log V_0 < 0$.
4. **Weak coupling.** A hyperbolic fixed point of a map $T_0$ continues to a unique nearby fixed
   point of $T_\varepsilon$ for small $\varepsilon$, with the same local stability.
5. **Critical pocket width.** For the stationary equation $(\sigma^2/2)\,p'' + s\,g(x)\,p(1-p) = 0$
   with $g = 1$ on $|x| < L/2$ and $g = -\alpha^2$ elsewhere, a stationary cline exists if and only
   if $L\sqrt s/\sigma > \sqrt 2 \arctan \alpha$.
6. **Heterozygote disadvantage.** The centered stationary cline of
   $(\sigma^2/2)\,p'' + S\,p(1-p)(2p-1) = 0$ is
   $\tfrac12\big(1 + \tanh(x\sqrt S/(\sqrt 2\,\sigma))\big)$, of width $\sigma\sqrt{8/S}$. In a
   single population with $n$ loci in a row, where a genotype heterozygous at $k$ loci has fitness
   $(1-s)^k$, complete linkage from the two parental haplotypes reduces the model to one locus with
   $S = 1 - (1-s)^n$, and linkage equilibrium is preserved for every recombination rate.

## References

- J. B. S. Haldane and S. D. Jayakar, *Polymorphism due to selection of varying direction*,
  J. Genet. 58 (1963), 237–242 (not read; unverified).
- R. F. Hoekstra, *A deterministic model of cyclical selection*, Genet. Res. 25 (1975), 1–15.
- J. L. Cornette, *Deterministic genetic models in varying environments*, J. Math. Biol. 12
  (1981), 173–186.
- H. Levene, *Genetic equilibrium when more than one ecological niche is available*, Amer.
  Natur. 87 (1953), 331–333 (not read; unverified).
- E. R. Dempster, *Maintenance of genetic heterogeneity*, Cold Spring Harbor Symp. Quant. Biol.
  20 (1955), 25–32 (not read; unverified).
- F. B. Christiansen, *Hard and soft selection in a subdivided population*, Amer. Natur. 109
  (1975), 11–16 (not read; unverified).
- S. Karlin and R. B. Campbell, *The existence of a protected polymorphism under conditions of
  soft as opposed to hard selection in a multideme population system*, Amer. Natur. 117 (1981),
  262–275.
- J. Felsenstein, *Theoretical Evolutionary Genetics*, course text, University of Washington,
  version of December 2019.
- R. Bürger, *Migration-selection models in population genetics*, lecture notes, University of
  Vienna, version of January 16, 2017.
- S. Karlin and U. Liberman, *Random temporal variation in selection intensities: case of large
  population size*, Theoret. Population Biol. 6 (1974), 355–382 (not read; unverified).
- S. Karlin and U. Liberman, *Random temporal variation in selection intensities: one-locus
  two-allele model*, J. Math. Biol. 2 (1975), 1–17 (not read; unverified).
- X.-D. Zheng, C. Li, S. Lessard and Y. Tao, *Evolutionary stability concepts in a stochastic
  environment*, Phys. Rev. E 96 (2017), 032414.
- S. Karlin and J. McGregor, *Application of method of small parameters to multi-niche population
  genetic models*, Theoret. Population Biol. 3 (1972), 186–209.
- S. Karlin and J. McGregor, *Polymorphisms for genetic and ecological systems with weak
  coupling*, Theoret. Population Biol. 3 (1972), 210–238 (not read; unverified).
- M. Slatkin, *Gene flow and selection in a cline*, Genetics 75 (1973), 733–756.
- T. Nagylaki, *Conditions for the existence of clines*, Genetics 80 (1975), 595–615.
- T. Nagylaki, L. Su, I. Alevy and T. F. Dupont, *Clines with partial panmixia in an
  environmental pocket*, Theoret. Population Biol. 95 (2014), 24–32.
- T. Nagylaki, *Introduction to Theoretical Population Genetics*, Biomathematics 21, Springer,
  Berlin, 1992 (not read; unverified).
- N. H. Barton, *The dynamics of hybrid zones*, Heredity 43 (1979), 341–359.
- N. H. Barton, *Multilocus clines*, Evolution 37 (1983), 454–471.
- N. H. Barton and G. M. Hewitt, *Analysis of hybrid zones*, Annu. Rev. Ecol. Syst. 16 (1985),
  113–148 (not read; unverified).
- T. J. Firneno Jr, G. Semenov, E. B. Dopman, S. A. Taylor, E. L. Larson and Z. Gompert,
  *Quantitative analyses of coupling in hybrid zones*, Cold Spring Harb. Perspect. Biol. 15
  (2023), a041434.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open MathlibExt.Biology.PopulationGenetics.Selection (diploidMeanFitness diploidSelect)
open MathlibExt.Dynamics.FixedPointStability (IsLyapunovStableOn IsLocallyAsymptoticallyStableOn)

namespace WantedExt.Biology.FluctuatingSpatialSelectionWanted

/-! ## Periodically varying selection -/

/-- **Haldane–Jayakar criterion for periodically varying selection, as a statement to prove.**
At one diploid locus with alleles $A$ and $a$, let the genotypes $AA$, $Aa$, $aa$ have viabilities
$W_t > 0$, $1$, $w_t > 0$ in generation $t = 0, 1, 2, \dots$, periodic with period
$T \in \mathbb N$: $W_{t+T} = W_t$ and $w_{t+T} = w_t$ for every $t$. Under random mating the
frequency $p_t$ of $A$ starts at a given $p_0$ and follows

$$p_{t+1} = \frac{p_t\,(W_t\,p_t + 1 - p_t)}{W_t\,p_t^2 + 2p_t(1 - p_t) + w_t(1 - p_t)^2},$$

and $q_t = 1 - p_t$ is the frequency of $a$. Allele $A$ is *protected* if there is $m > 0$ such
that for every $p_0 \in (0, 1)$ we have $p_t \ge m$ for all sufficiently large $t$; it is *lost
when rare* if there is $\delta > 0$ such that $p_t \to 0$ for every $p_0 \in (0, \delta)$. The same
two notions for $a$ use $q_t$ as a function of its initial value $q_0 = 1 - p_0$. Then:

1. if $\prod_{t=0}^{T-1} w_t < 1$, allele $A$ is protected;
2. if $\prod_{t=0}^{T-1} w_t > 1$, allele $A$ is lost when rare;
3. if $\prod_{t=0}^{T-1} W_t < 1$, allele $a$ is protected;
4. if $\prod_{t=0}^{T-1} W_t > 1$, allele $a$ is lost when rare.

For $T = 0$ both products are empty and equal $1$, so all four implications hold vacuously.

Source: R. F. Hoekstra, *A deterministic model of cyclical selection*, Genet. Res. 25 (1975),
1–15, Section 3, condition (3) (p. 4) and conditions (7)(i) (p. 5), credited for clauses 1 and 3:
Hoekstra derives from the instability of both fixation states over one cycle, condition (3), the
sufficient condition (7)(i) for a protected polymorphism, that the products over a cycle of both
homozygote viabilities relative to the heterozygote are below $1$. Page 5 states that this
condition was already obtained by J. B. S. Haldane and S. D. Jayakar, *Polymorphism due to
selection of varying direction*, J. Genet. 58 (1963), 237–242 (not read; unverified). The sources
do not prove clauses 2 and 4. -/
theorem_wanted haldane_jayakar_geometric_mean_criterion
    (T : ℕ) (W w : ℕ → ℝ) (hW : ∀ t, 0 < W t) (hw : ∀ t, 0 < w t)
    (hWper : ∀ t, W (t + T) = W t) (hwper : ∀ t, w (t + T) = w t) :
    let sel : ℝ → ℝ → ℝ → ℝ := fun a b p =>
      diploidSelect (![p, 1 - p] : Fin 2 → ℝ) ![![a, 1], ![1, b]] 0
    let traj : ℝ → ℕ → ℝ := fun p₀ t =>
      Nat.rec (motive := fun _ => ℝ) p₀ (fun k q => sel (W k) (w k) q) t
    let qtraj : (ℝ → ℕ → ℝ) → ℝ → ℕ → ℝ := fun f q₀ t => 1 - f (1 - q₀) t
    let Prot : (ℝ → ℕ → ℝ) → Prop := fun f =>
      ∃ m : ℝ, 0 < m ∧ ∀ p₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ t in atTop, m ≤ f p₀ t
    let Lost : (ℝ → ℕ → ℝ) → Prop := fun f =>
      ∃ δ : ℝ, 0 < δ ∧ ∀ p₀ ∈ Set.Ioo (0 : ℝ) δ, Tendsto (f p₀) atTop (𝓝 0)
    ((∏ t ∈ Finset.range T, w t) < 1 → Prot traj) ∧
    (1 < (∏ t ∈ Finset.range T, w t) → Lost traj) ∧
    ((∏ t ∈ Finset.range T, W t) < 1 → Prot (qtraj traj)) ∧
    (1 < (∏ t ∈ Finset.range T, W t) → Lost (qtraj traj))

/-- **Protected polymorphism without overdominance, as a statement to prove.**
At one diploid locus with alleles $A$ and $a$, let $AA$, $Aa$, $aa$ have viabilities $W_t$, $1$,
$w_t$ in generation $t$, and let the frequency $p_t$ of $A$ follow

$$p_{t+1} = \frac{p_t\,(W_t\,p_t + 1 - p_t)}{W_t\,p_t^2 + 2p_t(1 - p_t) + w_t(1 - p_t)^2}$$

from a given $p_0$. Allele $A$ is *protected* if there is $m > 0$ such that for every
$p_0 \in (0, 1)$ we have $p_t \ge m$ for all sufficiently large $t$, and allele $a$ is protected if
the same holds for $q_t = 1 - p_t$ as a function of $q_0 = 1 - p_0 \in (0, 1)$. Then there are
$W_t > 0$ and $w_t > 0$, periodic with period $2$ ($W_{t+2} = W_t$ and $w_{t+2} = w_t$), such that:

1. in every generation some homozygote is strictly fitter than the heterozygote: $W_t > 1$ or
   $w_t > 1$ for every $t$;
2. the arithmetic means of both homozygote viabilities exceed the heterozygote viability:
   $(W_0 + W_1)/2 > 1$ and $(w_0 + w_1)/2 > 1$;
3. both $A$ and $a$ are protected.

Source: R. F. Hoekstra, *A deterministic model of cyclical selection*, Genet. Res. 25 (1975),
1–15, Section 3, the remark after conditions (7), p. 5, credited for protected polymorphisms under
cyclical selection without heterozygote advantage in every generation: there is no need for
heterosis in all environments of the cycle, and in the other environments there may be dominance
or even heterozygote inferiority.

Source: J. L. Cornette, *Deterministic genetic models in varying environments*, J. Math. Biol. 12
(1981), 173–186, Section 4, Theorem II.2 and the remark on periodic viabilities after it, credited
for clause 3 in the form stated there: periodic viabilities whose products over a period are both
below $1$ keep the ratio $p_t/(1 - p_t)$ between two positive bounds for every $t$. The sources do
not prove the existence statement as formalized here. -/
theorem_wanted haldane_jayakar_polymorphism_without_overdominance :
    let sel : ℝ → ℝ → ℝ → ℝ := fun a b p =>
      diploidSelect (![p, 1 - p] : Fin 2 → ℝ) ![![a, 1], ![1, b]] 0
    let traj : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℕ → ℝ := fun W w p₀ t =>
      Nat.rec (motive := fun _ => ℝ) p₀ (fun k q => sel (W k) (w k) q) t
    let qtraj : (ℝ → ℕ → ℝ) → ℝ → ℕ → ℝ := fun f q₀ t => 1 - f (1 - q₀) t
    let Prot : (ℝ → ℕ → ℝ) → Prop := fun f =>
      ∃ m : ℝ, 0 < m ∧ ∀ p₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ t in atTop, m ≤ f p₀ t
    ∃ W w : ℕ → ℝ, (∀ t, 0 < W t) ∧ (∀ t, 0 < w t) ∧
      (∀ t, W (t + 2) = W t) ∧ (∀ t, w (t + 2) = w t) ∧
      (∀ t, 1 < W t ∨ 1 < w t) ∧ 1 < (W 0 + W 1) / 2 ∧ 1 < (w 0 + w 1) / 2 ∧
      Prot (traj W w) ∧ Prot (qtraj (traj W w))

/-! ## Hard and soft selection in several niches -/

/-- **Hard selection acts with arithmetic-mean viabilities, as a statement to prove.**
A population is spread over finitely many niches $k$ with weights $c_k > 0$,
$\sum_k c_k = 1$; in niche $k$ the genotypes $AA$, $Aa$, $aa$ have viabilities $W_k > 0$, $1$,
$w_k > 0$. For a frequency $p$ of $A$ among zygotes formed by random mating, let

$$\bar w_k(p) = W_k\,p^2 + 2p(1-p) + w_k(1-p)^2, \qquad
f_k(p) = \frac{p\,(W_k\,p + 1 - p)}{\bar w_k(p)}$$

be the mean viability in niche $k$ and the frequency of $A$ among its survivors. Under hard
selection niche $k$ contributes adults in proportion to $c_k\,\bar w_k(p)$, so the next frequency
of $A$ is

$$H(p) = \frac{\sum_k c_k\,\bar w_k(p)\,f_k(p)}{\sum_k c_k\,\bar w_k(p)},$$

and $p_t = H^t(p_0)$ is the $t$-th iterate. Allele $A$ is *protected* if there is $m > 0$ such that
for every $p_0 \in (0, 1)$ we have $p_t \ge m$ for all sufficiently large $t$; it is *lost when
rare* if there is $\delta > 0$ such that $p_t \to 0$ for every $p_0 \in (0, \delta)$. Let
$\bar W = \sum_k c_k W_k$ and $\bar w = \sum_k c_k w_k$. Then:

1. for every $p \in [0, 1]$, $H(p)$ is the one-population map with viabilities $\bar W$, $1$,
   $\bar w$: $H(p) = p\,(\bar W p + 1 - p)/(\bar W p^2 + 2p(1-p) + \bar w(1-p)^2)$;
2. if $\bar w < 1$, allele $A$ is protected, and if $\bar w > 1$, allele $A$ is lost when rare;
3. if $\bar w < 1$, then $\sum_k c_k / w_k > 1$: when the weighted arithmetic mean of the $w_k$ is
   below $1$, so is their weighted harmonic mean.

Source: J. Felsenstein, *Theoretical Evolutionary Genetics*, course text, University of
Washington, version of December 2019, Section IV.10, credited for clauses 1 and 2 (p. 197: if the
survivors of all niches are pooled without regulation within the niches, the weighted arithmetic
means of the viabilities apply, and polymorphism requires overdominance of these means) and for
clause 3 (p. 198: harmonic means are never larger than the corresponding arithmetic means). Page
198 attributes the contrast between this case and Levene's model to E. R. Dempster,
*Maintenance of genetic heterogeneity*, Cold Spring Harbor Symp. Quant. Biol. 20 (1955), 25–32
(not read; unverified).

Source: R. Bürger, *Migration-selection models in population genetics*, lecture notes, University
of Vienna, version of January 16, 2017, Section 3.2, eqs. (3.10)–(3.11), credited for the
definition of hard selection, which the notes attribute to Dempster (1955). -/
theorem_wanted dempster_hard_soft_selection
    {ι : Type*} [Fintype ι] (c W w : ι → ℝ) (hc : ∀ k, 0 < c k) (hcsum : ∑ k, c k = 1)
    (hW : ∀ k, 0 < W k) (hw : ∀ k, 0 < w k) :
    let sel : ℝ → ℝ → ℝ → ℝ := fun a b p =>
      diploidSelect (![p, 1 - p] : Fin 2 → ℝ) ![![a, 1], ![1, b]] 0
    let wbar : ℝ → ℝ → ℝ → ℝ := fun a b p =>
      diploidMeanFitness (![p, 1 - p] : Fin 2 → ℝ) ![![a, 1], ![1, b]]
    let hard : ℝ → ℝ := fun p =>
      (∑ k, c k * wbar (W k) (w k) p * sel (W k) (w k) p) / ∑ k, c k * wbar (W k) (w k) p
    let Prot : (ℝ → ℕ → ℝ) → Prop := fun f =>
      ∃ m : ℝ, 0 < m ∧ ∀ p₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ t in atTop, m ≤ f p₀ t
    let Lost : (ℝ → ℕ → ℝ) → Prop := fun f =>
      ∃ δ : ℝ, 0 < δ ∧ ∀ p₀ ∈ Set.Ioo (0 : ℝ) δ, Tendsto (f p₀) atTop (𝓝 0)
    (∀ p ∈ Set.Icc (0 : ℝ) 1, hard p = sel (∑ k, c k * W k) (∑ k, c k * w k) p) ∧
    ((∑ k, c k * w k) < 1 → Prot (fun p₀ t => hard^[t] p₀)) ∧
    (1 < (∑ k, c k * w k) → Lost (fun p₀ t => hard^[t] p₀)) ∧
    ((∑ k, c k * w k) < 1 → 1 < (∑ k, c k / w k))

/-- **Soft selection keeps a polymorphism that hard selection loses, as a statement to prove.**
There are two niches $k \in \{0, 1\}$. For niche weights $c_k$, viabilities $W'_k$, $1$, $w'_k$ of
$AA$, $Aa$, $aa$ in niche $k$, and a frequency $p$ of $A$, let

$$\bar w_k(p) = W'_k\,p^2 + 2p(1-p) + w'_k(1-p)^2, \qquad
f_k(p) = \frac{p\,(W'_k\,p + 1 - p)}{\bar w_k(p)}.$$

Under soft selection (Levene's model) each niche contributes the fixed fraction $c_k$ of the
adults, so $p' = S(p) = \sum_k c_k f_k(p)$; under hard selection it contributes in proportion to
$c_k\,\bar w_k(p)$, so $p' = H(p) = \sum_k c_k\,\bar w_k(p)\,f_k(p) / \sum_k c_k\,\bar w_k(p)$.
Allele $A$ is *protected* under $S$ if there is $m > 0$ such that for every $p_0 \in (0, 1)$ the
iterates satisfy $S^t(p_0) \ge m$ for all sufficiently large $t$, and $a$ is protected under $S$ if
the same holds for $1 - S^t(1 - q_0)$ and every $q_0 \in (0, 1)$. Then there are weights
$c_0, c_1 > 0$ with $c_0 + c_1 = 1$, viabilities $W_k > 0$ and $w_k > 0$, and a radius
$\varepsilon > 0$ such that for all real $W'_k$, $w'_k$ with $|W'_k - W_k| < \varepsilon$ and
$|w'_k - w_k| < \varepsilon$ for $k = 0, 1$, both alleles are protected under $S$, while
$H^t(p_0) \to 1$ as $t \to \infty$ for every $p_0 \in (0, 1)$.

Source: S. Karlin and R. B. Campbell, *The existence of a protected polymorphism under conditions
of soft as opposed to hard selection in a multideme population system*, Amer. Natur. 117 (1981),
262–275, abstract, p. 262, credited for the comparison of the two regimes: under Levene migration
a protected polymorphism is obtained more readily under soft than under hard selection, and hard
protection implies soft protection.

Source: J. Felsenstein, *Theoretical Evolutionary Genetics*, course text, University of
Washington, version of December 2019, Section IV.10, eqs. (IV-45)–(IV-46), credited for the
protection conditions under soft selection, through weighted harmonic means of the viabilities.
The sources do not prove the existence statement as formalized here. -/
theorem_wanted dempster_soft_polymorphism_hard_fixation :
    let sel : ℝ → ℝ → ℝ → ℝ := fun a b p =>
      diploidSelect (![p, 1 - p] : Fin 2 → ℝ) ![![a, 1], ![1, b]] 0
    let wbar : ℝ → ℝ → ℝ → ℝ := fun a b p =>
      diploidMeanFitness (![p, 1 - p] : Fin 2 → ℝ) ![![a, 1], ![1, b]]
    let soft : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ := fun c W w p =>
      ∑ k, c k * sel (W k) (w k) p
    let hard : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ := fun c W w p =>
      (∑ k, c k * wbar (W k) (w k) p * sel (W k) (w k) p) / ∑ k, c k * wbar (W k) (w k) p
    let qtraj : (ℝ → ℕ → ℝ) → ℝ → ℕ → ℝ := fun f q₀ t => 1 - f (1 - q₀) t
    let Prot : (ℝ → ℕ → ℝ) → Prop := fun f =>
      ∃ m : ℝ, 0 < m ∧ ∀ p₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ t in atTop, m ≤ f p₀ t
    ∃ c W w : Fin 2 → ℝ, (∀ k, 0 < c k) ∧ ∑ k, c k = 1 ∧ (∀ k, 0 < W k) ∧ (∀ k, 0 < w k) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ W' w' : Fin 2 → ℝ,
        (∀ k, |W' k - W k| < ε) → (∀ k, |w' k - w k| < ε) →
        Prot (fun p₀ t => (soft c W' w')^[t] p₀) ∧
        Prot (qtraj (fun p₀ t => (soft c W' w')^[t] p₀)) ∧
        ∀ p₀ ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun t => (hard c W' w')^[t] p₀) atTop (𝓝 1)

/-! ## Randomly varying selection -/

/-- **Stochastic local stability under random selection, as a statement to prove.**
On a probability space $(\Omega, P)$, let the genotypes $AA$, $Aa$, $aa$ have viabilities
$U_t(\omega) > 0$, $1$, $V_t(\omega) > 0$ in generation $t = 0, 1, 2, \dots$, where the pairs
$(U_t, V_t)$ are independent over $t$ and each has the distribution of $(U_0, V_0)$, and
$\log U_0$ and $\log V_0$ are integrable. For each $\omega$ and each deterministic initial
frequency $p_0$ of $A$, the frequency follows

$$p_{t+1} = \frac{p_t\,(U_t\,p_t + 1 - p_t)}{U_t\,p_t^2 + 2p_t(1 - p_t) + V_t\,(1 - p_t)^2},$$

where $p_t$, $U_t$ and $V_t$ stand for $p_t(\omega)$, $U_t(\omega)$ and $V_t(\omega)$.

1. If $\mathbb E \log V_0 > 0$, the state $p = 0$ is stochastically locally stable: for every
   $\varepsilon > 0$ there is $\delta > 0$ such that for every $p_0 \in (0, \delta)$ the event
   $p_t \to 0$ has probability at least $1 - \varepsilon$.
2. If $\mathbb E \log V_0 < 0$, then for every $p_0 \in (0, 1)$, almost surely $p_t$ does not
   converge to $0$.

Source: X.-D. Zheng, C. Li, S. Lessard and Y. Tao, *Evolutionary stability concepts in a stochastic
environment*, Phys. Rev. E 96 (2017), 032414, Section III.A, Result 1 with eqs. (8)–(10),
p. 032414-3, credited for clauses 1 and 2: with random payoffs independent across generations, the
fixation state is stochastically locally stable in the sense of eq. (8) when the expected logarithm
in eq. (10) is positive, and stochastically locally unstable in the sense of eq. (9), that is, not
approached with positive probability from any other initial state, when it is negative. For the
diploid model with heterozygote viability $1$, as here, that page states that this result was
stated by S. Karlin and U. Liberman, *Random temporal variation in selection intensities: case of
large population size*, Theoret. Population Biol. 6 (1974), 355–382 (not read; unverified). -/
theorem_wanted karlin_liberman_stochastic_local_stability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U V : ℕ → Ω → ℝ) (hU : ∀ t ω, 0 < U t ω) (hV : ∀ t ω, 0 < V t ω)
    (hindep : iIndepFun (fun t ω => (U t ω, V t ω)) P)
    (hident : ∀ t, IdentDistrib (fun ω => (U t ω, V t ω)) (fun ω => (U 0 ω, V 0 ω)) P P)
    (hlogU : Integrable (fun ω => Real.log (U 0 ω)) P)
    (hlogV : Integrable (fun ω => Real.log (V 0 ω)) P) :
    let sel : ℝ → ℝ → ℝ → ℝ := fun a b p =>
      diploidSelect (![p, 1 - p] : Fin 2 → ℝ) ![![a, 1], ![1, b]] 0
    let traj : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℕ → ℝ := fun a b p₀ t =>
      Nat.rec (motive := fun _ => ℝ) p₀ (fun k q => sel (a k) (b k) q) t
    (0 < ∫ ω, Real.log (V 0 ω) ∂P →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ p₀ ∈ Set.Ioo (0 : ℝ) δ,
        1 - ε ≤ P.real {ω | Tendsto
          (traj (fun t => U t ω) (fun t => V t ω) p₀) atTop (𝓝 0)}) ∧
    (∫ ω, Real.log (V 0 ω) ∂P < 0 →
      ∀ p₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ᵐ ω ∂P,
        ¬ Tendsto (traj (fun t => U t ω) (fun t => V t ω) p₀) atTop (𝓝 0))

/-! ## Weak coupling -/

/-- **Persistence of a hyperbolic fixed point under weak coupling, as a statement to prove.**
Let $n \in \mathbb N$, and for each real coupling parameter $\varepsilon$ let
$T_\varepsilon : \mathbb R^n \to \mathbb R^n$ be a map, with
$(\varepsilon, x) \mapsto T_\varepsilon(x)$ continuously differentiable on a neighborhood of
$(0, x^*)$ and $T_0(x^*) = x^*$. Suppose no complex eigenvalue of the Jacobian matrix $J$ of
$T_0$ at $x^*$ (no complex root of its characteristic polynomial) has modulus $1$. Distances on
$\mathbb R^n$ are those of the maximum norm. Then there are $\varepsilon_0 > 0$, $r > 0$, a curve
$x_c : \mathbb R \to \mathbb R^n$ with $x_c(0) = x^*$, and a vector $v \in \mathbb R^n$ such that:

1. $x_c$ is continuous on $(-\varepsilon_0, \varepsilon_0)$ and differentiable at $0$ with
   derivative $v$, where
   $v - DT_0(x^*)\,v = \partial_\varepsilon T_\varepsilon(x^*)|_{\varepsilon=0}$, with $DT_0(x^*)$
   the derivative of $T_0$ at $x^*$;
2. for every $\varepsilon \in (-\varepsilon_0, \varepsilon_0)$, $x_c(\varepsilon)$ is a fixed point
   of $T_\varepsilon$ at distance less than $r$ from $x^*$, and every fixed point of $T_\varepsilon$
   at distance less than $r$ from $x^*$ equals $x_c(\varepsilon)$;
3. if every complex eigenvalue of $J$ has modulus less than $1$, then for every
   $\varepsilon \in (-\varepsilon_0, \varepsilon_0)$ the point $x_c(\varepsilon)$ is locally
   asymptotically stable for $T_\varepsilon$: it is Lyapunov stable (for every $\eta > 0$ there is
   $\delta > 0$ such that every $y$ at distance less than $\delta$ from $x_c(\varepsilon)$ has all
   its iterates $T_\varepsilon^m(y)$, $m \ge 0$, at distance less than $\eta$ from
   $x_c(\varepsilon)$), and there is $\delta' > 0$ such that the iterates of every $y$ at distance
   less than $\delta'$ from $x_c(\varepsilon)$ converge to it;
4. if some complex eigenvalue of $J$ has modulus greater than $1$, then for every
   $\varepsilon \in (-\varepsilon_0, \varepsilon_0)$ the point $x_c(\varepsilon)$ is not Lyapunov
   stable for $T_\varepsilon$;
5. if every coordinate of $x^*$ is nonnegative and $v_i > 0$ for every $i$ with $x^*_i = 0$, then
   every coordinate of $x_c(\varepsilon)$ is positive for all sufficiently small $\varepsilon > 0$.

Source: S. Karlin and J. McGregor, *Application of method of small parameters to multi-niche
population genetic models*, Theoret. Population Biol. 3 (1972), 186–209, Section 1, p. 189,
credited for clauses 2 and 3 in the form of Principles I and II there (for parameters close to a
value at which no eigenvalue of the gradient matrix at a fixed point equals $1$, at most one fixed
point near each fixed point of the unperturbed map, and a locally stable one near each locally
stable one) and for the eigenvalue criterion stated there before Principle II (all eigenvalues of
modulus less than $1$ give local stability, and one of modulus greater than $1$ makes an interior
fixed point unstable), which clauses 3 and 4 use. The source does not prove clauses 1 and 5. -/
theorem_wanted karlin_mcgregor_small_parameter {n : ℕ}
    (T : ℝ → (Fin n → ℝ) → Fin n → ℝ) (xstar : Fin n → ℝ)
    (hT : ContDiffAt ℝ 1 (fun z : ℝ × (Fin n → ℝ) => T z.1 z.2) (0, xstar))
    (hfix : T 0 xstar = xstar)
    (hhyp : ∀ μ : ℂ,
      ((MetaMathlibExt.jacobianMatrix (T 0) xstar).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ →
        ‖μ‖ ≠ 1) :
    let eig : ℂ → Prop := fun μ =>
      ((MetaMathlibExt.jacobianMatrix (T 0) xstar).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ r : ℝ, 0 < r ∧ ∃ xc : ℝ → Fin n → ℝ, ∃ v : Fin n → ℝ,
      xc 0 = xstar ∧ ContinuousOn xc (Set.Ioo (-ε₀) ε₀) ∧ HasDerivAt xc v 0 ∧
      v - fderiv ℝ (T 0) xstar v = deriv (fun ε => T ε xstar) 0 ∧
      (∀ ε ∈ Set.Ioo (-ε₀) ε₀, T ε (xc ε) = xc ε ∧ dist (xc ε) xstar < r ∧
        ∀ y, dist y xstar < r → T ε y = y → y = xc ε) ∧
      ((∀ μ : ℂ, eig μ → ‖μ‖ < 1) →
        ∀ ε ∈ Set.Ioo (-ε₀) ε₀, IsLocallyAsymptoticallyStableOn (T ε) Set.univ (xc ε)) ∧
      ((∃ μ : ℂ, eig μ ∧ 1 < ‖μ‖) →
        ∀ ε ∈ Set.Ioo (-ε₀) ε₀, ¬ IsLyapunovStableOn (T ε) Set.univ (xc ε)) ∧
      ((∀ i, 0 ≤ xstar i) → (∀ i, xstar i = 0 → 0 < v i) →
        ∀ᶠ ε in 𝓝[>] 0, ∀ i, 0 < xc ε i)

/-! ## Clines in an environmental pocket -/

/-- **Critical pocket width for a stationary cline, as a statement to prove.**
Let $\sigma > 0$, $s > 0$, $\alpha > 0$ and $L \in \mathbb R$. On the line, let $g(x) = 1$ for
$|x| < L/2$ and $g(x) = -\alpha^2$ otherwise (for $L \le 0$ the pocket is empty and
$g \equiv -\alpha^2$), and let $\ell = \sigma/\sqrt s$. A *stationary cline* for
$(\sigma, s, \alpha, L)$ is a continuously differentiable $p : \mathbb R \to \mathbb R$ whose
derivative is differentiable at every $x$ with $|x| \ne L/2$, with

$$p''(x) = -\frac{2s}{\sigma^2}\,g(x)\,p(x)\big(1 - p(x)\big),$$

that is, $(\sigma^2/2)\,p'' + s\,g\,p(1-p) = 0$ away from the pocket edges $|x| = L/2$, with
$0 < p(x) < 1$ for every $x$ and $p(x) \to 0$ as $x \to -\infty$ and as $x \to +\infty$. Then:

1. a stationary cline exists if and only if $\sqrt 2 \arctan \alpha < L/\ell$, that is,
   $L > \sqrt 2\,\sigma \arctan(\alpha)/\sqrt s$;
2. there is at most one stationary cline;
3. every stationary cline is even and strictly decreasing on $[0, \infty)$;
4. $p$ is a stationary cline for $(\sigma, s, \alpha, L)$ if and only if $y \mapsto p(\ell y)$ is a
   stationary cline for $(1, 1, \alpha, L/\ell)$.

Source: T. Nagylaki, *Conditions for the existence of clines*, Genetics 80 (1975), 595–615,
abstract, p. 595, credited for the threshold in clause 1: if one allele is favored only in a
finite region, a cline cannot exist at all when migration is too strong or selection too weak.

Source: T. Nagylaki, L. Su, I. Alevy and T. F. Dupont, *Clines with partial panmixia in an
environmental pocket*, Theoret. Population Biol. 95 (2014), 24–32, abstract, p. 24, credited for
the form of clause 1: in an isotropic environmental pocket a cline is maintained if and only if
the scaled radius of the pocket exceeds a critical value, given by an explicit formula in one
dimension for a step environment without dominance.

Source: M. Slatkin, *Gene flow and selection in a cline*, Genetics 75 (1973), 733–756, abstract,
p. 733, credited for the length scale $\ell$ in clause 4: there is a characteristic length of
variation of gene frequencies, and the population cannot respond to environmental changes over
distances shorter than it; a pocket in the environment is among the patterns considered.

Source: R. Bürger, *Migration-selection models in population genetics*, lecture notes, University
of Vienna, version of January 16, 2017, Section 7.3.1, the text after eq. (7.29), credited for
$\ell = \sigma/\sqrt s$, which the notes call the critical length of the cline after Slatkin
(1973). The sources do not prove the value $\sqrt 2 \arctan \alpha$ of the threshold or clauses 2
and 3. -/
theorem_wanted nagylaki_critical_pocket_size
    (σ s α L : ℝ) (hσ : 0 < σ) (hs : 0 < s) (hα : 0 < α) :
    let g : ℝ → ℝ → ℝ → ℝ := fun a l x => if |x| < l / 2 then 1 else -a ^ 2
    let ell : ℝ → ℝ → ℝ := fun σ₁ s₁ => σ₁ / Real.sqrt s₁
    let IsCline : ℝ → ℝ → ℝ → ℝ → (ℝ → ℝ) → Prop := fun σ₁ s₁ a l p =>
      ContDiff ℝ 1 p ∧
        (∀ x, |x| ≠ l / 2 →
          HasDerivAt (deriv p) (-(2 * s₁ / σ₁ ^ 2) * g a l x * p x * (1 - p x)) x) ∧
        (∀ x, 0 < p x ∧ p x < 1) ∧ Tendsto p atBot (𝓝 0) ∧ Tendsto p atTop (𝓝 0)
    ((∃ p, IsCline σ s α L p) ↔ Real.sqrt 2 * Real.arctan α < L / ell σ s) ∧
    (∀ p q, IsCline σ s α L p → IsCline σ s α L q → p = q) ∧
    (∀ p, IsCline σ s α L p → (∀ x, p (-x) = p x) ∧ StrictAntiOn p (Set.Ici 0)) ∧
    (∀ p, IsCline σ s α L p ↔ IsCline 1 1 α (L / ell σ s) (fun y => p (ell σ s * y)))

/-! ## Clines under heterozygote disadvantage -/

/-- **Width of the stationary cline under heterozygote disadvantage, as a statement to prove.**
Let $\sigma > 0$ and $S > 0$. A *centered stationary cline* is a continuously differentiable
$p : \mathbb R \to \mathbb R$ whose derivative is differentiable everywhere, with

$$p''(x) = -\frac{2S}{\sigma^2}\,p(x)\big(1 - p(x)\big)\big(2p(x) - 1\big)$$

for every $x$, that is, $(\sigma^2/2)\,p'' + S\,p(1-p)(2p-1) = 0$, with $p(x) \to 0$ as
$x \to -\infty$, $p(x) \to 1$ as $x \to +\infty$, and $p(0) = 1/2$. Let

$$P(x) = \frac{1}{2}\Big(1 + \tanh\frac{x\sqrt S}{\sqrt 2\,\sigma}\Big), \qquad
w = \sigma\sqrt{8/S}.$$

Then:

1. a function is a centered stationary cline if and only if it equals $P$;
2. $P'(0) = 1/w$, and $P'(x) \le P'(0)$ for every $x$, so $w$ is the reciprocal of the maximal
   slope of $P$.

Source: R. Bürger, *Migration-selection models in population genetics*, lecture notes, University
of Vienna, version of January 16, 2017, Section 7.2, eqs. (7.20)–(7.22) and Theorem 7.1(1),
credited for clauses 1 and 2: for viabilities $1 + 2s$, $1 + s - h$, $1$ the equation (7.20) with
$s = 0$, in which $h$ plays the role of $S$, has the stationary solutions (7.21), whose width (7.22)
is the inverse of the maximal gradient, and Theorem 7.1(1) gives uniqueness of the monotone front up
to translation.

Source: N. H. Barton, *The dynamics of hybrid zones*, Heredity 43 (1979), 341–359, Section 2(v),
pp. 343–344, credited for the hyperbolic tangent equilibrium of this equation for heterozygote
viability $1 - s$ relative to the homozygotes, with an arbitrary center and a reference to Bazykin
(1969). The sources do not prove uniqueness among solutions that are not assumed
monotone. -/
theorem_wanted tension_zone_cline_width (σ S : ℝ) (hσ : 0 < σ) (hS : 0 < S) :
    let IsCline : (ℝ → ℝ) → Prop := fun p =>
      ContDiff ℝ 1 p ∧
        (∀ x, HasDerivAt (deriv p) (-(2 * S / σ ^ 2) * p x * (1 - p x) * (2 * p x - 1)) x) ∧
        Tendsto p atBot (𝓝 0) ∧ Tendsto p atTop (𝓝 1) ∧ p 0 = 1 / 2
    let prof : ℝ → ℝ := fun x => (1 + Real.tanh (x * Real.sqrt S / (Real.sqrt 2 * σ))) / 2
    let width : ℝ := σ * Real.sqrt (8 / S)
    (∀ p : ℝ → ℝ, IsCline p ↔ p = prof) ∧
    deriv prof 0 = 1 / width ∧
    ∀ x, deriv prof x ≤ deriv prof 0

/-- **Complete linkage reduces the $n$-locus model to one locus, as a statement to prove.**
Consider $n \ge 1$ linearly ordered loci $0, \dots, n-1$, each with two alleles, so that a
haplotype is a word $h \in \{0, 1\}^n$; write $\mathbf 1$ and $\mathbf 0$ for the two parental
haplotypes, with allele $1$ at every locus and allele $0$ at every locus. Let $0 < s < 1$. The
genotype with haplotypes $h, h'$ has fitness $\varphi(h, h') = (1 - s)^{k}$, where $k$ is the number
of loci at which $h$ and $h'$ differ. In meiosis with recombination rate $r$ between adjacent
loci, a pattern $c \in \{0, 1\}^n$ has probability $\pi_r(c) = \prod_{j=0}^{n-1} \pi_j$ with
$\pi_0 = 1/2$, $\pi_j = 1 - r$ if $c_j = c_{j-1}$ and $\pi_j = r$ otherwise ($j \ge 1$); the gamete
takes locus $j$ from $h$ if $c_j = 1$ and from $h'$ otherwise, and $\gamma_r(h, h'; g)$ is the total
probability of the patterns that give the gamete $g$. One generation of random union of gametes,
viability selection and meiosis sends real haplotype frequencies $x(h)$ to

$$x'(g) = \frac{\sum_{h, h'} x(h)\,x(h')\,\varphi(h, h')\,\gamma_r(h, h'; g)}
{\sum_{h, h'} x(h)\,x(h')\,\varphi(h, h')}.$$

Let $\sigma > 0$, let $S(t) = 1 - (1 - t)^n$ and $S = S(s)$, let $w(z) = \sigma\sqrt{8/z}$, and let

$$f(p) = \frac{p\,(Wp + 1 - p)}{Wp^2 + 2p(1-p) + W(1-p)^2}, \qquad W = (1 - s)^{-n},$$

be one generation at one locus whose two homozygotes have fitness $W$ relative to the
heterozygote. Then:

1. with $r = 0$, if $\sum_h x(h) = 1$ and $x(h) = 0$ for every $h \notin \{\mathbf 1, \mathbf 0\}$,
   then $x'(h) = 0$ for every $h \notin \{\mathbf 1, \mathbf 0\}$ and
   $x'(\mathbf 1) = f(x(\mathbf 1))$;
2. for every real $p$, $f(p) - p = S\,p(1-p)(2p-1)/\big(1 - 2S\,p(1-p)\big)$;
3. $s \le S$ and $ns\big(1 - (n-1)s/2\big) \le S \le ns$;
4. $w(ns) \le w(S) \le w(s)$, and $w(ns) = w(s)/\sqrt n$;
5. $S(t)/(nt) \to 1$ as $t \to 0^+$.

Source: N. H. Barton, *Multilocus clines*, Evolution 37 (1983), 454–471, abstract, p. 454, credited
for the comparison of the effective selection with the total selection $ns$: when selection is
stronger than recombination, $\theta = s/r > 1$, the effective selection on each locus is
comparable to $ns$.

Source: T. J. Firneno Jr, G. Semenov, E. B. Dopman, S. A. Taylor, E. L. Larson and Z. Gompert,
*Quantitative analyses of coupling in hybrid zones*, Cold Spring Harb. Perspect. Biol. 15 (2023),
a041434, introduction, second paragraph, credited for the fitness model: in Barton's model an
individual heterozygous at $n$ loci has fitness $(1 - s)^n$, with recombination rate $r$ between
neighboring loci.

Source: R. Bürger, *Migration-selection models in population genetics*, lecture notes, University
of Vienna, version of January 16, 2017, Section 7.2, eq. (7.22), credited for $w$ as the width of
the cline under heterozygote disadvantage. The sources do not prove clauses 1 to 5. -/
theorem_wanted barton_complete_linkage_congealing
    (σ s : ℝ) (n : ℕ) (hσ : 0 < σ) (hs0 : 0 < s) (hs1 : s < 1) (hn : 1 ≤ n) :
    let sel : ℝ → ℝ → ℝ → ℝ := fun a b p =>
      diploidSelect (![p, 1 - p] : Fin 2 → ℝ) ![![a, 1], ![1, b]] 0
    let fit : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun h₁ h₂ =>
      (1 - s) ^ (Finset.univ.filter fun i => h₁ i ≠ h₂ i).card
    let pat : ℝ → (Fin n → Bool) → ℝ := fun r c =>
      ∏ j : Fin n, if (j : ℕ) = 0 then 1 / 2 else
        if c j = c ⟨(j : ℕ) - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩ then 1 - r else r
    let gam : ℝ → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → ℝ := fun r h₁ h₂ g =>
      ∑ c : Fin n → Bool, if (fun i => if c i then h₁ i else h₂ i) = g then pat r c else 0
    let step : ℝ → ((Fin n → Bool) → ℝ) → (Fin n → Bool) → ℝ := fun r x g =>
      (∑ h₁, ∑ h₂, x h₁ * x h₂ * fit h₁ h₂ * gam r h₁ h₂ g) / diploidMeanFitness x fit
    let Seff : ℝ → ℝ := fun t => 1 - (1 - t) ^ n
    let width : ℝ → ℝ := fun z => σ * Real.sqrt (8 / z)
    (∀ x : (Fin n → Bool) → ℝ, ∑ h, x h = 1 →
      (∀ h, h ≠ (fun _ => true) → h ≠ (fun _ => false) → x h = 0) →
      (∀ h, h ≠ (fun _ => true) → h ≠ (fun _ => false) → step 0 x h = 0) ∧
      step 0 x (fun _ => true) =
        sel (1 / (1 - s) ^ n) (1 / (1 - s) ^ n) (x fun _ => true)) ∧
    (∀ p : ℝ,
      sel (1 / (1 - s) ^ n) (1 / (1 - s) ^ n) p - p =
        Seff s * p * (1 - p) * (2 * p - 1) / (1 - 2 * Seff s * p * (1 - p))) ∧
    s ≤ Seff s ∧
    n * s * (1 - (n - 1) * s / 2) ≤ Seff s ∧
    Seff s ≤ n * s ∧
    width (n * s) ≤ width (Seff s) ∧
    width (Seff s) ≤ width s ∧
    width (n * s) = width s / Real.sqrt n ∧
    Tendsto (fun t : ℝ => Seff t / (n * t)) (𝓝[>] 0) (𝓝 1)

/-- **Multiplicative underdominance preserves linkage equilibrium, as a statement to prove.**
Consider $n$ linearly ordered loci $0, \dots, n-1$, each with two alleles, so that a haplotype is a
word $h \in \{0, 1\}^n$. Let $0 < s < 1$ and let $r$ be any real number. The genotype with
haplotypes $h, h'$ has fitness $\varphi(h, h') = (1 - s)^{k}$, where $k$ is the number of loci at
which $h$ and $h'$ differ. A meiosis pattern $c \in \{0, 1\}^n$ has weight
$\pi_r(c) = \prod_{j=0}^{n-1} \pi_j$ with $\pi_0 = 1/2$, $\pi_j = 1 - r$ if $c_j = c_{j-1}$ and
$\pi_j = r$ otherwise ($j \ge 1$); the gamete takes locus $j$ from $h$ if $c_j = 1$ and from $h'$
otherwise, and $\gamma_r(h, h'; g)$ is the total weight of the patterns that give the gamete $g$.
One generation sends real haplotype frequencies $x(h)$ to

$$x'(g) = \frac{\sum_{h, h'} x(h)\,x(h')\,\varphi(h, h')\,\gamma_r(h, h'; g)}
{\sum_{h, h'} x(h)\,x(h')\,\varphi(h, h')}.$$

For real numbers $p_0, \dots, p_{n-1}$, the linkage-equilibrium frequencies are
$x_p(h) = \prod_i y_i$, where $y_i = p_i$ if $h_i = 1$ and $y_i = 1 - p_i$ if $h_i = 0$. Let

$$f(q) = \frac{q\,(Vq + 1 - q)}{Vq^2 + 2q(1-q) + V(1-q)^2}, \qquad V = \frac{1}{1 - s},$$

be one generation at one locus whose two homozygotes have fitness $V$ relative to the
heterozygote. Then:

1. for all real $p_0, \dots, p_{n-1}$, one generation sends $x_p$ to $x_{p'}$ with
   $p'_i = f(p_i)$ for every $i$;
2. for every real $q$, $f(q) - q = s\,q(1-q)(2q-1)/\big(1 - 2s\,q(1-q)\big)$.

Source: T. J. Firneno Jr, G. Semenov, E. B. Dopman, S. A. Taylor, E. L. Larson and Z. Gompert,
*Quantitative analyses of coupling in hybrid zones*, Cold Spring Harb. Perspect. Biol. 15 (2023),
a041434, introduction, second paragraph, credited for the fitness model: in the model of N. H.
Barton, *Multilocus clines*, Evolution 37 (1983), 454–471, an individual heterozygous at $n$ loci
has fitness $(1 - s)^n$. The source does not prove clauses 1 and 2. -/
theorem_wanted barton_linkage_equilibrium_independent_loci
    {n : ℕ} (s r : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    let sel : ℝ → ℝ → ℝ → ℝ := fun a b p =>
      diploidSelect (![p, 1 - p] : Fin 2 → ℝ) ![![a, 1], ![1, b]] 0
    let fit : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun h₁ h₂ =>
      (1 - s) ^ (Finset.univ.filter fun i => h₁ i ≠ h₂ i).card
    let pat : ℝ → (Fin n → Bool) → ℝ := fun ρ c =>
      ∏ j : Fin n, if (j : ℕ) = 0 then 1 / 2 else
        if c j = c ⟨(j : ℕ) - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩ then 1 - ρ else ρ
    let gam : ℝ → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → ℝ := fun ρ h₁ h₂ g =>
      ∑ c : Fin n → Bool, if (fun i => if c i then h₁ i else h₂ i) = g then pat ρ c else 0
    let step : ℝ → ((Fin n → Bool) → ℝ) → (Fin n → Bool) → ℝ := fun ρ x g =>
      (∑ h₁, ∑ h₂, x h₁ * x h₂ * fit h₁ h₂ * gam ρ h₁ h₂ g) / diploidMeanFitness x fit
    let linkEq : (Fin n → ℝ) → (Fin n → Bool) → ℝ := fun p h =>
      ∏ i, if h i then p i else 1 - p i
    (∀ p : Fin n → ℝ,
      step r (linkEq p) = linkEq (fun i => sel (1 / (1 - s)) (1 / (1 - s)) (p i))) ∧
    ∀ q : ℝ,
      sel (1 / (1 - s)) (1 / (1 - s)) q - q =
        s * q * (1 - q) * (2 * q - 1) / (1 - 2 * s * q * (1 - q))

end WantedExt.Biology.FluctuatingSpatialSelectionWanted
