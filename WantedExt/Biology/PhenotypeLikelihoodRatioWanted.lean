/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Diagnostics.BinaryObservation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace WantedExt.Biology.PhenotypeLikelihoodRatioWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.Diagnostics.BinaryObservation

/-- The real conditional probability `(μ[|B]).real A`: `μ(A ∩ B) / μ(B)` when `0 < μ(B) < ∞`, and
`0` when `μ(B) = 0` or `μ(B) = ∞`. -/
noncomputable def conditionalProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : Set Ω) : ℝ := (μ[|B]).real A

/-- The likelihood ratio `P(A | D) / P(A | Dᶜ)` of the event `A` for `D` (with `x / 0 = 0`). -/
noncomputable def likelihoodRatio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D A : Set Ω) : ℝ :=
  conditionalProbability μ A D / conditionalProbability μ A Dᶜ

/-- The PPV `ppv (p, a, 1 - b)` of prior `p` and likelihoods `a` (with the disease) and `b`
(without it), with `x / 0 = 0`. -/
noncomputable def rankingScore (p a b : ℝ) : ℝ := ppv (p, a, 1 - b)

/-- The ranking score in closed form: for all real `p`, `a`, `b`,
`rankingScore p a b = p * a / (p * a + (1 - p) * b)` (with `x / 0 = 0`). -/
theorem rankingScore_eq (p a b : ℝ) :
    rankingScore p a b = p * a / (p * a + (1 - p) * b) := by
  simpa only [rankingScore, sub_sub_cancel] using ppv_eq (p, a, 1 - b)

/-- The recorded frequency `x` when `f h = some x`, and the default `1` when none is recorded. -/
def frequency {H : Type*} (f : H → Option ℝ) (h : H) : ℝ := (f h).getD 1

/-- The annotated terms `j ∈ annot` with `h ∈ anc j` (the annotated descendants of `h` when
`anc j` is the set of ancestors of `j`). -/
noncomputable def descendants {H : Type*} (annot : Finset H)
    (anc : H → Set H) (h : H) : Finset H := by
  classical
  exact annot.filter (fun j => h ∈ anc j)

/-- The annotated terms `j ∈ annot` having `h` among their children (`h ∈ child j`). -/
def parents {H : Type*} [DecidableEq H] (annot : Finset H)
    (child : H → Finset H) (h : H) : Finset H :=
  annot.filter (fun j => h ∈ child j)

/-- Maximum frequency on a nonempty finite collection of qualifying annotations. -/
noncomputable def maximumFrequency {H : Type*} (s : Finset H) (f : H → Option ℝ)
    (hs : s.Nonempty) : ℝ := s.sup' hs (frequency f)

/-- The average `(1/|database|) Σ_{d ∈ database} a d h` of the values `a d h`, and `0` for an
empty database. -/
noncomputable def background {H C : Type*} (database : Finset C)
    (a : C → H → ℝ) (h : H) : ℝ := (∑ d ∈ database, a d h) / database.card

/-- **Likelihood ratios and posttest probability for ontology-coded phenotypes.** For a disease $D$
and a test result $x$, events of a probability space, the likelihood ratio is

$$\mathrm{LR}(x) = \frac{\Pr(x \mid D)}{\Pr(x \mid \neg D)},$$

with the convention $a/0 = 0$ here and below. If $\Pr(\neg D) > 0$, then
$\mathrm{LR}(x) = \Pr(x \mid D)/(1 - \Pr(\neg x \mid \neg D))$, that is, sensitivity over
$1 - \text{specificity}$ for a positive result. If $\Pr(x \mid \neg D) > 0$ and $\Pr(x) > 0$, then
with pretest probability $p = \Pr(D)$ the [posttest probability](ppv-eq.md) is

$$\Pr(D \mid x) = \frac{p\, \mathrm{LR}(x)}{(1 - p) + p\, \mathrm{LR}(x)},$$

that is, posttest odds equal pretest odds times $\mathrm{LR}(x)$. For results $x_1, \dots, x_n$
that are conditionally independent given $D$ and given $\neg D$, the probability of observing all
of them given $D$, and given $\neg D$, is the product of the single probabilities, and
$\mathrm{LR}(x_1 \cap \dots \cap x_n) = \prod_{i=1}^n \mathrm{LR}(x_i)$.

**Other diseases.** Let each patient carry a disease label that lies almost surely in a finite
database of diseases containing $D$, with measurable label and phenotype events. If
$\Pr(\text{label} \ne D) > 0$, then for every phenotype $h$

$$\Pr(h \mid \neg D) = \sum_{E \ne D} \Pr(h \mid E)\, \Pr(E \mid \neg D),$$

the sum over the other diseases $E$ of the database.

**Phenotype terms.** In a phenotype ontology (a directed acyclic graph of terms with ancestor sets
$\operatorname{anc}(h)$ and child sets $\operatorname{child}(h)$), let $\operatorname{annot}(D)$ be
the terms annotating $D$, and let $f_j^D \in [0, 1]$ be the frequency of term $h_j$ in $D$
(default $1$ if unknown). The numerator $\Pr(h_i \mid D) \in [0, 1]$ of
$\mathrm{LR}(h_i) = \Pr(h_i \mid D)/\Pr(h_i \mid \neg D)$ is defined case by case. Three of the
cases, which apply in this order: the first when $h_i \in \operatorname{annot}(D)$; the second when
$h_i \notin \operatorname{annot}(D)$ and $h_i$ is an ancestor of some annotating term; the third
when neither holds and $h_i$ is a direct child of some annotating term.

-  if $h_i \in \operatorname{annot}(D)$: $\Pr(h_i \mid D) = f_i^D$;
-  if $h_i$ is an ancestor of annotating terms: $\Pr(h_i \mid D) =$
  $\max\{ f_j^D : h_i \in \operatorname{anc}(h_j),\ h_j \in \operatorname{annot}(D) \}$, by the
  true-path rule;
-  if $h_i$ is a direct child of annotating terms: for some annotating $h_j$ with
  $h_i \in \operatorname{child}(h_j)$, $\Pr(h_i \mid D) = |\operatorname{child}(h_j)|^{-1}$
  $\max\{ f_k^D : h_i \in \operatorname{child}(h_k),\ h_k \in \operatorname{annot}(D) \}$, a
  penalized partial match.

The source approximates the denominator $\Pr(h_i \mid \neg D)$ by the background frequency
$\bar a(h_i)$, the mean of the numerators for $h_i$ over all diseases of the database, $D$
included: for a database of $K$ diseases, $K\,\bar a(h)$ is the numerator for $D$ plus $K - 1$
times the mean over the other diseases. It combines the phenotype likelihood ratios by
multiplication: for $p \in [0, 1]$ and terms $h_1, \dots, h_n$ with $\bar a(h_i) > 0$, the ranking
score

$$\frac{p \prod_i r_i}{(1 - p) + p \prod_i r_i},\qquad r_i = \frac{\Pr(h_i \mid D)}{\bar a(h_i)},$$

lies in $[0, 1]$, and the factor $r_i$ is the contribution of the observed abnormality $h_i$: the
product is $r_i$ times the product of the other factors.

Multiplying treats the terms as conditionally independent given $D$ and given $\neg D$; without
that, the score need not equal the posttest probability. In a four-point model with
$\Pr(D) = 1/2$, $\Pr(A \mid D) = 3/4$, $\Pr(A \mid \neg D) = 1/4$ and $\Pr(A) > 0$, in which a
term $A$ is observed twice (so $A$ is not conditionally independent of itself given $D$, nor given
$\neg D$), $\Pr(D \mid A \cap A) = 3/4$, while the score with numerator $(3/4)^2$ is $9/10$ with
the exact denominator $(1/4)^2$ and $9/13$ with the background denominator
$\big((3/4 + 1/4)/2\big)^2$.

Source: P. N. Robinson, V. Ravanmehr, J. O. B. Jacobsen et al., *Interpretable clinical genomics
with a likelihood ratio paradigm*, Am. J. Hum. Genet. 107 (2020), 403–417,
<https://doi.org/10.1016/j.ajhg.2020.06.021>, PMCID PMC7477017, Material and Methods: Equations 1–4
(likelihood ratio, multiple tests, posttest probability), Equation 5 (phenotype LR), Equations 6–7
(ancestor and child cases), Equations 8–9 (background denominator and combination of likelihood
ratios) and the Limitations section of the Discussion (both approximations). -/
public theorem_wanted likelihoodRatio_posttest_and_phenotype_scores
    {Ω ι H C : Type*} [MeasurableSpace Ω] [DecidableEq ι] [DecidableEq H]
    [DecidableEq C] :
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (D A : Set Ω)
      (hD : MeasurableSet D) (hA : MeasurableSet A),
      likelihoodRatio μ D A = conditionalProbability μ A D /
        conditionalProbability μ A Dᶜ ∧
      (0 < μ.real Dᶜ →
        likelihoodRatio μ D A = conditionalProbability μ A D /
          (1 - conditionalProbability μ Aᶜ Dᶜ)) ∧
      (0 < conditionalProbability μ A Dᶜ → 0 < μ.real A →
        conditionalProbability μ D A =
          rankingScore (μ.real D) (conditionalProbability μ A D)
            (conditionalProbability μ A Dᶜ) ∧
        conditionalProbability μ D A =
          μ.real D * likelihoodRatio μ D A /
            ((1 - μ.real D) + μ.real D * likelihoodRatio μ D A) ∧
        conditionalProbability μ D A / (1 - conditionalProbability μ D A) =
          (μ.real D / (1 - μ.real D)) * likelihoodRatio μ D A)) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Set Ω) (x : ι → Set Ω)
      (s : Finset ι) (hD : MeasurableSet D)
      (hx : ∀ i ∈ s, MeasurableSet (x i))
      (hIndD : iIndepSet (fun i : s => x i) μ[|D])
      (hIndNotD : iIndepSet (fun i : s => x i) μ[|Dᶜ]),
      conditionalProbability μ (⋂ i ∈ s, x i) D =
        ∏ i ∈ s, conditionalProbability μ (x i) D ∧
      conditionalProbability μ (⋂ i ∈ s, x i) Dᶜ =
        ∏ i ∈ s, conditionalProbability μ (x i) Dᶜ ∧
      likelihoodRatio μ D (⋂ i ∈ s, x i) = ∏ i ∈ s, likelihoodRatio μ D (x i)) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (database : Finset C)
      (label : Ω → C) (event : H → Set Ω) (d : C)
      (hd : d ∈ database) (hlabel : ∀ e ∈ database, MeasurableSet {ω | label ω = e})
      (hsupport : μ {ω | label ω ∉ database} = 0)
      (hevent : ∀ h, MeasurableSet (event h))
      (hnotD : 0 < μ.real {ω | label ω ≠ d}),
      ∀ h,
        conditionalProbability μ (event h) {ω | label ω ≠ d} =
          ∑ e ∈ database.erase d,
            conditionalProbability μ (event h) {ω | label ω = e} *
              conditionalProbability μ {ω | label ω = e} {ω | label ω ≠ d}) ∧
    (∀ (database : Finset C) (annot : C → Finset H) (anc : H → Set H)
      (child : H → Finset H) (f : C → H → Option ℝ) (a : C → H → ℝ)
      (hanc : ∀ h j, h ∈ anc j ↔
        Relation.TransGen (fun u v => v ∈ child u) h j)
      (hdag : ∀ h, ¬ Relation.TransGen (fun u v => v ∈ child u) h h)
      (hf : ∀ d ∈ database, ∀ h, frequency (f d) h ∈ Icc (0 : ℝ) 1)
      (ha : ∀ d ∈ database, ∀ h, a d h ∈ Icc (0 : ℝ) 1)
      (hDirect : ∀ d ∈ database, ∀ h ∈ annot d, a d h = frequency (f d) h)
      (hAncestor : ∀ d ∈ database, ∀ h, h ∉ annot d →
        ∀ hs : (descendants (annot d) anc h).Nonempty,
          a d h = maximumFrequency (descendants (annot d) anc h) (f d) hs)
      (hChild : ∀ d ∈ database, ∀ h, h ∉ annot d →
        descendants (annot d) anc h = ∅ →
        ∀ hs : (parents (annot d) child h).Nonempty,
          ∃ j ∈ parents (annot d) child h,
            a d h = ((child j).card : ℝ)⁻¹ *
              maximumFrequency (parents (annot d) child h) (f d) hs),
      (∀ d ∈ database, ∀ h ∈ annot d,
        (f d h = none → a d h = 1) ∧
        ∀ b : ℝ, a d h / b = frequency (f d) h / b) ∧
      (∀ d ∈ database, ∀ h, h ∉ annot d →
        ∀ hs : (descendants (annot d) anc h).Nonempty,
          ∃ j ∈ descendants (annot d) anc h,
            a d h = frequency (f d) j ∧
            ∀ k ∈ descendants (annot d) anc h, frequency (f d) k ≤ a d h) ∧
      (∀ d ∈ database, ∀ h, h ∉ annot d →
        descendants (annot d) anc h = ∅ →
        ∀ hs : (parents (annot d) child h).Nonempty,
          ∃ j ∈ parents (annot d) child h,
            0 < (child j).card ∧
            ∀ b : ℝ, a d h / b =
              (((child j).card : ℝ)⁻¹ *
                maximumFrequency (parents (annot d) child h) (f d) hs) / b) ∧
      (∀ d ∈ database, ∀ h,
        (database.card : ℝ) * background database a h =
          a d h + ((database.erase d).card : ℝ) * background (database.erase d) a h) ∧
      (∀ (s : Finset ι) (h : ι → H) (d : C), d ∈ database →
        ∀ (p : ℝ), p ∈ Icc (0 : ℝ) 1 →
        (∀ i ∈ s, 0 < background database a (h i)) →
        rankingScore p (∏ i ∈ s, a d (h i))
            (∏ i ∈ s, background database a (h i)) =
          p * (∏ i ∈ s, a d (h i) / background database a (h i)) /
            ((1 - p) + p * (∏ i ∈ s, a d (h i) / background database a (h i))) ∧
        rankingScore p (∏ i ∈ s, a d (h i))
            (∏ i ∈ s, background database a (h i)) ∈ Icc (0 : ℝ) 1 ∧
        ∀ i ∈ s,
          (∏ k ∈ s, a d (h k) / background database a (h k)) =
            (a d (h i) / background database a (h i)) *
              ∏ k ∈ s.erase i, a d (h k) / background database a (h k))) ∧
    (∃ (ν : Measure (Fin 4)), IsProbabilityMeasure ν ∧
      ∃ (D A : Set (Fin 4)), MeasurableSet D ∧ MeasurableSet A ∧
        ν.real D = 1 / 2 ∧ 0 < ν.real A ∧
        conditionalProbability ν A D = 3 / 4 ∧
        conditionalProbability ν A Dᶜ = 1 / 4 ∧
        conditionalProbability ν D (A ∩ A) = 3 / 4 ∧
        ¬ iIndepSet (fun _ : Fin 2 => A) ν[|D] ∧
        ¬ iIndepSet (fun _ : Fin 2 => A) ν[|Dᶜ] ∧
        rankingScore (ν.real D) ((3 / 4) ^ 2) ((1 / 4) ^ 2) = 9 / 10 ∧
        rankingScore (ν.real D) ((3 / 4) ^ 2) (((3 / 4 + 1 / 4) / 2) ^ 2) =
          9 / 13 ∧
        rankingScore (ν.real D) ((3 / 4) ^ 2) ((1 / 4) ^ 2) ≠
          conditionalProbability ν D (A ∩ A) ∧
        rankingScore (ν.real D) ((3 / 4) ^ 2) (((3 / 4 + 1 / 4) / 2) ^ 2) ≠
          conditionalProbability ν D (A ∩ A))

end WantedExt.Biology.PhenotypeLikelihoodRatioWanted
