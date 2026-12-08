# Likelihood ratios and posttest probability for ontology-coded phenotypes

For a disease $D$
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

## Sources

- P. N. Robinson, V. Ravanmehr, J. O. B. Jacobsen et al., *Interpretable clinical genomics with a likelihood ratio paradigm*, Am. J. Hum. Genet. 107 (2020), 403–417, <https://doi.org/10.1016/j.ajhg.2020.06.021>, PMCID PMC7477017, Material and Methods: Equations 1–4 (likelihood ratio, multiple tests, posttest probability), Equation 5 (phenotype LR), Equations 6–7 (ancestor and child cases), Equations 8–9 (background denominator and combination of likelihood ratios) and the Limitations section of the Discussion (both approximations).
