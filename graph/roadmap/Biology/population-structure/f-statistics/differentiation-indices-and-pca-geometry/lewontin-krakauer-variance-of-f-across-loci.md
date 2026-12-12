# Lewontin-Krakauer distribution of F across neutral loci

In the small-drift regime with independent, equal-sized populations and polymorphic ancestral loci, $(n-1)F_l/F$ is asymptotically chi-square with $n-1$ degrees of freedom, so the limit law of $F_l/F$ has variance $2/(n-1)$.

Let $n \ge 2$ populations derive from a common ancestral population and evolve independently as Wright-Fisher populations of $N$ diploids for $t = t_N \ge 1$ generations, without mutation or migration, and let $F = 1 - (1 - 1/(2N))^t$, so that a locus with ancestral frequency $p_0$ satisfies $\mathbb E[(p_i - p_0)^2] = p_0(1-p_0)F$. For a neutral biallelic locus $l$ with population frequencies $p_{l1},\dots,p_{ln}$, mean $\bar p_l$ and sample variance $s_l^2$, set $F_l = s_l^2/(\bar p_l(1-\bar p_l))$, defined when $0 \lt \bar p_l \lt 1$.

**Theorem (Lewontin and Krakauer, 1973; Nei and Maruyama, 1975).** Let $N \to \infty$ and $t/N \to 0$, so that $F \to 0$, with the ancestral frequency fixed in $(0,1)$. Then $P(0 \lt \bar p_l \lt 1) \to 1$ and

$$
\frac{(n-1)\,F_l}{F} \xrightarrow{\ d\ } \chi^2_{n-1},
$$

so the limit law of $F_l/F$ has variance $2/(n-1)$; convergence of $\operatorname{Var}(F_l)/F^2$ itself would need uniform integrability and is not claimed. Statistics of distinct loci are independent, with this common limit law, only under the additional assumption that the loci are unlinked and drift independently. Lewontin and Krakauer proposed heterogeneity of $F_l$ beyond this level as a test of neutrality; Nei and Maruyama showed that the approximation needs independent population histories with equal sizes and small $F$, and that correlated or unequal drift inflates the variance ratio. For non-small $F$ some loci fix in all populations and $F_l$ is undefined, so any test must condition on polymorphism.

## Depends on

- [Fixation index of equally weighted subpopulations](../../wright-s-f-statistics/fst.md)
- [Geometric decay of heterozygosity under Wright–Fisher drift](../../../population-genetics/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)

## Proof depends on

- [Chi-squared law of the residual quadratic form](../../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/has-law-dot-product-residual-matrix.md)
- [Lindeberg–Feller central limit theorem](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Independent Wright-Fisher drift in $n$ populations and the identity $\mathbb E[(p_i - p_0)^2] = p_0(1-p_0)F$.
2. The Gaussian limit of $(p_i - p_0)/\sqrt{Fp_0(1-p_0)}$ in the small-drift regime, independence across populations, and $\bar p_l \to p_0$.
3. The chi-square law of the sample variance of independent Gaussian variables, Slutsky's lemma for the denominator, and the effects of correlated or unequal drift.

## Sources

- [Lewontin and Krakauer, *Distribution of gene frequency as a test of the theory of the selective neutrality of polymorphisms*, Genetics (1973)](https://doi.org/10.1093/genetics/74.1.175)
- [Nei and Maruyama, *Lewontin-Krakauer test for neutral genes*, Genetics (1975)](https://doi.org/10.1093/genetics/80.2.395)
