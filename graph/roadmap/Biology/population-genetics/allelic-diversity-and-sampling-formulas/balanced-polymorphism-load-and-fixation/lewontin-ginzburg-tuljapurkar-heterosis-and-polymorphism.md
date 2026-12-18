# Lewontin–Ginzburg–Tuljapurkar analysis of heterosis and multiallelic polymorphism

A stable polymorphism with all $n$ alleles under heterozygote advantage needs a positive interior equilibrium and a fitness matrix negative definite on the simplex directions; in their sampling ensembles, Lewontin, Ginzburg and Tuljapurkar found that the fraction of random heterotic matrices meeting this criterion falls rapidly with $n$.

Let a diploid locus have $n \ge 2$ alleles with symmetric positive fitness matrix $W = (w_{ij})$ and discrete-time viability selection $p_i' = p_i(Wp)_i/p^{\mathsf T}Wp$; heterozygote advantage means $w_{ij} > \max(w_{ii}, w_{jj})$ for $i \ne j$. In the authors' Monte Carlo study, fitnesses are drawn independently from specified distributions subject to heterozygote advantage.

**Theorem (Lewontin, Ginzburg and Tuljapurkar, 1978).** Under the hypotheses above, if the interior solution $\hat p$ of $W\hat p = \bar w\mathbf{1}$, $\sum\hat p_i = 1$, has all entries positive and $W$ is negative definite on $\{v : \sum_i v_i = 0\}$, then $\hat p$ is a locally asymptotically stable fully polymorphic equilibrium; and for the sampling ensembles studied by the authors the estimated probability

$$
P_n = \mathbb{P}\big(\hat p > 0 \ \text{and} \ W|_{\mathbf 1^\perp} \prec 0\big)
$$

decreases rapidly with $n$, being already small for $n$ around six to eight. The decline is a numerical finding for those ensembles, not a theorem for all distributions: ensembles concentrated near a structured heterotic matrix can give $P_n$ near one.

## Depends on

- [A viability matrix negative definite on the simplex directions gives a unique, locally stable multiallelic polymorphism](../../selection-theorems-and-social-evolution/baum-eagon-inequality-for-diploid-selection/multiallelic-stable-polymorphism-criterion.md)

## Proof depends on

- [A viability matrix negative definite on the simplex directions gives a unique, locally stable multiallelic polymorphism](../../selection-theorems-and-social-evolution/baum-eagon-inequality-for-diploid-selection/multiallelic-stable-polymorphism-criterion.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Viability selection with $n$ alleles and the stability criterion for a full polymorphism.
2. Sampling ensembles of heterotic fitness matrices used by the authors.
3. Monte Carlo estimates of $P_n$ and their decline with $n$.

## Sources

- [R. C. Lewontin, L. R. Ginzburg and S. D. Tuljapurkar, *Heterosis as an explanation for large amounts of genic polymorphism*, Genetics 88 (1978), 149–169](https://doi.org/10.1093/genetics/88.1.149)
