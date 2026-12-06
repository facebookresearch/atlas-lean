# Barlow redundancy reduction and factorial sensory codes

Total correlation (multi-information) defines the statistical redundancy of a neural population response as the Kullback–Leibler divergence from its joint law to the product of its marginals, with zero redundancy defining a factorial code.

**Definition.** Let $Y = (Y_1, \dots, Y_N)$ ($N \ge 1$) be a random neural population response vector with joint probability distribution $P_Y$ and marginal distributions $P_{Y_1}, \dots, P_{Y_N}$. The *total correlation* (or *multi-information* / *redundancy*) of $Y$ is the Kullback–Leibler divergence from the joint law to the product of its marginals:

$$
R(Y) = D_{\mathrm{KL}}\!\left(P_Y \,\Big\|\, \bigotimes_{i=1}^N P_{Y_i}\right) \in [0, \infty].
$$

When $Y$ has finite discrete Shannon entropies (or finite differential entropies with respect to product Lebesgue measure), this equals

$$
R(Y) = \sum_{i=1}^N H(Y_i) - H(Y_1, \dots, Y_N) \ge 0.
$$

A neural representation $Y$ is a *factorial code* if $R(Y) = 0$, which by nonnegativity and strict positivity of Kullback–Leibler divergence holds if and only if $Y_1, \dots, Y_N$ are mutually independent.

**Boundary case.** For $N = 1$, $R(Y_1) = 0$ identically. For $N = 2$, $R(Y_1, Y_2)$ coincides with the mutual information $I(Y_1; Y_2)$.

## Depends on

- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

None.

## Sources

- H. B. Barlow, "Possible principles underlying the transformations of sensory messages," in *Sensory Communication*, ed. W. A. Rosenblith, MIT Press, 1961, pp. 217–234. <https://doi.org/10.7551/mitpress/9780262518420.003.0013>
- H. B. Barlow, "Unsupervised learning," *Neural Computation* 1(3) (1989), 295–311. <https://doi.org/10.1162/neco.1989.1.3.295>
- S. Watanabe, "Information theoretical analysis of multivariate correlation," *IBM Journal of Research and Development* 4(1) (1960), 66–82. <https://doi.org/10.1147/rd.41.0066>
