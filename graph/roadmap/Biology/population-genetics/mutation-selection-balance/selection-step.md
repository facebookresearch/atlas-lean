# Mutation–selection model

For real numbers $p_i, q_i$, a real fitness vector $\gamma$
indexed by the $2^\ell$ genotypes, and a real vector $\pi$ indexed by the genotypes, one
generation of the mutation–selection model sends $\pi$ to

$$\frac{\pi T I_\gamma}{\gamma \cdot \pi T}, \qquad\text{that is,}\qquad
y \mapsto \frac{(\pi T)(y)\, \gamma(y)}{\sum_z \gamma(z)\, (\pi T)(z)},$$

where $T$ is the mutation matrix (`mutationMatrix`) and $I_\gamma = \mathrm{diag}(\gamma)$ (with
a quotient by $0$ read as $0$). Mutation acts first, then each genotype is reweighted by its
fitness and the result is normalized. When $\pi$ is the genotype distribution of the population,
$0 < p_i, q_i < 1$ and every $\gamma(y) > 0$, the image is the distribution one generation later.

## Sources

- C. D. Bayliss, C. Fallaize, R. Howitt and M. V. Tretyakov, "Mutation and Selection in Bacteria: Modelling and Calibration", Bulletin of Mathematical Biology 81 (2019), 639–675, numbering as in arXiv:1803.01767v2, eq. (2.19), p. 9, and the definition of the mutation–selection model, p. 10, which takes every $\gamma(y) \ge 1$.
