# Empirical root measure of a polynomial

**Definition (Eremenko and Fryntov, §1, p. 2, first full paragraph).** Let $P\in\mathbb R[X]$ have degree $d\ge 1$. Its empirical root measure is the probability measure on $\mathbb C$ defined by

$$
\mu_P=\frac{1}{d}\sum_{\substack{\zeta\in\mathbb C\\P(\zeta)=0}}m_P(\zeta)\,\delta_\zeta.
$$

The sum runs over distinct complex roots, including the origin if it is a root. Here $m_P(\zeta)$ is the multiplicity of $\zeta$, and $\delta_\zeta$ is the unit point mass at $\zeta$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Sources

- A. Eremenko and A. Fryntov, [*Remarks on the Obrechkoff inequality*](https://doi.org/10.1090/proc/12738), *Proceedings of the American Mathematical Society* **144** (2016), no. 2, 703–707. [arXiv:1409.4849v1](https://arxiv.org/abs/1409.4849v1), §1, p. 2, first full paragraph.
