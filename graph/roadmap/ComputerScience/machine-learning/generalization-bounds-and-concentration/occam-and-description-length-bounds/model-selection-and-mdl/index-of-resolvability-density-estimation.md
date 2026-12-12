# Index-of-resolvability risk bound for penalized minimum complexity density estimation

The minimum complexity density estimator with penalty $2L(q)\ln 2$, over a countable list with Kraft codelengths $L$, has expected squared Hellinger risk at most the index of resolvability $\min_q (D(p\|q) + 2L(q)\ln 2/n)$.

Let $X_1, \dots, X_n$ be i.i.d. with density $p$ with respect to a $\sigma$-finite measure, $\Gamma$ a countable list of densities and $L : \Gamma \to [0, \infty)$ codelengths with $\sum_{q \in \Gamma} 2^{-L(q)} \le 1$. Let $\hat p_n$ be any measurable minimizer (with a fixed tie-breaking rule) of the penalized criterion

$$
q \mapsto 2L(q)\ln 2 - \sum_{i=1}^{n}\ln q(X_i), \qquad q \in \Gamma,
$$

and define $R_n(p) = \inf_{q \in \Gamma}\big( D(p\,\|\,q) + \frac{2L(q)\ln 2}{n} \big)$, with $D$ the relative entropy (possibly $+\infty$).

**Theorem (index of resolvability; Barron-Cover).** With $d_H^2(p,q) = \int(\sqrt p - \sqrt q)^2$ and the Bhattacharyya divergence $d_{1/2}(p,q) = -2\ln\int\sqrt{pq}$,

$$
\mathbb{E}\, d_H^{2}(p, \hat p_n) \le \mathbb{E}\, d_{1/2}(p, \hat p_n) \le R_n(p) .
$$

In particular, if the list $\Gamma$ does not depend on $n$ and $p$ lies in its information closure, $\hat p_n \to p$ in Hellinger distance in mean. With the undoubled penalty $L(q)\ln 2$ the mean bound can fail when the list depends on $n$, so the factor $2$ (or another factor larger than one, with a different constant) is essential.

## Expansion

If $R_n(p) = \infty$ there is nothing to prove; otherwise compare below with a $q^\star$ such that $D(p\|q^\star) < \infty$. For every $q$, $\mathbb{E}_p\big[(q/p)^{1/2}(X^n)\big] = e^{-n d_{1/2}(p,q)/2}$, so the random variable $Z = \ln\sum_{q} 2^{-L(q)}(q/p)^{1/2}(X^n)e^{n d_{1/2}(p,q)/2}$, the sum over the $q$ with $\int\sqrt{pq} > 0$ (the others vanish almost surely on the sample, and $d_{1/2} = \infty$ for them), has $\mathbb{E}e^{Z} \le 1$ by Kraft, hence $\mathbb{E}Z \le 0$ by Jensen. Applying the definition of $Z$ at $q = \hat p_n$ and the minimizing property of $\hat p_n$ against any fixed $q^\star$ gives $\frac{n}{2}d_{1/2}(p, \hat p_n) \le L(q^\star)\ln 2 + \frac12\ln\frac{p}{q^\star}(X^n) + Z$; taking expectations yields $\mathbb{E}d_{1/2}(p, \hat p_n) \le D(p\|q^\star) + 2L(q^\star)\ln 2/n$, and $d_H^2 \le d_{1/2}$ since $-2\ln x \ge 2(1 - x)$. A good expansion adds pages for the likelihood-ratio affinity identity and the Kraft-weighted exponential moment.

## Depends on

- [Kraft's inequality for prefix codes](../../../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)
- [Minimum description length bound](../../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/minimum-description-length-bound.md)

## Proof depends on

- [Kraft's inequality for prefix codes](../../../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)
- [Minimum description length bound with description length in nats](../mdl-bound-with-length-in-nats.md)

## Sources

- Andrew R. Barron, Thomas M. Cover, *Minimum complexity density estimation*, IEEE Transactions on Information Theory 37(4) (1991), index of resolvability and convergence-rate results (Sections III-IV). <https://doi.org/10.1109/18.86996>
- Peter D. Grunwald, *The Minimum Description Length Principle*, MIT Press (2007), Chapter 15 (consistency and rates of two-part MDL density estimation via the index of resolvability). <https://doi.org/10.7551/mitpress/4643.001.0001>
