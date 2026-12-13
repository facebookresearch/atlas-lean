# Univariate skew-polynomial Ore ring

An Ore skew-polynomial ring $R[\partial; \sigma, \delta]$ equips polynomials over a ring $R$ with non-commutative multiplication governed by $\partial a = \sigma(a) \partial + \delta(a)$ for an endomorphism $\sigma$ and a $\sigma$-derivation $\delta$.

Let $R$ be a unital associative ring, let $\sigma : R \to R$ be a unital ring endomorphism, and let $\delta : R \to R$ be a **left $\sigma$-derivation** on $R$, meaning $\delta$ is additive ($\delta(a + b) = \delta(a) + \delta(b)$) and satisfies the skewed Leibniz rule

$$
\delta(a b) = \sigma(a)\, \delta(b) + \delta(a)\, b \qquad \text{for all } a, b \in R.
$$

The **Ore skew-polynomial ring** $R[\partial; \sigma, \delta]$ is the free left $R$-module $\bigoplus_{k \ge 0} R\, \partial^k$ of finite sums $\sum_k a_k \partial^k$ (finitely supported sequences $\mathbb{N} \to R$), with the multiplication

$$
\Bigl(\sum_j a_j\, \partial^j\Bigr) \cdot Q = \sum_j a_j\, \theta^j(Q),
$$

where $\theta$ is the additive map with $\theta(b\, \partial^k) = \sigma(b)\, \partial^{k+1} + \delta(b)\, \partial^k$ for $b \in R$. Taking $Q = a \in R$ and the sum $\partial$ gives $\partial\, a = \theta(a) = \sigma(a)\, \partial + \delta(a)$.

## Sources

- Ø. Ore, "Theory of non-commutative polynomials," *Ann. of Math.* (2) 34 (1933), 480–508 (§1), <https://doi.org/10.2307/1968173>.
- M. Bronstein and M. Petkovšek, "An introduction to pseudo-linear algebra," *Theoret. Comput. Sci.* 157 (1996), 3–33 (§2, Definition 2.1), <https://doi.org/10.1016/0304-3975(95)00173-5>.
- F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate identities," *J. Symbolic Comput.* 26 (1998), 187–227 (§1.2, Definition 1.1 and the commutation rule (1.8), p. 194), <https://doi.org/10.1006/jsco.1998.0207>. Definition 1.1 is stated there for an integral domain of characteristic $0$, with the product defined by associativity from the commutation rule; the definition above, for any ring through the map $\theta$, is introduced here.
