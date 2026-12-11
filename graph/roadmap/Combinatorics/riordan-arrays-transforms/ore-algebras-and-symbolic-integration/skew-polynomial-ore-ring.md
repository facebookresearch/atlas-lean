# Univariate skew-polynomial Ore ring

An Ore skew-polynomial ring $R[\partial; \sigma, \delta]$ equips polynomials over a ring $R$ with non-commutative multiplication governed by $\partial a = \sigma(a) \partial + \delta(a)$ for an endomorphism $\sigma$ and a $\sigma$-derivation $\delta$.

Let $R$ be a unital associative ring, let $\sigma : R \to R$ be a unital ring endomorphism, and let $\delta : R \to R$ be a **left $\sigma$-derivation** on $R$, meaning $\delta$ is additive ($\delta(a + b) = \delta(a) + \delta(b)$) and satisfies the skewed Leibniz rule

$$
\delta(a b) = \sigma(a)\, \delta(b) + \delta(a)\, b \qquad \text{for all } a, b \in R.
$$

The **Ore skew-polynomial ring** $R[\partial; \sigma, \delta]$ is the free left $R$-module $\bigoplus_{k \ge 0} R\, \partial^k$ equipped with the unique associative unital ring multiplication extending multiplication in $R$ and the commutation relation

$$
\partial\, a = \sigma(a)\, \partial + \delta(a) \qquad \text{for all } a \in R.
$$

When $R$ is a domain and $\sigma$ is injective, $R[\partial; \sigma, \delta]$ is a domain and $\deg(P Q) = \deg P + \deg Q$ for all nonzero $P, Q$. Specializing $(\sigma, \delta)$ recovers differential operators ($\sigma = \mathrm{id}$, $\delta = D_x$), shift operators ($\sigma(x) = x + 1$, $\delta = 0$), forward-difference operators ($\sigma(x) = x + 1$, $\delta(f) = f(x + 1) - f(x)$), and $q$-dilation operators ($\sigma(x) = q x$, $\delta = 0$).

## Depends on

None.

## Proof depends on

None.

## Sources

- Ø. Ore, "Theory of non-commutative polynomials," *Ann. of Math.* (2) 34 (1933), 480–508 (§1), <https://doi.org/10.2307/1968173>.
- M. Bronstein and M. Petkovšek, "An introduction to pseudo-linear algebra," *Theoret. Comput. Sci.* 157 (1996), 3–33 (§2, Definition 2.1), <https://doi.org/10.1016/0304-3975(95)00173-5>.
- F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate identities," *J. Symbolic Comput.* 26 (1998), 187–227 (§1.2), <https://doi.org/10.1006/jsco.1998.0207>.
