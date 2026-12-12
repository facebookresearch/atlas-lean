# Lubotzky–Phillips–Sarnak (LPS) Ramanujan Cayley graphs

For distinct primes $p, q \equiv 1 \pmod{4}$ with $p$ a quadratic residue modulo $q$, the Lubotzky–Phillips–Sarnak $(p+1)$-regular Cayley graph $X^{p, q}$ on $\mathrm{PSL}_2(\mathbb{F}_q)$ is an explicit Ramanujan graph: every nontrivial adjacency eigenvalue satisfies $|\lambda| \le 2\sqrt{p}$.

Let $p$ and $q$ be distinct odd primes with $p \equiv q \equiv 1 \pmod{4}$ and Legendre symbol $\left(\frac{p}{q}\right) = 1$ (if $\left(\frac{p}{q}\right) = -1$, replace $\mathrm{PSL}_2(\mathbb{F}_q)$ by $\mathrm{PGL}_2(\mathbb{F}_q)$ to obtain a bipartite Ramanujan graph). By Jacobi's four-square theorem, there are precisely $p + 1$ integer quadruples $(a_0, a_1, a_2, a_3) \in \mathbb{Z}^4$ satisfying

$$
a_0^2 + a_1^2 + a_2^2 + a_3^2 = p, \qquad a_0 > 0 \text{ odd}, \quad a_1, a_2, a_3 \text{ even}.
$$

Choosing $i \in \mathbb{F}_q$ with $i^2 = -1$ and mapping each quadruple to the projective matrix

$$
\alpha = \begin{pmatrix} a_0 + i a_1 & a_2 + i a_3 \\ -a_2 + i a_3 & a_0 - i a_1 \end{pmatrix} \in \mathrm{PSL}_2(\mathbb{F}_q)
$$

produces a symmetric generating set $S_{p, q}$ of size $p + 1$. The **Lubotzky–Phillips–Sarnak (LPS) graph** $X^{p, q} = \operatorname{Cay}(\mathrm{PSL}_2(\mathbb{F}_q), S_{p, q})$ is a connected, $(p+1)$-regular, non-bipartite graph on $n = q(q^2 - 1)/2$ vertices that satisfies the **Ramanujan spectral bound**: every adjacency eigenvalue $\lambda \neq p + 1$ obeys

$$
|\lambda| \le 2\sqrt{p},
$$

and its girth satisfies $\operatorname{girth}(X^{p, q}) \ge 2 \log_p q$.

## Depends on

- [Cayley-graph cryptographic hash function](cayley-graph-hash-function.md)

## Proof depends on

- [Cayley-graph cryptographic hash function](cayley-graph-hash-function.md)

## Expansion

Break down into: (1) identification of the $(p+1)$ integer quaternions of norm $p$ with generators of a free group acting simply transitively on the $(p+1)$-regular Bruhat–Tits tree of $\mathrm{PGL}_2(\mathbb{Q}_p)$; (2) quotient by the principal congruence subgroup $\Gamma(2q)$ producing $X^{p,q}$; (3) Ramanujan–Petersson conjecture for weight-$2$ cusp forms (Eichler–Igusa / Deligne) bounding Hecke eigenvalues $|\lambda| \le 2\sqrt{p}$.

## Sources

- A. Lubotzky, R. Phillips, and P. Sarnak, "Ramanujan graphs", *Combinatorica* **8** (1988), 261–277, [doi:10.1007/BF02126799](https://doi.org/10.1007/BF02126799), Theorem 4.1.
- M. Morgenstern, "Existence and explicit constructions of $q+1$ regular Ramanujan graphs for every prime power $q$", *Journal of Combinatorial Theory, Series B* **62** (1994), 44–62, [doi:10.1006/jctb.1994.1054](https://doi.org/10.1006/jctb.1994.1054).
