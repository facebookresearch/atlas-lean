# Patterson's algebraic decoding theorem for binary Goppa codes

For any irreducible binary Goppa code $\Gamma(L, g)$ of degree $t \ge 1$, Patterson's algorithm uniquely recovers any error vector of Hamming weight at most $t$ from its syndrome in time polynomial in $n$, $m$, and $t$.

Let $\Gamma(L, g) \subseteq \mathbb{F}_2^n$ be a binary Goppa code defined by distinct support points $L = (\alpha_1, \dots, \alpha_n) \subset \mathbb{F}_{2^m}$ and a monic irreducible (or square-free with $S(X)$ invertible modulo $g$) polynomial $g \in \mathbb{F}_{2^m}[X]$ of degree $t \ge 1$ with $g(\alpha_i) \ne 0$ for all $i$. Let $y = c + e$ with $c \in \Gamma(L, g)$ and $e \in \mathbb{F}_2^n$ satisfying $\mathrm{wt}_H(e) \le t$. Define the polynomial syndrome

$$
S(X) \equiv \sum_{i=1}^n \frac{y_i}{X - \alpha_i} \pmod{g(X)}, \qquad \deg S < t.
$$

Then $e = 0$ if and only if $S(X) = 0$. When $S(X) \ne 0$ and $S(X)$ is invertible modulo $g(X)$ (automatic whenever $g$ is irreducible), the unique error-locator polynomial $\sigma(X) = \prod_{i : e_i = 1}(X - \alpha_i)$ satisfies $\sigma'(X) \equiv S(X)\sigma(X) \pmod{g(X)}$ and decomposes in characteristic $2$ as $\sigma(X) = \alpha(X)^2 + X\beta(X)^2$ with $\deg \alpha \le \lfloor t/2 \rfloor$, $\deg \beta \le \lfloor (t-1)/2 \rfloor$, and $\gcd(\alpha, \beta) = 1$. If $S(X)^{-1} \equiv X \pmod{g(X)}$, then $\sigma(X) = X$. Otherwise, letting $T(X) \in \mathbb{F}_{2^m}[X]$ be the unique polynomial of degree less than $t$ satisfying $T(X)^2 \equiv S(X)^{-1} + X \pmod{g(X)}$, every nonzero solution $(\alpha', \beta')$ to the key equation

$$
T(X)\beta'(X) \equiv \alpha'(X) \pmod{g(X)}, \qquad \deg \alpha' \le \lfloor t/2 \rfloor, \quad \deg \beta' \le \lfloor (t-1)/2 \rfloor,
$$

is a polynomial multiple $\lambda(X)(\alpha(X), \beta(X))$ of the coprime minimal-degree pair $(\alpha, \beta)$, which is computed uniquely (up to nonzero scalar) by stopping the extended Euclidean algorithm on $(g, T)$ at the first remainder of degree at most $\lfloor t/2 \rfloor$. Evaluating $\sigma(\alpha_i)$ over $L$ recovers the exact error vector $e$ in polynomial time in $(n, m, t)$.

## Proof sketch

Because $c \in \Gamma(L, g)$, $S(X) \equiv \sigma'(X)\sigma(X)^{-1} \pmod{g(X)}$. Writing $\sigma(X) = \alpha(X)^2 + X\beta(X)^2$ in characteristic $2$ gives $\sigma'(X) = \beta(X)^2$, so $\beta(X)^2 \equiv S(X)(\alpha(X)^2 + X\beta(X)^2) \pmod{g(X)}$. When $S(X)$ is invertible modulo $g(X)$, rearranging yields

$$
\alpha(X)^2 \equiv (S(X)^{-1} + X)\beta(X)^2 \equiv (T(X)\beta(X))^2 \pmod{g(X)}.
$$

Because $g$ is square-free and the Frobenius squaring map is an automorphism of $\mathbb{F}_{2^m}[X]/(g(X))$, taking square roots gives $\alpha(X) \equiv T(X)\beta(X) \pmod{g(X)}$. Moreover $\gcd(\alpha, \beta) = 1$ because $\sigma$ is square-free. Any solution $(\alpha', \beta')$ satisfies $\alpha' \beta \equiv \alpha \beta' \pmod{g}$ with both products of degree strictly less than $t = \deg g$, forcing $\alpha' \beta = \alpha \beta'$ identically and hence $(\alpha', \beta') = \lambda(\alpha, \beta)$ for a nonzero polynomial $\lambda$. The extended Euclidean algorithm reaches the unique coprime minimal-degree pair $(\alpha, \beta)$ up to scalar, and the minimum distance bound $2t + 1$ guarantees uniqueness of $e$.

## Depends on

- [Binary Goppa codes](binary-goppa-codes.md)
- [Minimum distance of separable binary Goppa codes](binary-goppa-minimum-distance.md)
- [Syndrome decoding corrects every error of weight at most $t$](../../../../../../InformationTheory/error-correcting-codes/linear-codes/syndrome-decode-add-of-hamming-norm-le.md)

## Proof depends on

- [Binary Goppa codes](binary-goppa-codes.md)
- [Minimum distance of separable binary Goppa codes](binary-goppa-minimum-distance.md)
- [Syndrome decoding corrects every error of weight at most $t$](../../../../../../InformationTheory/error-correcting-codes/linear-codes/syndrome-decode-add-of-hamming-norm-le.md)

## Sources

- N. J. Patterson, "The algebraic decoding of Goppa codes", *IEEE Transactions on Information Theory* 21(2), 1975, Sections II–III ([DOI 10.1109/tit.1975.1055350](https://doi.org/10.1109/tit.1975.1055350)).
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, 1977, Chapter 12, Section 3.
