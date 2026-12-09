# q-Zeilberger certification of Schur's finite Rogers–Ramanujan polynomial identity

Both sides of Schur's polynomial finitization of the first Rogers–Ramanujan identity satisfy the second-order $q$-recurrence $S_{n+2}(q) - S_{n+1}(q) - q^{n+1} S_n(q) = 0$ with $S_0(q) = S_1(q) = 1$, certified directly by $q$-Zeilberger creative telescoping.

Let $q$ be an indeterminate over $\mathbb{Q}$. For every integer $n \ge 0$, define the Schur polynomial

$$
S_n(q) = \sum_{k=0}^{\lfloor n/2 \rfloor} q^{k^2} \binom{n - k}{k}_q
$$

and the alternating $q$-binomial polynomial

$$
T_n(q) = \sum_{j \in \mathbb{Z}} (-1)^j\, q^{j(5j + 1)/2} \binom{n}{\lfloor (n - 5j)/2 \rfloor}_q,
$$

where the sum over $j$ is finite because $\binom{n}{m}_q = 0$ outside $0 \le m \le n$.

1. **Certified $q$-Zeilberger recurrence for $S_n(q)$:** Let $f(n, k) = q^{k^2} \binom{n - k}{k}_q$ (zero outside $0 \le 2k \le n$) and $g(n, k) = -q^{n + 1}\, f(n, k - 1)$. Then for every $n \ge 0$ and every $k \in \mathbb{Z}$,

$$
f(n + 2, k) - f(n + 1, k) - q^{n + 1}\, f(n, k) = g(n, k + 1) - g(n, k),
$$

with compact support in $k$; summing over $k \in \mathbb{Z}$ yields $S_{n + 2}(q) = S_{n + 1}(q) + q^{n + 1}\, S_n(q)$ for all $n \ge 0$.
2. **Matching recurrence and polynomial identity:** Applying $q$-Zeilberger creative telescoping (or splitting even and odd $n$ via $q$-Pascal identities) proves that $T_n(q)$ satisfies the same recurrence $T_{n + 2}(q) = T_{n + 1}(q) + q^{n + 1}\, T_n(q)$ for all $n \ge 0$ together with $T_0(q) = S_0(q) = 1$ and $T_1(q) = S_1(q) = 1$. Hence $S_n(q) = T_n(q)$ identically in $\mathbb{Z}[q]$ for all $n \ge 0$.

## Remarks

Taking the formal power-series limit $n \to \infty$ in $\mathbb{Z}[[q]]$ and applying Jacobi's triple product recovers the analytic first Rogers–Ramanujan identity corresponding to [Rogers–Ramanujan identity (first form)](../../integer-partitions/partition-identities/rogers-ramanujan-difference-two-vs-one-f.md).

## Depends on

- [q-Zeilberger creative telescoping algorithm and termination](q-zeilberger-creative-telescoping.md)
- [Gaussian binomial coefficient](../../symmetric-functions-q-analogues/gaussian-binomial-coefficients/gauss-binom.md)

## Proof depends on

- [q-Zeilberger creative telescoping algorithm and termination](q-zeilberger-creative-telescoping.md)
- [Gaussian binomial coefficient](../../symmetric-functions-q-analogues/gaussian-binomial-coefficients/gauss-binom.md)

## Sources

- P. Paule and A. Riese, "A Mathematica $q$-analogue of Zeilberger's algorithm based on an algebraically motivated approach to $q$-hypergeometric telescoping," *Fields Inst. Commun.* 14, AMS (1997), 179–210 (§4, Schur's polynomial Rogers–Ramanujan identity), <https://doi.org/10.1090/fic/014/12>.
- G. E. Andrews, *The Theory of Partitions*, Cambridge University Press (1998; originally Addison-Wesley, 1976), Chapter 7 (§7.1–§7.3), <https://doi.org/10.1017/CBO9780511608650>.
