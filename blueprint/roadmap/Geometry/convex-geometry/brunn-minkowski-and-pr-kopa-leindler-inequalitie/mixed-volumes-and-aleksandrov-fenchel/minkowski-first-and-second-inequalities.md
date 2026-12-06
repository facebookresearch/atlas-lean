# Minkowski's first and second inequalities for mixed volumes

Differentiating the Brunn–Minkowski inequality at the endpoint yields Minkowski's first inequality $V_1(K, L)^n \ge \operatorname{vol}_n(K)^{n-1}\operatorname{vol}_n(L)$ and Minkowski's quadratic second inequality $V_1(K, L)^2 \ge \operatorname{vol}_n(K) V_2(K, L)$ for convex bodies in $\mathbb{R}^n$.

Let $n \ge 2$ and let $K, L \in \mathcal{K}^n$ be nonempty compact convex sets in $\mathbb{R}^n$. Write $V_1(K, L) = V(K, \dots, K, L)$ (with $n - 1$ copies of $K$) and $V_2(K, L) = V(K, \dots, K, L, L)$ (with $n - 2$ copies of $K$).

**Minkowski's first inequality.**

$$V_1(K, L)^n \ge \operatorname{vol}_n(K)^{n-1} \operatorname{vol}_n(L).$$

When $\operatorname{vol}_n(K) > 0$ and $\operatorname{vol}_n(L) > 0$, equality holds if and only if $K$ and $L$ are positively homothetic ($L = \lambda K + x$ for some $\lambda > 0$ and $x \in \mathbb{R}^n$).

**Minkowski's second inequality.**

$$V_1(K, L)^2 \ge \operatorname{vol}_n(K)\, V_2(K, L).$$

Both inequalities follow directly from the concavity of $t \mapsto \operatorname{vol}_n((1 - t)K + t L)^{1/n}$ on $[0, 1]$ given by the Brunn–Minkowski inequality (evaluating its first and second derivatives at $t = 0^+$).

## Depends on

- [Brunn–Minkowski inequality](../brunn-minkowski.md)
- [Minkowski mixed volumes and Steiner's formula](minkowski-mixed-volumes-and-steiner-formula.md)

## Proof depends on

- [Brunn–Minkowski inequality](../brunn-minkowski.md)
- [Minkowski mixed volumes and Steiner's formula](minkowski-mixed-volumes-and-steiner-formula.md)

## Sources

- R. Schneider, [*Convex Bodies: The Brunn–Minkowski Theory*](https://doi.org/10.1017/CBO9781139003858), 2nd ed., Cambridge University Press, 2014, Ch. 7, §7.2, Theorem 7.2.1, pp. 381–384.
- R. J. Gardner, [*The Brunn–Minkowski inequality*](https://doi.org/10.1090/S0273-0979-02-00941-2), Bull. Amer. Math. Soc. 39 (2002), 355–405, §15.
