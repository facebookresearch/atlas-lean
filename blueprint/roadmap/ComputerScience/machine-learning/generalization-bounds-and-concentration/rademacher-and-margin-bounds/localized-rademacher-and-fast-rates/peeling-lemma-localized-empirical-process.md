# Peeling lemma for variance-weighted empirical processes

Partitioning a function class into geometric shells of a variance proxy $T(f)$ bounds the supremum of the weighted empirical process $r V(f) / (r + T(f))$ by a constant multiple of the sub-root localized complexity $\psi(r)$ at a single scale $r$.

Let $\mathcal{F}$ be a countable class of measurable functions on $(\mathcal{X}, P)$, let $T : \mathcal{F} \to [0, \infty)$ be a variance proxy (such as $T(f) = \mathbb{E}_P[f^2]$), let $\lambda > 1$, and let $r > 0$. Partition $\mathcal{F}$ into geometric shells $\mathcal{F}_0 = \{f \in \mathcal{F} : T(f) \le r\}$ and $\mathcal{F}_k = \{f \in \mathcal{F} : \lambda^{k-1} r < T(f) \le \lambda^k r\}$ for $k \ge 1$. For any positively homogeneous functional $V$ ($V(\alpha f) = \alpha V(f)$ for $\alpha \ge 0$) and any sub-root upper bound $\psi$ satisfying $\sup_{f \in \mathcal{F},\, T(f) \le s} V(f) \le \psi(s)$ for all $s > 0$,

$$
\sup_{f \in \mathcal{F}} \frac{r}{r + T(f)} V(f) \le \psi(r) + \sum_{k=1}^\infty \frac{1}{1 + \lambda^{k-1}} \psi(\lambda^k r) \le \left(1 + \frac{\lambda}{\sqrt{\lambda} - 1}\right) \psi(r).
$$

Using the sub-root property $\psi(\lambda^k r) \le \lambda^{k/2} \psi(r)$ and $1 + \lambda^{k-1} > \lambda^{k-1}$, the $k$-th term of the series is bounded by $\lambda^{1 - k/2} \psi(r)$, whose sum over $k \ge 1$ equals $\frac{\lambda}{\sqrt{\lambda} - 1} \psi(r)$ (together with Lemma 3.8 of Bartlett, Bousquet, and Mendelson, controlling weighted deviations $V_r^+$ by $r / (\lambda B K)$ yields the multiplicative excess-risk bound $P f \le \frac{K}{K-1} P_n f + \frac{r}{\lambda B K}$).

## Depends on

- [Star-hull of a function class and sub-root functions](star-hull-and-sub-root-function.md)
- [Localized Rademacher and Gaussian complexities](localized-rademacher-and-gaussian-complexity.md)

## Proof depends on

- [Star-hull of a function class and sub-root functions](star-hull-and-sub-root-function.md)
- [Unique positive fixed point of a sub-root function](sub-root-unique-positive-fixed-point.md)

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, The Annals of Statistics 33(4) (2005), 1497–1537, Lemma 3.8 and proof of Theorem 3.3. <https://doi.org/10.1214/009053605000000282>
- M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University Press (2019), Section 14.1. <https://doi.org/10.1017/9781108627771>
