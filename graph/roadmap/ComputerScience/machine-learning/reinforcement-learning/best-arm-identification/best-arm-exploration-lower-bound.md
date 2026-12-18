# Mannor–Tsitsiklis lower bound for best-arm exploration

Mannor and Tsitsiklis proved that identifying an epsilon-optimal arm with confidence one minus delta among n Bernoulli arms requires order n over epsilon squared times log one over delta samples in the worst case, with an instance-dependent refinement.

**Theorem (Mannor–Tsitsiklis, 2004).** Consider $n \ge 2$ arms with Bernoulli rewards of unknown means $p_1, \ldots, p_n$. An $(\varepsilon, \delta)$-PAC algorithm samples arms adaptively, stops at an almost surely finite stopping time $\tau$, and outputs an arm $\hat\imath$ with $\Pr[p_{\hat\imath} \ge \max_j p_j - \varepsilon] \ge 1 - \delta$ for every vector of means. There are absolute constants $c_1, c_2 > 0$ such that for all $0 < \varepsilon \le c_1$ and $0 < \delta \le c_2$, every $(\varepsilon, \delta)$-PAC algorithm satisfies, for some vector of means in $[0, 1]^n$,

$$
\mathbb{E}[\tau] \ge c_1\,\frac{n}{\varepsilon^2}\ln\frac{1}{8\delta} .
$$

The source also proves an instance-dependent refinement (its Theorem 5), not restated here.

## Expansion

Worst-case bound: let instance $I_0$ have $p_1 = 1/2 + 2\varepsilon$ and $p_j = 1/2$ for $j \ne 1$, so that arm $1$ is the only $\varepsilon$-optimal arm, and for each $j \ne 1$ let $I_j$ also raise arm $j$ to $1/2 + 4\varepsilon$, so that arm $j$ is the only $\varepsilon$-optimal arm of $I_j$ (the gaps $2\varepsilon$ exceed $\varepsilon$ strictly). A correct algorithm must output $1$ under $I_0$ and $j$ under $I_j$ with probability $1 - \delta$. The change-of-measure inequality for stopping times gives $\mathbb{E}_{I_0}[N_j(\tau)]\,\mathrm{KL}(p^{I_0}_j \,\|\, p^{I_j}_j) \ge \mathrm{kl}(1 - \delta, \delta) \ge \ln\frac{1}{2.4\delta}$, with $\mathrm{KL} = O(\varepsilon^2)$; summing over $j \ne 1$ gives $\mathbb{E}_{I_0}[\tau] = \Omega(n\varepsilon^{-2}\log(1/\delta))$.

Key unstated prerequisites needed before this node is ready for formalization:

- $(\varepsilon, \delta)$-PAC best-arm identification with almost surely finite stopping times.
- The change-of-measure (transportation) inequality for stopped bandit processes.
- Bernoulli relative entropy estimates $\mathrm{KL}(\mathrm{Ber}(p) \,\|\, \mathrm{Ber}(q)) = O((p - q)^2)$ for $p, q$ bounded away from $0$ and $1$.

## Depends on

- [Information bound for a bounded stopped bandit experiment](binary-relative-entropy-le-stopped-pull.md)

## Proof depends on

- [Information bound for a bounded stopped bandit experiment](binary-relative-entropy-le-stopped-pull.md)

## Sources

- S. Mannor and J. N. Tsitsiklis, "The sample complexity of exploration in the multi-armed bandit problem", Journal of Machine Learning Research 5 (2004), 623–648, [jmlr.org](https://www.jmlr.org/papers/volume5/mannor04b/mannor04b.pdf) (Theorem 1, worst-case lower bound).
