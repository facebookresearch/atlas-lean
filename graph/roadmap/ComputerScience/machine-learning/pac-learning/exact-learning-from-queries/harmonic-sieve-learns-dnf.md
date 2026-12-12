# Jackson harmonic sieve: DNF is learnable with membership queries

Jackson's harmonic sieve learns DNF formulas under the uniform distribution in polynomial time using membership queries, by boosting a weak learner that finds a parity function correlated with the target under a smooth distribution.

**Theorem (Jackson, 1997).** There is an algorithm that, given $n$, $s$, $0 < \varepsilon, \delta < 1$, access to uniformly random labeled examples of an unknown $f : \{0,1\}^n \to \{-1, 1\}$ computable by a DNF formula with at most $s$ terms, and a membership oracle for $f$, outputs with probability at least $1 - \delta$ a hypothesis $h$ with $\Pr_{x \sim U_n}[h(x) \ne f(x)] \le \varepsilon$, in time polynomial in $n$, $s$, $1/\varepsilon$ and $\log(1/\delta)$. The hypothesis is a majority vote (threshold) of signed parity functions $\pm\chi_S$, $\chi_S(x) = (-1)^{\sum_{i \in S}x_i}$.

## Expansion

Weak learning lemma: for every distribution $D$ on $\{0,1\}^n$ and every $s$-term DNF $f$, there is a set $S$ with $|S| = O(\log(s \|2^nD\|_\infty))$ such that $|\mathbb{E}_D[f(x)\chi_S(x)]| \ge 1/(2s+1)$; the signed parity $\mathrm{sign}(\mathbb{E}_D[f\chi_S])\cdot\chi_S$ is then a weak hypothesis (an absolute correlation is required because, for example, the constant $-1$ function correlates negatively with $\chi_\varnothing$). Such an $S$ is found with membership queries by applying the Kushilevitz–Mansour (Goldreich–Levin) algorithm to the function $g(x) = 2^nD(x)f(x)$, which is computable from $f$ and the boosting weights. Jackson boosts this weak learner with Freund's boost-by-majority algorithm, whose distributions have density $2^nD(x)$ bounded by $\mathrm{poly}(1/\varepsilon)$, so the weak learner runs in polynomial time throughout.

Key unstated prerequisites needed before this node is ready for formalization:

- The correlation of DNF formulas with low-order parities under distributions of bounded density.
- The Kushilevitz–Mansour algorithm for finding large Fourier coefficients with membership queries.
- Boost-by-majority and the smoothness (bounded density) of its distributions.

## Depends on

- [Distribution-free PAC learning of DNF formulas](../distribution-free-learning-of-dnf-formulas.md)

## Proof depends on

- [Distribution-free PAC learning of DNF formulas](../distribution-free-learning-of-dnf-formulas.md)
- [Boost-by-majority](../weak-learnability/boosting-algorithms-and-limits/boost-by-majority.md)

## Sources

- J. C. Jackson, "An efficient membership-query algorithm for learning DNF with respect to the uniform distribution", Journal of Computer and System Sciences 55(3) (1997), 414–440, [doi:10.1006/jcss.1997.1533](https://doi.org/10.1006/jcss.1997.1533) (main theorem on the harmonic sieve).
