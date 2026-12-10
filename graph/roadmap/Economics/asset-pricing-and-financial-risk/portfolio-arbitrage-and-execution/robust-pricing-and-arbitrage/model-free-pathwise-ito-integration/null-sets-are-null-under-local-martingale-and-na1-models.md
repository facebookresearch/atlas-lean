# Null sets of price paths are null under local martingale and NA1 models

For the [superhedging outer measure on price paths](superhedging-outer-measure-on-price-paths.md), let $A \in \mathcal F$.

1. If $P$ is a probability measure on $(\Omega, \mathcal F)$ under which $S$ is a local martingale, then $P(A) \le \bar P(A)$.
2. If $A$ is a null set and $P$ is a probability measure under which $S$ satisfies no arbitrage of the first kind with simple strategies, meaning

    $$\lim_{c \to \infty}\sup_{H \in \mathcal H_1} P(1 + (H \cdot S)_T \ge c) = 0,$$

    then $P(A) = 0$.

## Depends on

- [Superhedging outer measure on price paths](superhedging-outer-measure-on-price-paths.md)

## Proof depends on

- [Null sets of price paths allow infinite profit with bounded risk](null-sets-of-price-paths-allow-infinite-profit.md)

## Proof

1. Let $(H^n) \subseteq \mathcal H_\lambda$ with $\liminf_n (\lambda + (H^n \cdot S)_T) \ge 1_A$. Each $\lambda + H^n \cdot S$ is a nonnegative $P$-local martingale, hence a $P$-supermartingale, so Fatou's lemma gives

    $$P(A) \le E_P\big[\liminf_n (\lambda + (H^n \cdot S)_T)\big] \le \liminf_n E_P[\lambda + (H^n \cdot S)_T] \le \lambda.$$

    Taking the infimum over admissible $\lambda$ gives $P(A) \le \bar P(A)$.

2. Take $(H^n) \subseteq \mathcal H_1$ with $\liminf_n (1 + (H^n \cdot S)_T) = \infty$ on $A$. For $c > 0$, every $\omega \in A$ satisfies $1 + (H^n \cdot S)_T(\omega) > c$ for all large $n$, so $A \subseteq \liminf_n \{1 + (H^n \cdot S)_T > c\}$ and

    $$P(A) \le \liminf_n P(1 + (H^n \cdot S)_T > c) \le \sup_{H \in \mathcal H_1} P(1 + (H \cdot S)_T \ge c),$$

    which tends to $0$ as $c \to \infty$.

## Sources

- N. Perkowski and D. J. Prömel, "Pathwise stochastic integrals for model free finance", *Bernoulli* 22(4):2486–2520, 2016, <https://doi.org/10.3150/15-BEJ735>, read from the ISI/BS electronic reprint arXiv:1311.6187v4, which differs from the original only in pagination and typographic detail: Section 2.2, Propositions 2.6 and 2.7 with their proofs.
