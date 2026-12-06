# Voter-model coalescing duality and clustering versus coexistence on $\mathbb{Z}^d$

The infinite-volume voter model on $\mathbb{Z}^d$ is dual to coalescing continuous-time simple random walks, implying consensus (clustering) in dimensions $d \le 2$ and a one-parameter family of nontrivial extremal ergodic invariant measures in $d \ge 3$.

Let $(\eta_t)_{t \ge 0}$ be the nearest-neighbor **voter model** on $\mathbb{Z}^d$ ($d \ge 1$), in which each site $x \in \mathbb{Z}^d$ adopts the opinion of a uniformly chosen neighbor at rate $1$, and let $(A_t)_{t \ge 0}$ be the system of coalescing continuous-time simple random walks on $\mathbb{Z}^d$ started from a finite set $A_0 = A \subset \mathbb{Z}^d$. Then:

1. **Coalescing duality:** for every initial configuration $\eta \in \{0, 1\}^{\mathbb{Z}^d}$, every finite $A \subset \mathbb{Z}^d$, and every $t \ge 0$,

    $$
    \mathbb{P}^\eta\bigl(\eta_t(x) = 1 \text{ for all } x \in A\bigr) = \mathbb{P}^A\bigl(\eta(y) = 1 \text{ for all } y \in A_t\bigr).
    $$

2. **Holley–Liggett dichotomy:** if $d \le 2$ (where two independent walks meet a.s.), the only extremal invariant measures are the consensus states $\delta_0$ and $\delta_1$ (clustering); if $d \ge 3$ (where walks are transient), the extremal invariant measures form a continuous family $\{\mu_\rho : \rho \in [0, 1]\}$ obtained as the limits from product Bernoulli($\rho$) initial laws, with $\mu_\rho(\eta(x) = 1) = \rho$.

## Depends on

- [Finite voter-model duality with coalescing random walks](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/finite-voter-model-and-coalescing-random-walks.md)
- [Harris graphical construction of interacting particle systems](harris-graphical-construction-of-ips.md)

## Proof depends on

- [Finite voter-model duality with coalescing random walks](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/finite-voter-model-and-coalescing-random-walks.md)
- [Harris graphical construction of interacting particle systems](harris-graphical-construction-of-ips.md)

## Sources

- T. M. Liggett, *Interacting Particle Systems*, Classics in Mathematics, Springer (2005), [Springer](https://link.springer.com/book/10.1007/b138374), Chapter V, Theorem 1.8 and Theorem 1.9 (pp. 230–234).
- R. A. Holley and T. M. Liggett, *Ergodic theorems for weakly interacting infinite systems and the voter model*, Ann. Probab. 3 (1975), 643–663, [Project Euclid](https://doi.org/10.1214/aop/1176996306).
