# Ethier–Nagylaki diffusion approximations of Markov chains with two time scales

If a population genetic Markov chain has slow variables, such as allele frequencies, and fast variables that contract to a manifold, such as linkage disequilibria, then under small-jump conditions the slow variables converge to a diffusion whose coefficients are evaluated on that manifold; Ethier and Nagylaki proved this two-time-scale theorem.

Let $(X^N_k, Y^N_k)$ be Markov chains on $K \times F$ with $K \subset \mathbb{R}^d$ compact and $F \subset \mathbb{R}^m$ compact such that, uniformly in the state: the increments $\Delta X = X^N_{k+1} - X^N_k$ satisfy $\mathbb{E}[\Delta X] = b(x,y)/N + o(1/N)$, $\mathbb{E}[\Delta X\Delta X^{\mathsf T}] = a(x,y)/N + o(1/N)$ and $\mathbb{E}[|\Delta X|^3] = o(1/N)$; and $Y^N_{k+1} = c(X^N_k, Y^N_k) + \eta^N_k$ with $\sup_k\mathbb{E}|\eta^N_k| \to 0$, where $c$ is continuous and its iterates $c^{(j)}(x, \cdot)$ converge uniformly to $\gamma(x)$. Let $a, b, \gamma$ be continuous and the martingale problem for $\mathcal G$ below be well posed.

**Theorem (Ethier and Nagylaki, 1980).** Under the hypotheses above, if $X^N_0 \Rightarrow x_0$, then $X^N_{\lfloor Nt \rfloor}$ converges in distribution in the Skorokhod space $D_K[0, \infty)$ to the diffusion with generator

$$
\mathcal{G}f(x) = \frac12\sum_{i,j} a_{ij}\big(x, \gamma(x)\big)\,\partial_i\partial_j f(x) + \sum_i b_i\big(x, \gamma(x)\big)\,\partial_i f(x),
$$

and applications include the loosely linked multilocus Wright–Fisher model (disequilibria are fast), dioecious populations (sex differences in allele frequency are fast) and the strong-migration limit. The third-moment condition excludes limits with jumps, which the first two moments alone would not.

## Depends on

- [Diffusion approximation: tightness and a well-posed limit martingale problem give process-level convergence](../../../../Probability/markov-chains/martingale-problems/diffusion-approximation-framework-process-level.md)

## Proof depends on

- [Diffusion approximation: tightness and a well-posed limit martingale problem give process-level convergence](../../../../Probability/markov-chains/martingale-problems/diffusion-approximation-framework-process-level.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-time-scale Markov chains with small-jump moment conditions.
2. Averaging of the fast variables onto $\gamma(x)$ and convergence of generators.
3. Tightness and identification of the limit via the well-posed martingale problem; applications.

## Sources

- [S. N. Ethier and T. Nagylaki, *Diffusion approximations of Markov chains with two time scales and applications to population genetics*, Adv. Appl. Probab. 12 (1980), 14–49](https://doi.org/10.2307/1426492)
