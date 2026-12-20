# Conditional full support and consistent price systems

Let $T > 0$ and let $(\Omega, \mathcal F, (\mathcal F_t)_{t \in [0, T]}, P)$ be a filtered probability space whose filtration is right-continuous and contains the $P$-null sets, with $\mathcal F_T = \mathcal F$ and $\mathcal F_0$ trivial. Write $\mathbb R^d_{++} = (0, \infty)^d$ and $C^+_x[t, T]$ for the continuous functions $[t, T] \to \mathbb R^d_{++}$ starting at $x$, with the uniform topology.

A continuous adapted $\mathbb R^d_{++}$-valued process $(S_t)_{t \in [0, T]}$ has *conditional full support* (CFS) if for every $t \in [0, T)$ the path map $\omega \mapsto S|_{[t, T]}(\omega)$ is measurable into $C^+[t, T]$, the space of continuous functions $[t, T] \to \mathbb R^d_{++}$ with the uniform topology and its Borel σ-algebra, and there is a regular conditional distribution $\kappa_t$ of this path given $\mathcal F_t$ such that for almost every $\omega$ the support of $\kappa_t(\omega)$ is $C^+_{S_t(\omega)}[t, T]$.

For $\varepsilon > 0$, an *$\varepsilon$-consistent price system* for $S$ is a pair $(\tilde S, \tilde P)$ of a probability $\tilde P$ equivalent to $P$ and an adapted $\mathbb R^d_{++}$-valued process $\tilde S$ that is a $\tilde P$-martingale, that is, $E_{\tilde P}|\tilde S^i_t| < \infty$ and $E_{\tilde P}[\tilde S^i_t \mid \mathcal F_s] = \tilde S^i_s$ almost surely for all $i$ and $0 \le s \le t \le T$, with

$$\frac{1}{1 + \varepsilon} \le \frac{\tilde S^i_t}{S^i_t} \le 1 + \varepsilon \quad \text{a.s., for all } 1 \le i \le d,\ t \in [0, T].$$

## Depends on

- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 1 (standing assumptions on the filtration, support and full support), Definition 1.1 (the source uses regular versions of conditional probabilities throughout) and Definition 2.1.
