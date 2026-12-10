# Existence and uniqueness of the Ferns–Panangaden–Precup bisimulation metric

For $c_R > 0$ and $c_T \in (0, 1)$, the Ferns–Panangaden–Precup operator is monotone and a $c_T$-contraction in the supremum norm on bounded pseudometrics, admitting a unique fixed point $d_\sim$ reached by value iteration from $d_0 = 0$.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ be a finite Markov decision process, let $c_R > 0$ and $c_T \in (0, 1)$, and let $F : \mathfrak{M}(S) \to \mathfrak{M}(S)$ be the Ferns–Panangaden–Precup bisimulation operator.

Then:

1. **Well-definedness and monotonicity.** For every $d \in \mathfrak{M}(S)$, $F(d)$ is a pseudometric valued in $[0, M_0]$ where $M_0 = c_R \Delta_R / (1 - c_T)$; moreover, $d \le d'$ pointwise implies $F(d) \le F(d')$ pointwise.
2. **$c_T$-contraction.** For all $d, d' \in \mathfrak{M}(S)$,

$$
\|F(d) - F(d')\|_\infty \le c_T \|d - d'\|_\infty.
$$

3. **Unique fixed point and convergence rate.** Since $(\mathfrak{M}(S), \|\cdot\|_\infty)$ is a complete metric space and $c_T < 1$, $F$ has a unique fixed point $d_\sim \in \mathfrak{M}(S)$ (the **bisimulation pseudometric**), and starting from the zero pseudometric $d_0 \equiv 0$, the iterates $d_{k+1} = F(d_k)$ satisfy $d_k \uparrow d_\sim$ monotonically with $\|d_k - d_\sim\|_\infty \le c_T^k M_0$ for all $k \ge 0$.

## Depends on

- [Kantorovich lifting and Ferns–Panangaden–Precup bisimulation operator](kantorovich-lifting-operator-on-pseudometrics.md)
- [Triangle inequality for the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)

## Proof depends on

- [Kantorovich lifting and Ferns–Panangaden–Precup bisimulation operator](kantorovich-lifting-operator-on-pseudometrics.md)
- [Triangle inequality for the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)

## Sources

- N. Ferns, P. Panangaden, and D. Precup, *Bisimulation metrics for continuous Markov decision processes*, SIAM Journal on Computing 40(6) (2011), 1662–1714, Theorem 3.12. <https://doi.org/10.1137/10080484X>
