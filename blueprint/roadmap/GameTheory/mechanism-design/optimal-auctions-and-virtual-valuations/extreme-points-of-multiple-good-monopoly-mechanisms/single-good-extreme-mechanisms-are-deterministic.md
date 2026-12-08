# Single-good extreme mechanisms are deterministic

With a single good ($N = 1$), a mechanism $u \in W$ of [the monopolist's problem](feasible-mechanisms-of-the-multiple-good-monopolist.md) is an extreme point of $W$ if and only if the good is assigned with probability $0$ or $1$ for almost every valuation, $\nabla u(x) \in \{0, 1\}$. Hence a take-it-or-leave-it price maximizes revenue for every prior.

## Proof sketch

If $\nabla u \in \{0, 1\}$, any admissible perturbation $g$ with $u \pm g \in W$ must have $\nabla g = 0$ a.e., so $g = 0$. Otherwise $\varepsilon < \nabla u < 1 - \varepsilon$ on a set of positive measure, and the perturbation with $\nabla g = \min\{\nabla u, 1 - \nabla u\}$ keeps both $u + g$ and $u - g$ feasible. By the Bauer maximum principle a linear objective on the compact convex set $W$ attains its maximum at an extreme point.

## Depends on

- [Feasible mechanisms of the multiple-good monopolist](feasible-mechanisms-of-the-multiple-good-monopolist.md)

## Proof depends on

None.

## Sources

- Alejandro M. Manelli and Daniel R. Vincent, "Multidimensional mechanism design: Revenue maximization and the multiple-good monopoly", Journal of Economic Theory 137 (2007), 153–185, doi:10.1016/j.jet.2006.12.007, Section 4.1, Lemma 4 and its proof (pp. 159–160).
