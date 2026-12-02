# Convergence of Ulam's method for expanding interval maps

For a piecewise $C^2$ interval map whose derivative exceeds $2$ in absolute value, the step densities produced by Ulam's method form a precompact family in $L^1$ whose limit points are invariant densities; when the invariant density is unique, Ulam's approximations converge to it. This is Li's 1976 answer to Ulam's question.

Let $T : [0,1] \to [0,1]$ be piecewise $C^2$: there are $0 = a_0 < a_1 < \dots < a_q = 1$ such that for each $k$ the restriction of $T$ to $(a_{k-1}, a_k)$ extends to a $C^2$ function on $[a_{k-1}, a_k]$. Assume

$$
\lambda = \inf \{ |T'(x)| : x \in (a_{k-1}, a_k),\ 1 \le k \le q \} > 2 .
$$

Then $T$ is nonsingular. For each $n \ge 1$ let $f_n$ be a step density fixed by Ulam's compressed transfer operator, as in [Ulam's discretization](ulam-discretization-of-the-transfer-operator.md), so $\pi_n \mathcal L f_n = f_n$.

1. The family $\{f_n\}$ has uniformly bounded total variation on $[0,1]$, so it is precompact in $L^1(m)$.
2. Every $L^1$ limit $f$ of a subsequence of $(f_n)$ is a probability density with $\mathcal L f = f$, the density of an absolutely continuous $T$-invariant probability measure.
3. If $T$ has exactly one invariant probability density $f^*$, then $f_n \to f^*$ in $L^1(m)$.

The result gives convergence without a rate; explicit error bounds came later. It concerns invariant densities only; approximating mixing rates or the spectral gap of $\mathcal L$ by the second eigenvalue of Ulam's matrix needs stronger hypotheses and separate arguments.

## Depends on

- [Ulam's discretization of the transfer operator](ulam-discretization-of-the-transfer-operator.md)

## Proof depends on

- [Ulam's discretization of the transfer operator](ulam-discretization-of-the-transfer-operator.md)

## Expansion

This node is to be broken down. The proof is a uniform variation bound: by the Lasota–Yorke inequality, $V(\mathcal L f) \le \frac{2}{\lambda} V(f) + C \|f\|_1$ for every $f$ of bounded variation, with $C$ depending on $T$ only; the averaging $\pi_n$ does not increase variation, so the fixed points satisfy $V(f_n) \le \frac{2}{\lambda} V(f_n) + C$, hence $V(f_n) \le C \lambda / (\lambda - 2)$. Helly's selection theorem then gives part 1. For part 2, $\|\pi_n g - g\|_1 \to 0$ for every $g \in L^1$, $\mathcal L$ is an $L^1$ contraction, and so $\mathcal L f_n - f_n = \mathcal L f_n - \pi_n \mathcal L f_n \to 0$ along the subsequence. Part 3 follows from parts 1 and 2. A good expansion adds pages for: functions of bounded variation on an interval and Helly's selection theorem; the transfer operator of a nonsingular interval map with its explicit formula $\mathcal L f(x) = \sum_{T y = x} f(y)/|T'(y)|$; the Lasota–Yorke variation inequality and the existence theorem for invariant densities of piecewise expanding maps; and the $L^1$ convergence of the conditional expectations $\pi_n$.

## Sources

- T.-Y. Li, "Finite approximation for the Frobenius-Perron operator. A solution to Ulam's conjecture", *Journal of Approximation Theory* 17 (1976), 177–186. [doi:10.1016/0021-9045(76)90037-X](https://doi.org/10.1016/0021-9045(76)90037-X)
- A. Lasota and J. A. Yorke, "On the existence of invariant measures for piecewise monotonic transformations", *Transactions of the American Mathematical Society* 186 (1973), 481–488. [doi:10.1090/S0002-9947-1973-0335758-1](https://doi.org/10.1090/S0002-9947-1973-0335758-1)
- S. M. Ulam, *A Collection of Mathematical Problems*, Interscience Tracts in Pure and Applied Mathematics 8, Interscience, New York, 1960 (no DOI).
