# Cyclic monotonicity and frontier interpolation classes

Characterizing finite-point interpolability without function values (Rockafellar's cyclic monotonicity), for jointly strongly monotone and Lipschitz non-gradient operators, and for constrained-domain or non-Euclidean Bregman classes requires cycle inequalities, existential potentials, or non-pairwise conditions beyond quadratic two-point bounds.

Let $H$ be a real Hilbert space and let $I$ be a finite index set. When function values $\{f_i\}_{i \in I}$ are omitted from the sample data $\{(x_i, g_i)\}_{i \in I}$, interpolability by a subdifferential $\partial f$ of a function $f \in \mathcal{F}_{0, \infty}(H)$ is characterized by Rockafellar's $k$-cyclic monotonicity inequalities

$$
\sum_{m=1}^{k} \langle g_{i_m}, x_{i_{m+1}} - x_{i_m} \rangle \le 0 \qquad (i_{k+1} = i_1)
$$

for all finite cycles $(i_1, \dots, i_k)$ in $I$. Similarly, exact interpolation for gradient-only smooth convex samples (without function values), for Bregman relatively smooth classes, and for operators that are jointly $\mu$-strongly monotone and $L$-Lipschitz without being shifted-cocoercive requires either existential auxiliary variables (such as potential values $f_i$) or non-pairwise cycle and semidefinite constraints.

## Expansion

To break this frontier node into self-contained leaves, expand into:

- Rockafellar's theorem characterizing subdifferentials of proper lower semicontinuous convex functions via maximal cyclic monotonicity (constructing potential values $f_i$ from shortest-path cycle-free sums).
- Exact interpolation conditions for indicator functions of closed convex sets and support functions of bounded convex sets (Taylor–Hendrickx–Glineur 2017, Section 3.2).
- Exact interpolation conditions for $M$-Lipschitz continuous convex functions (bounded subgradients $\|g_i\| \le M$) and convex functions on bounded-diameter domains.
- Exact interpolation for Bregman relatively smooth convex functions and jointly $\mu$-strongly monotone $L$-Lipschitz non-gradient operators (where pairwise conditions fail to be sufficient).

## Depends on

- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](smooth-strongly-convex-interpolation-conditions.md)
- [Exact interpolation conditions for maximally monotone operators](monotone-operator-interpolation-conditions.md)
- [Exact interpolation conditions for cocoercive and strongly monotone operators](cocoercive-and-strongly-monotone-operator-interpolation.md)

## Proof depends on

- [Convex interpolability via piecewise-linear extension](convex-interpolability-via-piecewise-linear-extension.md)
- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](smooth-strongly-convex-interpolation-conditions.md)
- [Exact interpolation conditions for maximally monotone operators](monotone-operator-interpolation-conditions.md)

## Sources

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 24.8, [doi:10.1515/9781400873173](https://doi.org/10.1515/9781400873173).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," *SIAM Journal on Optimization* 27(3):1283–1313, 2017, Section 3, [doi:10.1137/16M108104X](https://doi.org/10.1137/16M108104X).
- E. K. Ryu, A. B. Taylor, C. Bergeling, and P. Giselsson, "Operator splitting performance estimation: tight contraction factors and optimal parameter selection," *SIAM Journal on Optimization* 30(3):2251–2271, 2020, Section 2, [doi:10.1137/19M1304854](https://doi.org/10.1137/19M1304854).
