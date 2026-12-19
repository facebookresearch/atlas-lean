# Chen-Doty-Reeves-Soloveichik theorem: rate-independent continuous CRNs compute exactly the positive-continuous piecewise-linear functions

Continuous chemical reaction networks that compute correctly whatever the rate laws compute exactly the continuous piecewise rational-linear functions that remain continuous on every face of the nonnegative orthant.

Let a continuous chemical reaction network have species concentrations in $\mathbb R_{\ge0}^\Lambda$, designated input species $X_1,\dots,X_k$ and output species $Y$. The network rate-independently computes $f:\mathbb R_{\ge0}^k\to\mathbb R_{\ge0}$ if from every initial state with input concentrations $x$ and no other species present, every fair trajectory in the sense of the source, with arbitrary admissible rate laws, has output concentration converging to $f(x)$. Call $f$ positive-continuous if for every $U\subseteq\{1,\dots,k\}$ the restriction of $f$ to $\{x: x_i>0\iff i\in U\}$ is continuous.

**Theorem (Chen, Doty, Reeves and Soloveichik, 2023).** Under the hypotheses above, $f$ is rate-independently computable if and only if $f$ is positive-continuous and piecewise rational-linear, that is, there are finitely many rational linear functions $g_1,\dots,g_p$ with:

$$
f(x)\in\{g_1(x),\dots,g_p(x)\}\quad\text{for every }x\in\mathbb R_{\ge0}^{k},\qquad g_j(x)=\textstyle\sum_{i=1}^{k}q_{ji}x_i,\ q_{ji}\in\mathbb Q .
$$

Rational linearity has no constant term, since the zero input must give zero output; continuity is required only within each face of the orthant, so jumps across faces, such as the indicator of $x_1>0$ times $x_2$, are allowed.

## Depends on

- [Piecewise-linear functions on `ℝⁿ`](../../../../AlgebraicGeometry/nonarchimedean-geometry/tropical-geometry/is-piecewise-linear.md)

## Proof depends on

- [Piecewise-linear functions on `ℝⁿ`](../../../../AlgebraicGeometry/nonarchimedean-geometry/tropical-geometry/is-piecewise-linear.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Continuous reaction networks, fair trajectories and rate-independent computation.
2. Positive-continuous piecewise rational-linear functions and their max-min representations on each face.
3. Constructions for minimum, maximum, addition and rational scaling, and composition of rate-independent modules.
4. Necessity: rate independence forces piecewise linearity and positive continuity.

## Sources

- [H.-L. Chen, D. Doty, W. Reeves and D. Soloveichik, *Rate-independent computation in continuous chemical reaction networks*, Journal of the ACM 70(3) (2023), Article 22.](https://doi.org/10.1145/3590776)
