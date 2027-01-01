# Peters-Buhlmann: Gaussian structural equation models with equal error variances are identifiable

Linear Gaussian structural equation models whose errors share one variance are identifiable: the joint law determines the DAG and its coefficients, not only the Markov equivalence class.

**Theorem (Peters–Bühlmann).** Let $X\in\mathbb R^p$ satisfy $X=BX+\varepsilon$ where $B$ is supported on the edges of a DAG $G$ (so $B_{jk}\neq0$ iff $k\to j$), and $\varepsilon\sim N_p(0,\sigma^2I_p)$ with $\sigma>0$. If $X$ also satisfies $X=B'X+\varepsilon'$ with $B'$ supported on a DAG $G'$ and $\varepsilon'\sim N_p(0,\sigma'^2I_p)$, $\sigma'>0$, then $G'=G$, $B'=B$ and $\sigma'=\sigma$. Equivalently, the covariance $\Sigma=\sigma^2(I-B)^{-1}(I-B)^{-\top}$ determines $(G,B,\sigma^2)$.

## Expansion

Order the variables so that a sink of $G$ is last; equal error variances imply that the conditional variance of a sink given all other variables equals $\sigma^2$, which is the maximum of all such conditional variances, while any non-sink has strictly smaller conditional variance. Removing a sink and recursing identifies a topological order, and regression then recovers $B$. A good expansion adds pages for conditional variances in linear SEMs, the sink lemma and the recursive identification of the order.

## Depends on

- [Recursive linear structural equations have a unique solution](../../causal-inference/finite-node-linear-structural-equation-models-an/eq-solve-iff.md)
- [Full causal identifiability of LiNGAM](../../../../Probability/causal-inference/heavy-tailed-and-max-linear-causal-discovery/lingam-identifiability-theorem.md)
- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)

## Proof depends on

- [Recursive linear structural equations have a unique solution](../../causal-inference/finite-node-linear-structural-equation-models-an/eq-solve-iff.md)
- [Partial correlation from the precision matrix](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/partial-correlation-eq.md)

## Sources

- J. Peters, P. Buhlmann, *Identifiability of Gaussian structural equation models with equal error variances*, Biometrika 101(1):219-228, 2014. Theorem 1. <https://doi.org/10.1093/biomet/ast043>
