# Kernel representation of causal time-homogeneous linear functionals

Let $\{H_t : t \in \mathbb R\}$ be a family of [continuous linear, regular, causal and time-homogeneous functionals](causal-time-homogeneous-linear-functionals-on-signals.md) on $\mathcal X = C_0(\mathbb R, \mathbb R^d)$. Then there is a Lebesgue-integrable $\rho = (\rho_1, \ldots, \rho_d) : [0, \infty) \to \mathbb R^d$, with $\|\rho\|_{L^1([0,\infty))} = \sum_{i=1}^d \int_0^\infty |\rho_i(s)| \, ds < \infty$, such that

$$
H_t(x) = \int_0^\infty x_{t-s}^\top \rho(s) \, ds \qquad \text{for all } t \in \mathbb R \text{ and } x \in \mathcal X.
$$

In particular, $\sup_t \|H_t\| = \|\rho\|_{L^1([0,\infty))}$, and $t \mapsto H_t(x)$ is continuous for every $x \in \mathcal X$. The kernel $\rho$ is unique up to Lebesgue-null sets.

## Depends on

- [Continuous linear, causal, regular and time-homogeneous functionals on signals](causal-time-homogeneous-linear-functionals-on-signals.md)

## Proof depends on

- [Riesz–Markov–Kakutani representation of the dual of $C_0(X)$](../../../../MeasureTheory/integration/compact-riesz-representations/dual-of-c0-of-a-locally-compact-space.md)
- [Jordan decomposition of a finite signed measure](../../../../MeasureTheory/signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md)
- [Regular measures](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Radon–Nikodym theorem for finite signed measures](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md)

## Proof outline

Applying the Riesz–Markov–Kakutani representation to each coordinate gives, for each $t$, finite regular signed Borel measures $\mu_{t,1}, \ldots, \mu_{t,d}$ with $H_t(x) = \sum_i \int x_{s,i} \, d\mu_{t,i}(s)$ and $\|H_t\| = \sum_i |\mu_{t,i}|(\mathbb R)$. Causality and time-homogeneity give a single vector $\mu$ of measures on $[0, \infty)$ with $H_t(x) = \int_0^\infty x_{t-s}^\top \, d\mu(s)$. Regularity, inner regularity and dominated convergence show that each $\mu_i$ is absolutely continuous with respect to Lebesgue measure, and the Radon–Nikodym theorem gives $\rho$.

## Sources

- Z. Li, J. Han, W. E and Q. Li, *Approximation and optimization theory for linear continuous-time recurrent neural networks*, Journal of Machine Learning Research 23(42) (2022), 1–85, <https://jmlr.org/papers/v23/21-0368.html>: Lemma 15 and its proof, pp. 15–16, with Theorem 14, p. 15; the uniqueness of the representing measures (Theorem 14 and (43)) and of their densities ((49)), pp. 15–16.
