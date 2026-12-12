# Kernel representation of causal time-homogeneous linear functionals

Let $\{H_t : t \in \mathbb R\}$ be a family of [continuous linear, regular, causal and time-homogeneous functionals](causal-time-homogeneous-linear-functionals-on-signals.md) on $\mathcal X = C_0(\mathbb R, \mathbb R^d)$. Then there is a Lebesgue-integrable $\rho = (\rho_1, \ldots, \rho_d) : [0, \infty) \to \mathbb R^d$, with $\|\rho\|_{L^1([0,\infty))} = \sum_{i=1}^d \int_0^\infty |\rho_i(s)| \, ds < \infty$, such that

$$
H_t(x) = \int_0^\infty x_{t-s}^\top \rho(s) \, ds \qquad \text{for all } t \in \mathbb R \text{ and } x \in \mathcal X.
$$

In particular, $\sup_t \|H_t\| = \|\rho\|_{L^1([0,\infty))}$, and $t \mapsto H_t(x)$ is continuous for every $x \in \mathcal X$.

## Depends on

- [Continuous linear, causal, regular and time-homogeneous functionals on signals](causal-time-homogeneous-linear-functionals-on-signals.md)

## Proof depends on

- [Jordan decomposition of a finite signed measure](../../../../MeasureTheory/signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md)
- [Regular measures](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Radon–Nikodym theorem for finite signed measures](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md)

## Expansion

The source's proof starts from the Riesz–Markov–Kakutani representation of a continuous linear functional $H$ on $C_0(\mathbb R, \mathbb R^d)$ by a vector $\mu = (\mu_1, \ldots, \mu_d)$ of finite regular signed Borel measures, with $H(x) = \sum_i \int x_{s,i} \, d\mu_i(s)$ and $\|H\| = \sum_i |\mu_i|(\mathbb R)$ (its Theorem 14, citing Rudin, *Real and Complex Analysis*, Theorem 6.19). A page for that representation, placed with the measure-theory pages, is the missing proof prerequisite. Causality and time-homogeneity then give a single measure on $[0, \infty)$; regularity, inner regularity and dominated convergence show that it is absolutely continuous with respect to Lebesgue measure, and the Radon–Nikodym theorem gives $\rho$.

## Sources

- Z. Li, J. Han, W. E and Q. Li, *Approximation and optimization theory for linear continuous-time recurrent neural networks*, Journal of Machine Learning Research 23(42) (2022), 1–85, <https://jmlr.org/papers/v23/21-0368.html>: Lemma 15 and its proof, pp. 15–16, with Theorem 14, p. 15.
