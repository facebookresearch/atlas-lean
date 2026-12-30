# Semiparametric convolution and efficiency bound theorem

When the tangent set is a convex cone, every regular estimator of a pathwise-differentiable functional $\psi(P)$ has an asymptotic law equal to the convolution of $\mathcal{N}(0, V^*)$ with a noise distribution, establishing $V^* = \mathbb{E}_{P_0}[\tilde{\psi}\tilde{\psi}^\top]$ as the sharp semiparametric variance lower bound.

Let $\mathcal{P}$ be a semiparametric model at $P_0$ whose [tangent set](parametric-submodels-and-semiparametric-tangent-space.md) $\dot{\mathcal{P}}_{P_0}$ is a convex cone with closed linear span $\mathcal{T}$, and let $\psi : \mathcal{P} \to \mathbb{R}^k$ be componentwise pathwise differentiable with [efficient influence function](efficient-influence-function-projection.md) $\tilde{\psi} \in \mathcal{T}^k$ and efficiency covariance $V^* = \mathbb{E}_{P_0}[\tilde{\psi}\tilde{\psi}^\top]$. An estimator sequence $\hat{\psi}_n$ is **regular** at $P_0$ if along every regular submodel $P_{1/\sqrt{n}}$ with score $s \in \dot{\mathcal{P}}_{P_0}$, $\sqrt{n}(\hat{\psi}_n - \psi(P_{1/\sqrt{n}}))$ converges in distribution under $P_{1/\sqrt{n}}^{\otimes n}$ to the same limit law $L$ independent of $s$.

**Theorem (van der Vaart 1998, Theorem 25.20; Newey 1990).** For every regular estimator sequence $\hat{\psi}_n$ of $\psi$ at $P_0$, there exists a probability distribution $M$ on $\mathbb{R}^k$ such that the limiting law $L$ decomposes as the convolution

$$
L = \mathcal{N}\bigl(0, V^*\bigr) * M.
$$

Consequently, for any regular asymptotically normal estimator with asymptotic covariance $V$, $V \succeq V^*$ in the Loewner positive-semidefinite order.

## Depends on

- [Parametric submodels, tangent space, and pathwise differentiability](parametric-submodels-and-semiparametric-tangent-space.md)
- [Efficient influence function as the orthogonal projection onto the tangent space](efficient-influence-function-projection.md)
- [Covariance matrix of a random vector](../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)
- [Multivariate normal distribution](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Convolution of probability measures](../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/conv.md)

## Proof depends on

- [Efficient influence function as the orthogonal projection onto the tangent space](efficient-influence-function-projection.md)
- [Hájek's convolution theorem](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/hajek-convolution.md): the one-dimensional case
- [Local asymptotic normality of dominated models differentiable in quadratic mean](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/qmd-lan-and-le-cam-lemmas/qmd-implies-local-asymptotic-normality.md)
- [Multivariate central limit theorem for square-integrable i.i.d. vectors](../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-multivariate-clt.md)
- [Weak convergence of locally asymptotically normal experiments with nonsingular information to the Gaussian shift](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/qmd-lan-and-le-cam-lemmas/lan-weak-convergence-to-gaussian-shift.md)
- [Hájek–Le Cam convolution theorem for regular estimators of the full multivariate shift](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/hajek-le-cam-multivariate-convolution-theorem.md)
- [Orthogonal projection onto a complete subspace](../../../Analysis/hilbert-spaces/of-complete-space.md)
- [Distance to a subspace as the norm of the projection residual](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/inf-dist-eq-norm-sub-star-projection.md)
- [Prokhorov's theorem on weak relative compactness of tight families of probability measures](../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Characteristic function of a Gaussian vector](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md)
- [Characteristic function of a sum of independent random vectors](../../../Probability/characteristic-functions/independence-and-characteristic-functions/char-fun-map-add-eq-mul.md)
- [Uniqueness of a finite measure from its characteristic function](../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)

## Expansion

- **Local asymptotic normality on finite score spans.** Let $s_1,\ldots,s_d$ be an orthonormal basis of the nonzero span $F$ of a finitely generated subcone of $\dot{\mathcal{P}}_{P_0}$. The required family consists of regular paths $t \mapsto P_{t,h}$ with score $\sum_j h_j s_j$ for each $h \in \mathbb{R}^d$ and $P_{t,0}=P_0$. The experiments $P_{1/\sqrt{n},h}^{\otimes n}$ must be locally asymptotically normal at zero with a common central sequence and identity information matrix.
- **Convolution for a linear target.** In these experiments, let $A_{ij}=\langle\tilde{\psi}_i,s_j\rangle_{L^2(P_0)}$. The required conclusion for a regular estimator of $Ah$ is $L=\mathcal{N}(0,AA^\top)*M_F$ for some probability law $M_F$ on $\mathbb{R}^k$, even when $A$ is rectangular or rank deficient. Here $AA^\top$ is the covariance of the componentwise projection of $\tilde{\psi}$ onto $F$.

## Sources

- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, [doi:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256), Chapter 25, Theorem 25.20 (pp. 365–367).
- Whitney K. Newey, "Semiparametric efficiency bounds", *Journal of Applied Econometrics* 5(2):99–135, 1990, [doi:10.1002/jae.3950050202](https://doi.org/10.1002/jae.3950050202), Section 2 (pp. 101–105).
