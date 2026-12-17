# Mei–Montanari proportional-limit risk for nonlinear Gaussian-process targets

In the proportional regime $N/d \to \psi_1$ and $n/d \to \psi_2$ on the sphere $\mathbb{S}^{d-1}(\sqrt{d})$, the prediction risk of random-features ridge regression for a target with a centered isotropic Gaussian-process nonlinear component $f_d^{\mathrm{NL}}$ converges in $L^1$ to $F_1^2 \mathscr{B} + (\tau^2 + F_*^2)\mathscr{V} + F_*^2$.

Under the random-features ridge regression model on $\mathbb{S}^{d-1}(\sqrt{d})$ with activation $\sigma$ obeying Mei–Montanari Assumption 1 ($|\sigma(u)|, |\sigma'(u)| \le c_0 e^{c_1 |u|}$ and $\mu_0, \mu_1, \mu_* \ne 0$), suppose the target decomposes as $f_d(x) = \beta_{d, 0} + \langle \beta_{d, 1}, x \rangle + f_d^{\mathrm{NL}}(x)$ satisfying Mei–Montanari Assumption 3: $\beta_{d, 0} \in \mathbb{R}$ and $\beta_{d, 1} \in \mathbb{R}^d$ deterministic with $\beta_{d, 0}^2 \to F_0^2$ and $\|\beta_{d, 1}\|_2^2 \to F_1^2$, $f_d^{\mathrm{NL}}$ is an independent centered isotropic Gaussian process on $\mathbb{S}^{d-1}(\sqrt{d})$ orthogonal to degree-$\le 1$ polynomials with $\mathbb{E}[f_d^{\mathrm{NL}}(x)^2] \to F_*^2$, and the noise $\varepsilon_i$ is i.i.d., independent of the covariates, with mean zero, variance $\tau^2$ and finite fourth moment. Fix $\lambda > 0$ and set $\zeta = \mu_1 / \mu_*$.

Then as $n, N, d \to \infty$ with $N/d \to \psi_1 \in (0, \infty)$ and $n/d \to \psi_2 \in (0, \infty)$ (Mei–Montanari Theorem 2, Equation (21)),

$$
\mathbb{E}_{X, \Theta, \varepsilon, f_d^{\mathrm{NL}}}\Bigl| R_{\mathrm{RF}}(f_d, X, \Theta, \lambda) - \Bigl(F_1^2 \, \mathscr{B}(\zeta, \psi_1, \psi_2, \lambda / \mu_*^2) + (\tau^2 + F_*^2) \, \mathscr{V}(\zeta, \psi_1, \psi_2, \lambda / \mu_*^2) + F_*^2\Bigr) \Bigr| = o_d(1),
$$

where $\mathscr{B}$ and $\mathscr{V}$ are the deterministic bias and variance functions of Definition 1 (extending the linear-target Theorem 1 to Gaussian-process nonlinear targets).

## Depends on


- [Precise high-dimensional asymptotics of random-features ridge regression](../double-descent-and-overparameterized-regression/random-features-double-descent.md)
- [Coupled Stieltjes fixed-point equations for random-features ridge regression](stieltjes-self-consistent-equations-rf.md)
- [Block-matrix linearization of the random-features ridge resolvent](block-matrix-linearization-rf-resolvent.md)
- [Random-features ridge regression model in the proportional regime](random-features-ridge-model.md)
- [Gaussian Hermite activation parameters for random features](hermite-activation-decomposition-parameters.md)
- [Exact prediction-risk identity for spherical random-features ridge regression](spherical-ridge-exact-risk-identity.md), for the definition of the prediction risk $R_{\mathrm{RF}}$
- [Covariance of the nonlinear Gaussian target on the sphere](spherical-nonlinear-gp-covariance.md)
- [Mei–Montanari proportional ridge bias–variance pair](mei-montanari-ridge-bias-variance.md)

## Proof depends on


- [Block-matrix linearization of the random-features ridge resolvent](block-matrix-linearization-rf-resolvent.md)
- [Asymptotic spectrum of nonlinear random-feature Gram matrices](asymptotic-spectrum-of-nonlinear-random-feature-gram.md)
- [Universality of the Gaussian equivalence principle for random features](gaussian-equivalence-principle-universality.md)
- [Exact prediction-risk identity for spherical random-features ridge regression](spherical-ridge-exact-risk-identity.md)

## Expansion

The spherical model prerequisite is the estimator of Equations (1)–(2), with an unscaled feature predictor and penalty $(N\lambda/d)\|a\|_2^2$ added to the mean squared training loss, and the prediction risk of Equation (3), which averages squared error against $f_d$ over a fresh uniform point while holding the target, training covariates, feature directions, and realized training noise fixed. The page of the finite-sample identity states these conventions explicitly and defines the prediction risk, so it is a dependency of the statement as well as of the proof.

The limit prerequisite is Assumption 2, Equation (10): positive-integer sequences $N=N(d)$ and $n=n(d)$ satisfy $N(d)/d\to\psi_1$ and $n(d)/d\to\psi_2$ in $(0,\infty)$ as the positive integer $d\to\infty$. In Equation (21), $o_d(1)$ means a quantity tending to zero along those sequences with $\lambda>0$ fixed. Remark 4 identifies the zero nonlinear-component case with the linear-target result; it does not establish the limit for arbitrary deterministic nonlinear targets or uniform convergence over compact sets of ridge parameters.

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Theorem 2, Equation (21), and Remark 4. <https://doi.org/10.1002/cpa.22008>
