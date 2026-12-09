# Mei–Montanari proportional-limit risk for nonlinear Gaussian-process targets

In the proportional regime $N/d \to \psi_1$ and $n/d \to \psi_2$ on the sphere $\mathbb{S}^{d-1}(\sqrt{d})$, the expected prediction risk of random-features ridge regression for a target with a centered isotropic Gaussian-process nonlinear component $f_d^{\mathrm{NL}}$ converges to $F_1^2 \mathscr{B} + (\tau^2 + F_*^2)\mathscr{V} + F_*^2$.

Under the random-features ridge regression model on $\mathbb{S}^{d-1}(\sqrt{d})$ with activation $\sigma$ obeying Mei–Montanari Assumption 1 ($|\sigma(u)|, |\sigma'(u)| \le c_0 e^{c_1 |u|}$ and $\mu_0, \mu_1, \mu_* \ne 0$), suppose the target decomposes as $f_d(x) = \beta_{d, 0} + \langle \beta_{d, 1}, x \rangle + f_d^{\mathrm{NL}}(x)$ satisfying Mei–Montanari Assumption 3: $\|\beta_{d, 1}\|_2^2 \to F_1^2$, $f_d^{\mathrm{NL}}$ is an independent centered isotropic Gaussian process on $\mathbb{S}^{d-1}(\sqrt{d})$ orthogonal to degree-$\le 1$ polynomials with $\mathbb{E}[f_d^{\mathrm{NL}}(x)^2] \to F_*^2$, and noise $\varepsilon_i$ has variance $\tau^2$ with finite fourth moment. Fix $\lambda > 0$ and set $\zeta = \mu_1 / \mu_*$.

Then as $n, N, d \to \infty$ with $N/d \to \psi_1 \in (0, \infty)$ and $n/d \to \psi_2 \in (0, \infty)$ (Mei–Montanari Theorem 2, Equation (21)),

$$
\mathbb{E}_{X, \Theta, \varepsilon, f_d^{\mathrm{NL}}}\bigl[R_{\mathrm{RF}}(f_d, X, \Theta, \lambda)\bigr] - \Bigl(F_1^2 \, \mathscr{B}(\zeta, \psi_1, \psi_2, \lambda / \mu_*^2) + (\tau^2 + F_*^2) \, \mathscr{V}(\zeta, \psi_1, \psi_2, \lambda / \mu_*^2) + F_*^2\Bigr) = o_d(1),
$$

where $\mathscr{B}$ and $\mathscr{V}$ are the deterministic bias and variance functions of Definition 1 (extending the linear-target Theorem 1 to Gaussian-process nonlinear targets).

## Depends on

- [Precise high-dimensional asymptotics of random-features ridge regression](../double-descent-and-overparameterized-regression/random-features-double-descent.md)
- [Coupled Stieltjes fixed-point equations for random-features ridge regression](stieltjes-self-consistent-equations-rf.md)
- [Block-matrix linearization of the random-features ridge resolvent](block-matrix-linearization-rf-resolvent.md)

## Proof depends on

- [Block-matrix linearization of the random-features ridge resolvent](block-matrix-linearization-rf-resolvent.md)
- [Asymptotic spectrum of nonlinear random-feature Gram matrices](nonlinear-random-feature-gram-spectrum.md)
- [Universality of the Gaussian equivalence principle for random features](gaussian-equivalence-principle-universality.md)

## Expansion

A complete expansion develops Theorem 2 of Mei and Montanari (2022) for Gaussian-process nonlinear targets:

1. **Expectation over the isotropic Gaussian-process component.** Average the risk over $f_d^{\mathrm{NL}}$ using its spherical-harmonic covariance kernel, showing its covariance matrix concentrates around $F_*^2 I_n$ in operator norm.
2. **Stieltjes evaluation of the block resolvent.** Prove via leave-one-out arguments (Section 10) that the normalized trace $M_d(\xi; q)$ of the five-parameter block matrix $A(q)$ converges in probability to the solution of the coupled Stieltjes fixed-point equations.
3. **Derivative extraction of $\Psi_1, \Psi_2, \Psi_3$.** Differentiate the limiting log-determinant $G_d(\xi; q)$ via Proposition 8.2 and Vitali's convergence theorem to obtain the explicit bias and variance functions $\mathscr{B}$ and $\mathscr{V}$.

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Theorem 2, Equation (21), and Remark 4. <https://doi.org/10.1002/cpa.22008>
