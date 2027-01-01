# Bayesian calibration of a pulmonary arterial network model with a Gaussian-process mismatch term

This page defines a statistical model for calibrating a one-dimensional fluid-dynamics model of a pulmonary arterial
network against a measured pressure time series, in which the mismatch between model and data is a Gaussian process
rather than independent noise.

**Forward model.** In each vessel of a fixed network, the cross-sectional area $A(x, t)$, flow $q(x, t)$ and pressure
$p(x, t)$ satisfy

$$\frac{\partial A}{\partial t} + \frac{\partial q}{\partial x} = 0, \qquad
\frac{\partial q}{\partial t} + \frac{\partial}{\partial x}\left( \frac{q^2}{A} \right) + \frac{A}{\rho} \frac{\partial p}{\partial x}
= - \frac{2 \pi \mu r}{\rho \delta} \, \frac{q}{A},$$

with blood density $\rho > 0$, viscosity $\mu > 0$, vessel radius $r > 0$ and boundary-layer thickness $\delta > 0$, closed
either by the linear-elastic tube law or by a nonlinear one,

$$p = \frac43 \chi \left( \sqrt{\frac{A}{A_0}} - 1 \right) \qquad \text{or} \qquad
p = \chi \tan\!\left[ \frac{\pi}{\gamma} \left( \frac{A}{A_0} - 1 \right) \right],$$

where the area $A$ and the reference area $A_0$ are positive, $\gamma > 0$ is a parameter of the nonlinear law (whose formula needs
$\cos[(\pi/\gamma)(A/A_0 - 1)] \ne 0$), and the stiffness $\chi > 0$ is constant,
radius dependent through $\chi(r_0) = f_1 \exp(f_2 r_0) + f_3$, or vessel specific. At a junction the parent pressure at
its outlet equals each daughter's inlet pressure and the flow is conserved,
$p_p(L, t) = p_{d_1}(0, t) = p_{d_2}(0, t)$ and $q_p(L, t) = q_{d_1}(0, t) + q_{d_2}(0, t)$; each terminal vessel ends in
a three-element Windkessel,

$$\frac{dp(L, t)}{dt} - R_1 \frac{dq(L, t)}{dt} = q(L, t) \, \frac{R_1 + R_2}{R_2 C} - \frac{p(L, t)}{R_2 C},$$

whose parameters are nominal values scaled by global factors, $R_1^j = \psi_1 R_{01}^j$, $R_2^j = \psi_2 R_{02}^j$ and
$C^j = c \, C_0^j$, with $R_2^j > 0$, $C^j > 0$ and positive vessel lengths and radii. The positivity conditions and the
cosine condition are page restrictions; $\gamma > 0$ and $\chi > 0$ are the source's. These are the components of the
forward model; this page does not assert that they form a well-posed problem or describe a solver for it. Write
$m(\theta, t) \in \mathbb R^n$ for the supplied pressure predictions of the model at the measurement times
$t_1, \dots, t_n$, for biophysical parameters $\theta$ (stiffness and Windkessel parameters).

**Statistical models.** Let $y(t) = (y(t_1), \dots, y(t_n))$ be the measured pressures. Without a mismatch term,

$$y(t) = m(\theta, t) + u(t), \qquad u(t) \sim \mathrm{MVN}(0, \sigma^2 I), \quad \sigma^2 > 0,$$

so that the likelihood is that of $\mathrm{MVN}(m(\theta, t), \sigma^2 I)$. With a **model-mismatch term**,

$$y(t) = m(\theta, t) + \Gamma(t), \qquad \Gamma(t) = f(t) + u(t), \qquad
f \sim \mathrm{GP}(0, K \mid \eta), \quad u(t) \sim \mathrm{MVN}(0, \sigma_n^2 I),$$

where $f$ is a latent Gaussian process with zero mean and covariance $K$ depending on hyperparameters $\eta$, $f$ and $u$
are independent, and $\sigma_n^2 > 0$ is the residual noise variance. At the measurement times $K$ is the kernel matrix of the covariance function and $C = K + \sigma_n^2 I$. The likelihood is that of
$\mathrm{MVN}(m(\theta, t), C)$:

$$p(y \mid \theta, C) = \det(2\pi C)^{-1/2}
\exp\!\left( -\frac12 \big( y(t) - m(\theta, t) \big)^{\mathsf T} C^{-1} \big( y(t) - m(\theta, t) \big) \right).$$

Inference is Bayesian, with posterior

$$p(\theta, \eta \mid y) \propto p(y \mid \theta, \eta) \, p(\theta, \eta).$$

## Remarks

Background from the source, not part of the definition.

The kernel matrix is positive semidefinite, so $C$ is positive definite, and $y(t) - m(\theta, t) = f + u$ has the density of $\mathrm{MVN}(0, C)$; this makes the likelihood well defined.

The first model is the limiting case of the second with $f$ removed and $\sigma_n^2 = \sigma^2$. The mismatch
$\Gamma$ lumps together the discrepancy between the real system and the model and the error from assuming independent
noise for correlated measurement errors; the source does not separate them.

In the source the biophysical parameters have rescaled $\mathrm{Beta}(1, 1)$ priors on physiological ranges (a
hierarchical prior for vessel-specific stiffnesses), the covariance $K$ is a neural-network covariance function with
hyperparameters $w$ and $b$, and competing models are compared by information criteria computed from posterior samples.

## Expansion

State the neural-network covariance function with hyperparameters $w$ and $b$ from the primary text of reference [25]. Complete the standalone forward model with the Stokes boundary-layer velocity profile and thickness convention in equation (3.2), checking the branch ranges against the typeset equation: the transcribed ranges share an endpoint where the two expressions need not coincide. Keep the calibration statement focused on the statistical model by referring to the standalone forward-model page for the mechanical equations and boundary conditions.

## Depends on

- [Multivariate Gaussian density function](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-pdfreal.md), for the likelihoods of both error models
- [Kernel matrix](../../../../../ComputerScience/machine-learning/supervised-learning/gaussian-process-regression/kernel-matrix.md), for the covariance matrix of the latent process at the measurement times
- [Regularized kernel matrices are positive definite](../../../../../ComputerScience/machine-learning/supervised-learning/gaussian-process-regression/pos-def-kernel-matrix-add.md), for the positive definiteness of the regularized covariance matrix
- [Density of the targets in Gaussian-process regression](../../../../../ComputerScience/machine-learning/supervised-learning/gaussian-process-regression/map-targets-eq-with-density.md), for the density of the latent process plus noise, applied to the residual between data and model
- [Three-element Windkessel outflow condition](three-element-windkessel-outflow.md)
- [One-dimensional pulmonary arterial network equations](pulmonary-arterial-network-equations.md)

## Proof depends on

## Sources

- L. M. Paun, M. J. Colebank, M. S. Olufsen, N. A. Hill and D. Husmeier, "Assessing model mismatch and model selection
  in a Bayesian uncertainty quantification analysis of a fluid-dynamics model of pulmonary blood circulation", *Journal
  of the Royal Society Interface* 17(173) (2020), 20200886, <https://doi.org/10.1098/rsif.2020.0886>; published version
  (PubMed Central): Section 3.1, equations (3.1) and (3.3)–(3.8); Section 4.1, equations (4.1) and (4.3) (likelihoods); Section 4.2, equations (4.5)–(4.7) (statistical models); Section 4.3 (priors); Section 4.4, equation (4.8) (posterior).
