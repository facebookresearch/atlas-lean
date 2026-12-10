# Stability of the infected HIV equilibrium

This page asks for which values of the burst size $N$ and the logistic proliferation rate $r$ the spatially constant infected steady state of an HIV model is asymptotically stable. In this model, CD4 T cells grow logistically and only the free virus diffuses. The page also asks whether viral diffusion changes the answer.

**Model.** On the square $\Omega_\ell = (0,\ell)^2$ with periodic boundary conditions for the virus, consider uninfected CD4 T cells $T$, infected T cells $I$ and free virus $V$:

$$\frac{\partial T}{\partial t} = \alpha - \mu_T T + rT\Big(1 - \frac{T}{T_{\max}}\Big) - \gamma VT, \qquad \frac{\partial I}{\partial t} = \gamma VT - \mu_I I, \qquad \frac{\partial V}{\partial t} = N\mu_I I - \mu_V V + d_V \Delta V.$$

Only the virus diffuses. Here $\alpha$ is the production rate of uninfected T cells. The numbers $\mu_T$, $\mu_I$ and $\mu_V$ are the death or clearance rates of uninfected cells, infected cells and virus, and $\gamma$ is the infection rate. $N$ is the number of virions produced by an infected cell, $r$ is the logistic proliferation rate, $T_{\max}$ is the T-cell level at which proliferation shuts off, and $d_V$ is the viral diffusion coefficient. The parameters $\alpha, \gamma, \mu_T, \mu_I, \mu_V, d_V$ are fixed positive numbers with $\mu_I > \mu_T$. The burst size $N > 0$ and the logistic proliferation rate $r \ge 0$ are the bifurcation parameters. $T_{\max}$ is taken large compared with every combination of the other parameters of the same dimension (in particular $T_{\max} > \alpha/\mu_T$). The net proliferation rate $r - \mu_T$ may have either sign.

**Infected state and threshold.** Put

$$T_0(r) = \frac{r - \mu_T + \sqrt{(r - \mu_T)^2 + 4\alpha r/T_{\max}}}{2r}\, T_{\max}, \qquad R_0(N, r) = \frac{\gamma N T_0(r)}{\mu_V},$$

and let $\mathcal{I} = \{(N,r) : R_0 > 1\}$. The infected steady state $\mathbf{X}_i = (T_i, I_i, V_i)$ is spatially constant, with

$$T_i = \frac{\mu_V}{\gamma N}, \qquad V_i = \frac{\alpha N}{\mu_V} - \frac{\mu_T}{\gamma} + \frac{r}{\gamma}\Big(1 - \frac{\mu_V}{\gamma N T_{\max}}\Big), \qquad I_i = \frac{\mu_V}{N\mu_I}V_i.$$

**Zero-mode Hurwitz determinant.** For $(N,r) \in \mathcal{I}$, linearize the model at $\mathbf{X}_i$ and restrict to spatially homogeneous perturbations (the zero Fourier mode). The characteristic polynomial is

$$p_0(\lambda) = \lambda^3 + d_{1,0}\lambda^2 + d_{2,0}\lambda + d_{3,0}, \qquad d_{1,0} = a + \mu_I + \mu_V, \quad d_{2,0} = a(\mu_I + \mu_V), \quad d_{3,0} = \gamma\mu_I\mu_V V_i,$$

where $a = \frac{\mu_V r}{\gamma N T_{\max}} + \frac{\alpha\gamma N}{\mu_V}$. Its second Hurwitz determinant is $D_{2,0}(N,r) = d_{1,0}d_{2,0} - d_{3,0}$. For fixed $N$, $\gamma^2\mu_V^2N^2T_{\max}^2\,D_{2,0}(N,r) = A_0r^2 + B_0(N)r + C_0(N)$ is a quadratic polynomial in $r$ with leading coefficient $A_0 = \mu_V^4(\mu_I + \mu_V) > 0$. Let $N_{2,0}$ be the larger of the two positive zeros of its discriminant $B_0(N)^2 - 4A_0C_0(N)$, seen as a function of $N$. For $N \ge N_{2,0}$, let $r_{1,0}(N) \le r_{2,0}(N)$ be the two real roots in $r$ of $A_0r^2 + B_0(N)r + C_0(N)$.

**Theorem.** For $T_{\max}$ large enough there is a closed unbounded set $\mathcal{P} \subset \mathcal{I}$, of the form $\mathcal{P} = \{(N,r) : N \ge N_{2,0},\ r_{1,0}(N) \le r \le r_{2,0}(N)\}$, on which the second Hurwitz determinant of the spatially homogeneous (zero-mode) characteristic polynomial is non-positive, such that $\mathbf{X}_i$ is asymptotically stable for $(N,r) \in \mathcal{I} \setminus \mathcal{P}$ and unstable in the interior of $\mathcal{P}$.

## Depends on

- [Equilibria of the HIV model with viral diffusion](equilibria-of-the-hiv-model-with-viral-diffusion.md)

## Proof depends on

- [Routh–Hurwitz criterion for cubic polynomials](../../../../Analysis/control-theory/feedback-stability-and-classical-design/routh-hurwitz-criterion-for-cubic-polynomials.md)

## Expansion

The linearization at $\mathbf{X}_i$ is a sectorial operator on $(L^2)^3$ generating an analytic semigroup, so the linearized stability principle applies. Expanding the resolvent equation in the Fourier modes of the periodic Laplacian, with eigenvalues $-\lambda_k$, $\lambda_k = 4\pi^2(k_1^2 + k_2^2)/\ell^2$, reduces the spectrum to the roots of a family of cubic polynomials, one per mode, in which $d_V\lambda_k$ is added to the viral clearance rate. Each mode is analysed with the Routh–Hurwitz criterion. The first and third Hurwitz determinants stay positive in $\mathcal{I}$, while the second is negative only on a set $\mathcal{P}_k$. These sets are nested, $\mathcal{P}_{K_2} \subseteq \cdots \subseteq \mathcal{P}_1 \subseteq \mathcal{P}_0 = \mathcal{P}$, and empty for large $k$, so the zero mode is the first to destabilize.

So the stability of the infected state is decided by the zero Fourier mode, exactly as in the model without diffusion: viral diffusion does not enlarge the stability region.

## Sources

- C.-M. Brauner, X. Fan and L. Lorenzi, "Two-dimensional stability analysis in a HIV model with quadratic logistic growth term", arXiv:1211.0136 (2012): Theorem 3.2 (Section 3), with the set $\mathcal{P} = \mathcal{P}_0$ of Proposition 3.7. <https://doi.org/10.48550/arXiv.1211.0136>. Published version: Communications on Pure and Applied Analysis 12(5) (2013), 1813–1844, <https://doi.org/10.3934/cpaa.2013.12.1813>; the locators above refer to the arXiv version.
