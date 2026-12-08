# Taylor–Aris diffusivity enhancement $D_{\mathrm{eff}} > 1$ in a non-reversible shear flow

Dropping reversibility reverses the Lifson–Jackson bound: a mean-zero divergence-free shear flow on $\mathbb{T}^2$ strictly enhances longitudinal effective diffusivity to $D_{\mathrm{eff},11} = 1 + \int_0^1 (\phi'(y_2))^2\,dy_2 > 1$.

Let $u \in C^\infty(\mathbb{T}^1, \mathbb{R})$ have zero mean ($\int_0^1 u(y_2)\,dy_2 = 0$), let $x_0 \in \mathbb{R}^2$, and let $(X^\varepsilon_t)_{t \ge 0}$ be the two-dimensional periodic shear-flow diffusion $dX^{\varepsilon,1}_t = \varepsilon^{-1} u(X^{\varepsilon,2}_t/\varepsilon)\,dt + \sqrt{2}\,dW^{(1)}_t$, $dX^{\varepsilon,2}_t = \sqrt{2}\,dW^{(2)}_t$ started at $X^\varepsilon_0 = x_0$. Let $\phi \in C^\infty(\mathbb{T}^1, \mathbb{R})$ be the unique mean-zero $1$-periodic solution of the one-dimensional Poisson equation

$$
\phi''(y_2) = -u(y_2) \qquad \text{on } \mathbb{T}^1.
$$

**Theorem (Hypothesis-removal counterexample: shear-flow enhancement).** The periodic cell corrector on $\mathbb{T}^2$ is $\chi(y_1, y_2) = (\phi(y_2), 0)$, and for every finite horizon $T > 0$, as $\varepsilon \downarrow 0$ the process $(X^\varepsilon_t)_{t \in [0, T]}$ converges weakly in $C([0, T], \mathbb{R}^2)$ to $(x_0 + \sqrt{2 D_{\mathrm{eff}}}\, \bar{W}_t)_{t \in [0, T]}$ with diagonal homogenized diffusion tensor

$$
D_{\mathrm{eff}} = \begin{pmatrix} 1 + \int_0^1 \bigl(\phi'(y_2)\bigr)^2\, dy_2 & 0 \\ 0 & 1 \end{pmatrix}.
$$

Whenever $u$ is not identically zero, $\phi'$ is not identically zero and therefore $D_{\mathrm{eff}, 11} > 1$ strictly, demonstrating that the Lifson–Jackson upper bound $D_{\mathrm{eff}} \le 1$ depends essentially on reversibility. In particular, for the explicit shear profile $u(y_2) = A\cos(2\pi y_2)$ ($A \neq 0$), $\phi(y_2) = \frac{A}{4\pi^2}\cos(2\pi y_2)$ and $\phi'(y_2) = -\frac{A}{2\pi}\sin(2\pi y_2)$, giving

$$
D_{\mathrm{eff}, 11} = 1 + \frac{A^2}{8\pi^2} > 1.
$$

## Depends on

- [Non-reversible divergence-free shear-flow diffusion on $\mathbb{T}^2$](divergence-free-shear-flow-diffusion-on-t2.md)
- [Periodic diffusive homogenization invariance principle](../fast-slow-averaging-and-homogenization/periodic-diffusive-homogenization-invariance-principle.md)
- [Variational bounds on effective diffusivity for reversible and divergence-free drifts](../fast-slow-averaging-and-homogenization/symmetric-antisymmetric-variational-bound-on-diffusivity.md)
- [Strict slowing of macroscopic diffusion by a non-constant periodic potential](strict-diffusivity-slowing-in-nonconstant-periodic-potentials.md)

## Proof depends on

- [Non-reversible divergence-free shear-flow diffusion on $\mathbb{T}^2$](divergence-free-shear-flow-diffusion-on-t2.md)
- [Periodic diffusive homogenization invariance principle](../fast-slow-averaging-and-homogenization/periodic-diffusive-homogenization-invariance-principle.md)
- [Variational bounds on effective diffusivity for reversible and divergence-free drifts](../fast-slow-averaging-and-homogenization/symmetric-antisymmetric-variational-bound-on-diffusivity.md)

## Sources

- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 13, Section 13.6.2, Eq. (13.6.11), [Springer](https://doi.org/10.1007/978-0-387-73829-1).
- A. Fannjiang and G. Papanicolaou, *Convection Enhanced Diffusion for Periodic Flows*, SIAM J. Appl. Math. 54 (1994), 333–408, Section 2, [SIAM](https://doi.org/10.1137/S0036139992236785).
