# Long-time perturbation for the 3D energy-critical NLS

**Lemma (Colliander et al., §3.4, Lemma 3.10, critical-norm estimate).** For every $M,B,D>0$ there exist constants $\varepsilon_*(M,B,D)>0$ and $C(M,B,D)>0$ depending only on $M,B,D$ with the following property. Let $I$ be a compact time interval and $t_0\in I$. Suppose $\widetilde u$ satisfies the forced defocusing quintic Schrödinger equation on $I\times\mathbb R^3$, with forcing $e$:

$$
(i\partial_t+\Delta)\widetilde u=|\widetilde u|^4\widetilde u+e,\qquad
\lVert\widetilde u\rVert_{L^{10}_{t,x}}\le M,\qquad
\lVert\widetilde u\rVert_{L_t^\infty\dot H_x^1}\le B.
$$

Assume also that $\widetilde u$ is continuous in time with values in $\dot H^1(\mathbb R^3)$, and let $\widetilde u(t_0)$ be its value at $t_0$ in this sense. Let $u_0\in\dot H^1(\mathbb R^3)$ satisfy $\lVert u_0-\widetilde u(t_0)\rVert_{\dot H^1}\le D$. Assume that for some $0<\varepsilon<\varepsilon_*(M,B,D)$,

$$
\lVert\nabla e^{i(t-t_0)\Delta}(u_0-\widetilde u(t_0))\rVert_{L_t^{10}L_x^{30/13}}\le\varepsilon,\qquad
\lVert\nabla e\rVert_{L_t^2L_x^{6/5}}\le\varepsilon.
$$

Then there is a solution $u$ of the unforced equation on $I$ with $u(t_0)=u_0$, and

$$
\lVert u-\widetilde u\rVert_{L^{10}_{t,x}}+\lVert\nabla(u-\widetilde u)\rVert_{L_t^{10}L_x^{30/13}}\le C(M,B,D)\varepsilon.
$$

All spacetime norms are taken on $I\times\mathbb R^3$, and $e^{is\Delta}$ is the free Schrödinger propagator. The smallness condition applies to the free evolution of the initial discrepancy, not to its energy norm.

## Depends on

- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](free-schrodinger-propagator-dispersive-decay.md)

## Proof depends on

- [Strichartz estimates for Schrödinger and wave equations](schrodinger-wave-airy-strichartz-estimates.md)

## Sources

- J. Colliander, M. Keel, G. Staffilani, H. Takaoka, and T. Tao, *Global well-posedness and scattering for the energy-critical nonlinear Schrödinger equation in $\mathbb R^3$*, Ann. of Math. 167(3) (2008), 767–865, [DOI: 10.4007/annals.2008.167.767](https://doi.org/10.4007/annals.2008.167.767), §3.4, equation (3.13), p. 788, and Lemma 3.10, equations (3.25)–(3.27), pp. 790–791.
