# Minimal-energy blowup solution for the 3D energy-critical NLS

**Definition (Colliander et al., §4.1, Definition 4.2).** Consider $(i\partial_t+\Delta)u=|u|^4u$ on $\mathbb R^3$. For a spatial profile $f\in\dot H^1(\mathbb R^3)$, its energy is

$$
E(f)=\frac12\int_{\mathbb R^3}|\nabla f(x)|^2\,dx+\frac16\int_{\mathbb R^3}|f(x)|^6\,dx.
$$

For $A\ge 0$, let $M(A)$ be the supremum of $\lVert v\rVert_{L^{10}_{t,x}(J\times\mathbb R^3)}$ over compact intervals $J$ and solutions $v$ that are Schwartz in space at each time of $J$ and have conserved energy at most $A$. In the induction-on-energy contradiction setup, assume $0<E_{\mathrm{crit}}<\infty$, with $M(E_{\mathrm{crit}})=+\infty$ and $M(A)<\infty$ for $0\le A<E_{\mathrm{crit}}$.

For any $\eta_6>0$, a **minimal-energy blowup solution with parameter $\eta_6$** is a solution $u$ on a compact interval $I_*$ that is Schwartz in space at each time of $I_*$ and satisfies

$$
\frac12 E_{\mathrm{crit}}\le E(u(t))\le E_{\mathrm{crit}}\quad(t\in I_*),\qquad
\lVert u\rVert_{L^{10}_{t,x}(I_*\times\mathbb R^3)}>\eta_6^{-1}.
$$

Here blowup refers to the large spacetime norm on the interval, not to a singularity within it.

## Depends on

- [Gagliardo–Nirenberg–Sobolev inequality](../../function-spaces/gagliardo-nirenberg-inequality/gagliardo-nirenberg-sobolev-inequality.md)

## Sources

- J. Colliander, M. Keel, G. Staffilani, H. Takaoka, and T. Tao, *Global well-posedness and scattering for the energy-critical nonlinear Schrödinger equation in $\mathbb R^3$*, Ann. of Math. 167(3) (2008), 767–865, [DOI: 10.4007/annals.2008.167.767](https://doi.org/10.4007/annals.2008.167.767), §4.1, pp. 793–795, especially Definition 4.2 and equations (4.1)–(4.2).
