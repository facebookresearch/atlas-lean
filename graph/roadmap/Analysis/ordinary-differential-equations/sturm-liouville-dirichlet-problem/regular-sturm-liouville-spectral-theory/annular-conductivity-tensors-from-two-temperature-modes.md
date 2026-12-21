# Annular conductivity tensors from two temperature modes

On the known annulus $R_0<r<R_1$, fix the orientation and origin of the angle $\theta$. Use $y=\log(r/R_0)$ and $L=\log(R_1/R_0)$. As **model hypotheses**, the steady equation is $\operatorname{div}(K\nabla u)=0$, and the matrix of $K$ in the orthonormal frame $(e_r,e_\theta)$ is

$$K(y)=\begin{pmatrix} a(y)&c(y)\\ c(y)&b(y)\end{pmatrix},\qquad a>0,\quad ab-c^2>0.$$

The entries are real smooth on $[0,L]$. The inner boundary obeys $\nu\cdot K\nabla u+\alpha u=0$ with unknown constant $\alpha\ge0$ and outward normal $\nu=-e_r$. Thus $\alpha=0$ is an insulated inner circle. There is no interior source. In two separate experiments impose $u(R_1,\theta)=\cos(j\theta)$ for the labeled integers $j=n,m$, $1\le n<m$. For each radius measure the complex angular coefficient

$$F_j(y)=\frac1\pi\int_0^{2\pi}u(R_0e^y,\theta)e^{-ij\theta}\,d\theta.$$

These are two spatial mode profiles, not temporal frequencies or just two boundary flux readings. They determine $K$ and $\alpha$ up to **one common positive factor**, including the signed off-diagonal entry $c$. One outer conormal amplitude fixes that remaining factor. Magnitudes $|F_n|,|F_m|$ alone have an additional arbitrary smooth angular shear. In contrast, a single complex mode is insufficient even with all coefficients fixed near both boundary circles.

Here is the range test and reconstruction. Require smooth nowhere-zero complex $F_j$ on $[0,L]$, with $F_j(L)=1$. Put $H_j=|F_j|$ and require that $-\operatorname{Im}(F'_j/F_j)/j$ be the same function $\eta$ for both modes. Require $H'_j(0)/H_j(0)=\rho$ independent of $j$, with $\rho\ge0$. With primes denoting derivatives in $y$, form

$$ w_j=\frac{H'_j}{j^2H_j},\qquad E_j=\frac{H''_j}{j^2 H_j},\qquad \Delta=w_n-w_m.$$

Require $\Delta>0$ on $(0,L]$. The functions

$$p=\frac{E_m-E_n}{\Delta},\qquad q=E_n+p w_n$$

must extend smoothly to $[0,L]$, with $q>0$ throughout. These tests are necessary and sufficient. For every $C>0$, and only thus, the coefficients are

$$a(y)=C\exp\!\left(\int_0^y p(s)ds\right),\qquad c=a\eta,\qquad b=a(q+\eta^2),\qquad \alpha=C\rho/R_0.$$

In particular the quotient defining $p$ is not evaluated as a raw ratio at an insulated endpoint. There $\Delta(y)=(m^2-n^2)q(0)^2y^3/3+O(y^4)$: its cubic zero is exact and gives no further free parameter.

## Depends on

- [Anisotropic Fourier law of heat conduction and positive entropy production](../../../../Physics/thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/anisotropic-fourier-heat-conduction-and-entropy-production.md): steady heat conduction with a conductivity tensor $K$, its equation $\operatorname{div}(K\nabla u)=0$ and the conormal flux $\nu\cdot K\nabla u$.
- [Regular Sturm–Liouville equation](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/regular-equation.md): the radial equation each mode satisfies after removing its angular phase.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): the positive radial solution of each mode problem.

## Expansion

- Phase removal and the radial equation for each angular mode.
- Reconstruction of the radial coefficients from two logarithmic slopes.
- Calibration of the scale and the freedoms remaining with incomplete data.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4, Example 1.4.5, (1.4.10)–(1.4.11), printed pp. 18–19, for scalar heat flux and its balance law; §6.4.1, (6.4.1), (6.4.3)–(6.4.9), printed pp. 226–227, for the isotropic polar equation and separated modes, with the remark on two annulus boundaries on printed p. 228. The rotation-equivariant tensor and Robin contact are hypotheses of the model here. The main result is derived here.
