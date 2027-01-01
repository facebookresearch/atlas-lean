# Range and calibration for two annular temperature modes

On the known annulus $0\lt R_0\lt r\lt R_1$ fix the angular origin and orientation. Write $y=\log(r/R_0)$ and $L=\log(R_1/R_0)$. In the orthonormal frame $(e_r,e_\theta)$ assume a conductivity

$$
K(y)=\begin{pmatrix}a(y)&c(y)\\c(y)&b(y)\end{pmatrix},
\qquad a>0,\qquad ab-c^2>0,
$$

with real smooth entries on $[0,L]$. In separate experiments with labeled integers $1\le n\lt m$, the steady temperatures $u_j$, $j=n,m$, satisfy $\operatorname{div}(K\nabla u_j)=0$ without an interior source. Prescribe $u_j(R_1,\theta)=\cos(j\theta)$ and impose $\nu\cdot K\nabla u_j+\alpha u_j=0$ at $R_0$, with $\nu=-e_r$ and the same unknown constant $\alpha\ge 0$. The data are the full complex spatial profiles

$$
F_j(y)=\frac1\pi\int_0^{2\pi}u_j(R_0e^y,\theta)e^{-ij\theta}\,d\theta.
$$

A pair of profiles is attainable if and only if it passes the following tests. Primes denote derivatives in $y$, one-sided at the endpoints.

1. Each $F_j$ is smooth and nowhere zero on $[0,L]$, with $F_j(L)=1$. Write $H_j=|F_j|$.
2. The functions $-\operatorname{Im}(F_j'/F_j)/j$ coincide on $[0,L]$. Denote their common value by $\eta$. The ratios $H_j'(0)/H_j(0)$ have a common value $\rho\ge 0$.
3. Put $w_j=H_j'/(j^2H_j)$, $E_j=H_j''/(j^2H_j)$ and $\Delta=w_n-w_m$. Require $\Delta>0$ on $(0,L]$.
4. The functions $p=(E_m-E_n)/\Delta$ and $q=E_n+p w_n$ on $(0,L]$ extend smoothly to $[0,L]$, with $q>0$ on the whole closed interval. There is no sign restriction on $p$.

For attainable profiles the complete family of coefficients is

$$
a(y)=C\exp\!\left(\int_0^y p(s)\,ds\right),\qquad
c=a\eta,\qquad b=a(q+\eta^2),\qquad \alpha=C\rho/R_0,
\qquad C>0.
$$

Thus the signed entry $c$ is recovered up to the same positive factor as the other entries and the contact coefficient. At insulation ($\rho=0$), use the unique smooth continuation in test 4, not a quotient at $y=0$. The cubic zero of $\Delta$ gives no additional parameter.

For either experiment the coefficient of $\cos(j\theta)$ in the outer conormal $e_r\cdot K\nabla u_j$ is $a(L)H_j'(L)/R_1>0$. One such amplitude fixes $C$.

With only the two magnitudes of an attainable pair, the same reconstruction allows any smooth real shear $\eta$ on $[0,L]$ in addition to the scale. With only one complex profile, distinct conductivities can give identical data even when they agree near both circles and have the same $\alpha$.

## Depends on

- [Anisotropic Fourier law of heat conduction](../../../../../Physics/thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/anisotropic-fourier-heat-conduction-and-entropy-production.md), for the conductivity convention.
- [A derivative vector at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [A derivative vector within a set](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/derivative-vector-within-a-set.md)

## Proof depends on

- [Phase removal and strict radial slope separation](phase-removal-and-strict-radial-slope-separation.md)
- [Zero derivative within a closed interval gives a constant function](../../../linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)
- [A smooth compactly supported cutoff](../../../../calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md)

## Sources

The tensor and Robin contact are model hypotheses. The range test, calibration and conclusions for incomplete data are derived here.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §1.4, Example 1.4.5, (1.4.10)–(1.4.11), printed pp. 18–19, for scalar heat flux and its balance law (not read; unverified); §6.4.1, (6.4.1), (6.4.3)–(6.4.9), printed pp. 226–227, for the isotropic polar equation and separated modes, with the remark on two annulus boundaries on printed p. 228 (not read; unverified).
