# Zhu-Nakamura Curve-Crossing Transition Formulas

For a two-state linear curve crossing in one nuclear dimension, the single-passage nonadiabatic transition probability depends only on two dimensionless parameters $a^2$ and $b^2$ and the sign of the slopes, and it reduces to the Landau-Zener formula at high collision energy.

**Model.** Let $m>0$, $\hbar>0$, $V_X>0$, $E_X\in\mathbb{R}$, $x_X\in\mathbb{R}$, and let $F_1,F_2\in\mathbb{R}\setminus\{0\}$ with $F_1\neq F_2$. On $L^2(\mathbb{R};\mathbb{C}^2)$ consider

$$
\mathcal{H}=-\frac{\hbar^2}{2m}\frac{d^2}{dx^2}\,I_2+\begin{pmatrix}E_X-F_1(x-x_X) & V_X\\ V_X & E_X-F_2(x-x_X)\end{pmatrix}.
$$

The case $F_1F_2>0$ is the same-sign (Landau-Zener) case and $F_1F_2<0$ is the opposite-sign (nonadiabatic tunneling) case. With $F=\sqrt{|F_1F_2|}$ and collision energy $E\in\mathbb{R}$ define

$$
a^2=\frac{\hbar^2}{2m}\,\frac{F\,|F_1-F_2|}{8V_X^3},\qquad b^2=(E-E_X)\,\frac{|F_1-F_2|}{2FV_X},
$$

where $b^2$ may be negative and $b=\sqrt{b^2}$ for $b^2>0$. Let $p$ denote the probability of a nonadiabatic transition in one passage of the crossing region, defined from the scattering solutions of $\mathcal{H}\psi=E\psi$ in the adiabatic representation.

**Statement.** (i) For each case, $p=p_{\pm}(a^2,b^2)$ is a function of $(a^2,b^2)$ alone, with $0\le p\le1$; the remaining parameters $m$, $\hbar$, $x_X$, $E_X$ and the ratio $F_1/F_2$ enter only through $a^2$ and $b^2$. (ii) For fixed $a^2>0$, in both cases,

$$
-\ln p_{\pm}(a^2,b^2)=\frac{\pi}{4ab}\,\bigl(1+o(1)\bigr)\qquad\text{as }b^2\to+\infty,
$$

and $\pi/(4ab)=2\pi V_X^2/(\hbar v|F_1-F_2|)$ with $v=\sqrt{2(E-E_X)/m}$, which is the Landau-Zener exponent for passage through the crossing at the local classical velocity $v$.

## Context

Zhu-Nakamura theory replaced the Landau-Zener and Rosen-Zener-Demkov formulas in chemical dynamics by expressions valid at all energies, including energies below the crossing and the nonadiabatic tunneling regime, and its compact approximate formulas are widely used in trajectory surface hopping for photochemistry.

## Depends on

- [Landau-Zener Nonadiabatic Transition Theorem](landau-zener-transition-formula.md)

## Proof depends on

- [Landau-Zener Nonadiabatic Transition Theorem](landau-zener-transition-formula.md)

## Expansion

Because the potentials are linear, the Fourier transform turns the coupled second-order equations into a first-order system in the momentum variable that can be solved by contour integrals; a uniform force common to both diabatic states only contributes a phase, which removes the dependence on $F_1/F_2$ beyond $a^2$ and $b^2$. Scaling momentum by the natural unit fixed by $V_X$ and $|F_1-F_2|$ shows that the reduced equations involve only $a^2$, $b^2$ and the sign of $F_1F_2$. The transition probability is determined by the Stokes constants of the reduced problem, and a steepest-descent analysis for large $b^2$ shows that the saddle points coalesce into the Landau-Zener configuration, giving the stated exponent. Prerequisites include the momentum-space reduction of linear coupled-channel problems, the definition of the adiabatic scattering matrix, Stokes-constant asymptotics, and the Landau-Zener theorem for the matched inner problem.

## Sources

- [C. Zhu, H. Nakamura, Theory of nonadiabatic transition for general two-state curve crossing problems. I. Nonadiabatic tunneling case, J. Chem. Phys. 101, 10630-10647 (1994)](https://doi.org/10.1063/1.467877)
