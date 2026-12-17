# Scalar equation for the product of the random-features Stieltjes transforms

Fix $\zeta,\psi_1,\psi_2>0$ and let $\mathbb H=\{\xi\in\mathbb C:\operatorname{Im}\xi>0\}$. Let $\nu_1,\nu_2:\mathbb H\to\mathbb H$ be analytic functions satisfying the coupled Stieltjes equations

$$
\begin{aligned}
\nu_1(\xi)&=\frac{\psi_1}{-\xi-\nu_2(\xi)-\dfrac{\zeta^2\nu_2(\xi)}{1-\zeta^2\nu_1(\xi)\nu_2(\xi)}},\\
\nu_2(\xi)&=\frac{\psi_2}{-\xi-\nu_1(\xi)-\dfrac{\zeta^2\nu_1(\xi)}{1-\zeta^2\nu_1(\xi)\nu_2(\xi)}}
\end{aligned}
$$

for every $\xi\in\mathbb H$, with the inner denominator and both outer denominators nonzero. For $u>0$, put $\chi=\nu_1(iu)\nu_2(iu)$, where $i$ is the imaginary unit. In particular, at $\xi=iu$ both outer denominators are nonzero and $1-\zeta^2\chi\ne0$. Define $F(c)=-c-\zeta^2c/(1-\zeta^2c)$ for $c\in\mathbb C\setminus\{1/\zeta^2\}$. Then

$$
-u^2\chi=\bigl(F(\chi)-\psi_1\bigr)\bigl(F(\chi)-\psi_2\bigr).
$$

## Depends on

- [Coupled Stieltjes fixed-point equations for random-features ridge regression](../proportional-random-features-and-kernel-asymptotics/stieltjes-self-consistent-equations-rf.md)

## Proof depends on

None.

## Sources

- S. Mei and A. Montanari, The generalization error of random features regression: precise asymptotics and the double descent curve, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, doi:10.1002/cpa.22008, arXiv:1908.05355v5, Definition 1, Eq. (15), and Section 12.1, scalar equation immediately after Eqs. (209)–(210), rescaled to the normalization of Eq. (15).
