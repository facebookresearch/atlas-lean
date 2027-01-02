# Mei–Montanari proportional ridge bias–variance pair

Take $\zeta\in\mathbb R\setminus\{0\}$ and $\psi_1,\psi_2,t>0$, where $t$ is the normalized ridge argument. In the risk formula, $\zeta=\mu_1/\mu_*$ is the signed ratio of the [Gaussian Hermite activation parameters](hermite-activation-decomposition-parameters.md). Use the coupled Stieltjes solution $(\nu_1,\nu_2)$ with the positive parameters $(|\zeta|,\psi_1,\psi_2)$; its equations and the polynomials below involve only $\zeta^2$. Take the analytic branch on the upper half-plane selected by $|\nu_j(\xi)|\le\psi_j/\operatorname{Im}\xi$ for $j\in\{1,2\}$ and sufficiently large $\operatorname{Im}\xi$. Set $\chi=\nu_1(i\sqrt{\psi_1\psi_2t})\nu_2(i\sqrt{\psi_1\psi_2t})$, using the positive square root and the imaginary unit $i$. Define

$$
\begin{aligned}
E_0={}&-\chi^5\zeta^6+3\chi^4\zeta^4+(\psi_1\psi_2-\psi_2-\psi_1+1)\chi^3\zeta^6-2\chi^3\zeta^4-3\chi^3\zeta^2\\
&+(\psi_1+\psi_2-3\psi_1\psi_2+1)\chi^2\zeta^4+2\chi^2\zeta^2+\chi^2+3\psi_1\psi_2\chi\zeta^2-\psi_1\psi_2,\\
E_1={}&\psi_2\chi^3\zeta^4-\psi_2\chi^2\zeta^2+\psi_1\psi_2\chi\zeta^2-\psi_1\psi_2,\\
E_2={}&\chi^5\zeta^6-3\chi^4\zeta^4+(\psi_1-1)\chi^3\zeta^6+2\chi^3\zeta^4+3\chi^3\zeta^2\\
&-(\psi_1+1)\chi^2\zeta^4-2\chi^2\zeta^2-\chi^2.
\end{aligned}
$$

The bias–variance pair is

$$
\bigl(\mathscr B(\zeta,\psi_1,\psi_2,t),\mathscr V(\zeta,\psi_1,\psi_2,t)\bigr)=\left(\frac{E_1}{E_0},\frac{E_2}{E_0}\right).
$$

## Depends on

- [Gaussian Hermite activation parameters for random features](hermite-activation-decomposition-parameters.md)
- [Coupled Stieltjes fixed-point equations for random-features ridge regression](stieltjes-self-consistent-equations-rf.md)

## Proof depends on

None.

## Sources

- S. Mei and A. Montanari, The generalization error of random features regression: precise asymptotics and the double descent curve, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, DOI 10.1002/cpa.22008, arXiv:1908.05355v5, Section 5, Definition 1, Equations (15)–(19).
