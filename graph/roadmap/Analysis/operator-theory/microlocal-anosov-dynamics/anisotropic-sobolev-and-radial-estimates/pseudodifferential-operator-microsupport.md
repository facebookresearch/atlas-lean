# Microsupport of a bundle pseudodifferential operator

Let $M$ be a closed smooth manifold of dimension $n\ge 1$, let $\mathcal E\to M$ be a smooth complex vector bundle of finite rank, and fix $m\in\mathbb R$. Let $A:C^\infty(M;\mathcal E)\to\mathcal D'(M;\mathcal E)$ be continuous and linear, with Schwartz kernel smooth off the diagonal. Assume that in every coordinate chart with image $\Omega\subset\mathbb R^n$, in every local frame over that chart, and for every pair of scalar cutoffs $\chi_1,\chi_2\in C_c^\infty(\Omega)$, the localized operator $\chi_1 A\chi_2$ has, modulo a smooth kernel on $\Omega\times\Omega$, the kernel

$$
(2\pi)^{-n}\int_{\mathbb R^n}e^{i(x-y)\cdot\xi}a(x,\xi)\,d\xi .
$$

The integral is interpreted in the oscillatory, distributional sense with Lebesgue measure in the input coordinates, and the matrix $a$ has entries in the Hörmander class $S^m(\Omega)=S^m_{1,0}(\Omega\times\mathbb R^n)$. Such a matrix is a full symbol for the chosen localization.

A point $(x_0,\xi_0)\in T^*M\setminus 0$ lies outside the microsupport of $A$ if there exist a chart about $x_0$, a local frame, cutoffs as above equal to one near $x_0$, and a full symbol $a$ for that localization with the following property. In those coordinates there are an open base neighborhood $U_0$ of $x_0$ with compact closure in $\Omega$ and an open cone $\Gamma\subset\mathbb R^n\setminus\{0\}$ containing the coordinate representative of $\xi_0$. For every pair of multi-indices $\alpha,\beta\in\mathbb Z_{\ge 0}^n$, every integer $N\ge 0$, and each entry $a_{j\ell}$, there is a constant $C$ such that

$$
|\partial_x^\alpha\partial_\xi^\beta a_{j\ell}(x,\xi)|\le C\langle\xi\rangle^{-N}\qquad (x\in U_0,\ \xi\in\Gamma,\ |\xi|\ge 1).
$$

Here $0$ in $T^*M\setminus 0$ denotes the zero section, and a cone is invariant under positive dilations. Write $\operatorname{MS}(A)$ for the resulting closed conic subset of $T^*M\setminus 0$. Under the quotient map $\kappa:T^*M\setminus 0\to S^*M=(T^*M\setminus 0)/\mathbb R_{>0}$, which sends each nonzero covector to its positive ray, the microsupport has cosphere image $\kappa(\operatorname{MS}(A))$.

## Depends on

- [Hörmander symbol classes $S^m_{\rho,\delta}$](../../pseudodifferential-calculus/hormander-symbol-classes.md): the case $\rho=1$, $\delta=0$, entry by entry for matrices.

## Proof depends on

None.

## Sources

- S. Dyatlov and M. Zworski, Dynamical zeta functions for Anosov flows via microlocal analysis, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), 543–577, doi:10.24033/asens.2290, arXiv:1306.4203v4, Appendix C.1, scalar and bundle pseudodifferential microsupport definitions, preprint pp. 27 and 29; §2.3, cosphere quotient, preprint p. 7.
