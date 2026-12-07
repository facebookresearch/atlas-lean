# Order of vanishing and leading asymptotic of $\zeta_R(s)$ at zero on hyperbolic surfaces

On a compact oriented hyperbolic surface $M = \Gamma \backslash \mathbb{H}^2$ of genus $g \ge 2$, the Ruelle zeta function vanishes at $s = 0$ to exact order $|\chi(M)| = 2g - 2$ with leading asymptotic $\zeta_R(s) = -(2\pi)^{2g - 2} s^{2g - 2}(1 + O(s))$ as $s \to 0$, reflecting $T_{\mathrm{RS}}(M, \mathbb{C}) = 1$ and Fried's torsion identity on $SM$.

Let $M = \Gamma \backslash \mathbb{H}^2$ be a compact oriented hyperbolic surface of constant curvature $K = -1$ and genus $g \ge 2$, so $|\chi(M)| = 2g - 2$ and $\operatorname{Area}(M) = 2\pi(2g - 2)$.

**Theorem (Worked capstone: Fried's asymptotic at $s = 0$).**

**Exact vanishing order.** From $\zeta_R(s) = Z_S(s)/Z_S(s + 1)$ together with $\operatorname{ord}_{s=0} Z_S = 2g - 1$ and $\operatorname{ord}_{s=1} Z_S = 1$, the Ruelle zeta function has a zero at $s = 0$ of exact order

$$
\operatorname{ord}_{s = 0} \zeta_R(s) = (2g - 1) - 1 = 2g - 2 = |\chi(M)|.
$$

(Independently, by the Selberg functional equation, $\operatorname{ord}_0 Z_S - \operatorname{ord}_1 Z_S = -\operatorname{Res}_{s=1}[-\operatorname{Area}(M)(s - \frac{1}{2})\cot(\pi s)] = \operatorname{Area}(M)/(2\pi) = 2g - 2$.)

**Exact leading coefficient.** Substituting $Z_S(s) = Z_S(1 - s) \exp\!\bigl(\operatorname{Area}(M)\int_0^{s - 1/2} t\tan(\pi t)\,dt\bigr)$ into $\zeta_R(s) = Z_S(s)/Z_S(s + 1)$, using $\lim_{s \to 0} Z_S(1 - s)/Z_S(1 + s) = -1$ (since $Z_S(1) = 0$ with $Z_S'(1) \neq 0$) and the exact integral expansion $\int_0^{s - 1/2} t\tan(\pi t)\,dt = \frac{1}{2\pi}\log(2\pi s) + O(s)$ as complex $s \to 0$, yields

$$
\zeta_R(s) = -(2\pi)^{2g - 2}\,s^{2g - 2}\bigl(1 + O(s)\bigr) \qquad (s \to 0,\ s \in \mathbb{C}).
$$

Here $T_{\mathrm{RS}}(M, \mathbb{C}) = 1$ (even-dimensional closed oriented surface), while twisting by an acyclic unitary representation $\rho : \pi_1(SM) \to U(r)$ nontrivial on the fiber $S^1$ removes the zero at $s = 0$ and recovers the Ray–Singer/Reidemeister torsion $|\zeta_{R,\rho}(0)|^{-1} = T_{\mathrm{RS}}(SM, E_\rho)$ of the $3$-manifold $SM$.

## Depends on

- [Exact quotient relation between the Ruelle and Selberg zeta functions](ruelle-selberg-zeta-quotient-identity.md)
- [Selberg zeta function, entire continuation, and functional equation](../dynamical-zeta-functions-and-torsion/selberg-zeta-function-and-functional-equation.md)
- [Ray–Singer analytic torsion](../dynamical-zeta-functions-and-torsion/ray-singer-analytic-torsion.md)

## Proof depends on

- [Exact quotient relation between the Ruelle and Selberg zeta functions](ruelle-selberg-zeta-quotient-identity.md)
- [Selberg zeta function, entire continuation, and functional equation](../dynamical-zeta-functions-and-torsion/selberg-zeta-function-and-functional-equation.md)
- [Fried's theorem on Ruelle zeta values and analytic torsion](../dynamical-zeta-functions-and-torsion/fried-theorem-hyperbolic-manifolds-and-surfaces.md)

## Sources

- D. Fried, *Fuchsian groups and Reidemeister torsion*, Contemp. Math. 53 (1986), 141–163, Theorems 1 and 3, [DOI: 10.1090/conm/053/853556](https://doi.org/10.1090/conm/053/853556).
- D. A. Hejhal, *The Selberg Trace Formula for $\mathrm{PSL}(2, \mathbb{R})$, Volume I*, Lecture Notes in Mathematics 548, Springer, 1976, Chapter 2, Theorem 4.11, [DOI: 10.1007/BFb0079608](https://doi.org/10.1007/BFb0079608).
- S. Dyatlov and M. Zworski, *Ruelle zeta function at zero for surfaces*, Invent. Math. 210 (2017), no. 1, 211–229, Theorem 1, [DOI: 10.1007/s00222-017-0727-3](https://doi.org/10.1007/s00222-017-0727-3).
