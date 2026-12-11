# Fried's theorem on Ruelle zeta values and analytic torsion

For an acyclic unitary flat bundle $E_\rho$, the twisted Ruelle zeta function obeys $|\zeta_{R,\rho}(0)| = T_{\mathrm{RS}}(M, E_\rho)^2$ on odd-dimensional hyperbolic $M^{2m+1}$ and $|\zeta_{R,\rho}(0)|^{-1} = T_{\mathrm{RS}}(SM, E_\rho)$ on hyperbolic surfaces' $SM$; for any negatively curved surface $\Sigma$ of genus $g \ge 2$, $\operatorname{ord}_{s=0} \zeta_R(s) = 2g - 2$.

**Theorem (Fried; Dyatlov–Zworski).** Under the numerator convention $\zeta_{R,\rho}(s) = \prod_{\gamma \in \mathcal{P}} \det(I - \rho(\gamma) e^{-s\ell(\gamma)})$ and the Ray–Singer convention $\log T_{\mathrm{RS}} = \frac{1}{2}\sum_q (-1)^q q \zeta_q'(0)$, the following established cases hold:

**Odd-dimensional hyperbolic manifolds (Fried 1986).** Let $M = \Gamma \backslash \mathbb{H}^{2m+1}$ ($m \ge 1$) be a closed oriented hyperbolic manifold of odd dimension $2m + 1$ with constant sectional curvature $-1$ (so $\dim E_s = 2m$ is even on $SM$), and let $\rho : \pi_1(M) \to U(r)$ be an acyclic unitary representation ($H^*(M; E_\rho) = 0$). Then $\zeta_{R,\rho}(s)$ is holomorphic at $s = 0$ and satisfies

$$
\bigl|\zeta_{R,\rho}(0)\bigr| = T_{\mathrm{RS}}(M, E_\rho)^2 = \tau(M, E_\rho)^2.
$$

**Hyperbolic surface unit tangent bundles (Fried 1986).** Let $M = \Gamma \backslash \mathbb{H}^2$ be a compact oriented hyperbolic surface of genus $g \ge 2$ (so $\dim E_s = 1$ is odd on the $3$-manifold $SM$) and let $\rho : \pi_1(SM) \to U(r)$ be an acyclic unitary representation. Then $\zeta_{R,\rho}(s)$ is holomorphic and nonzero at $s = 0$ and satisfies

$$
\bigl|\zeta_{R,\rho}(0)\bigr|^{-1} = T_{\mathrm{RS}}(SM, E_\rho) = \tau(SM, E_\rho).
$$

**Variable negative curvature on surfaces (Dyatlov–Zworski 2017).** Let $(\Sigma, g)$ be any closed oriented smooth surface of genus $g \ge 2$ with strictly negative Gaussian curvature (not necessarily constant). Then the untwisted Ruelle zeta function $\zeta_R(s)$ vanishes at $s = 0$ to exact order

$$
\operatorname{ord}_{s = 0} \zeta_R(s) = |\chi(\Sigma)| = 2g - 2.
$$

## Remarks

- **Fried's conjecture (open in general):** Fried conjectured that for an acyclic unitary flat bundle $E_\rho$ over a closed oriented manifold $N$ carrying a suitable Anosov (in particular, geodesic) flow, the twisted Ruelle zeta value satisfies $|\zeta_{R,\rho}(0)|^{(-1)^{\dim E_s}} = T_{\mathrm{RS}}(N, E_\rho)$. The theorems above verify this sign law in the hyperbolic cases (with $T_{\mathrm{RS}}(SM^{2m+1}, \pi^* E_\rho) = T_{\mathrm{RS}}(M^{2m+1}, E_\rho)^2$).

## Expansion

A complete expansion of these three parts should split into:

- **Higher-dimensional Selberg factorization on $\mathbb{H}^{2m+1}$:** factor $\zeta_{R,\rho}(s)$ into twisted Selberg zeta functions $Z_{k,\rho}$ for coexact $k$-forms on $\mathbb{H}^{2m+1}$ and relate each $Z_{k,\rho}$ at its spectral point to $\det(\Delta_{k,\mathrm{co},\rho})$ via the twisted Selberg trace formula (Fried 1986; Shen 2018).
- **Acyclic representations on $SM = \Gamma \backslash \mathrm{PSL}(2, \mathbb{R})$:** evaluate the twisted Ruelle zeta function for representations nontrivial on the fiber $S^1$ via weight-twisted Selberg zeta functions and compare with the Reidemeister torsion of the Seifert $3$-manifold $SM$ (Fried 1986, Contemp. Math. 53).
- **Resonant $k$-form cohomology at $\lambda = 0$ on negatively curved surfaces:** prove that for any negatively curved metric on $\Sigma$, the algebraic multiplicities of the Pollicott–Ruelle resonance at $\lambda = 0$ on $\mathcal{E}_0^0, \mathcal{E}_0^1, \mathcal{E}_0^2$ have no Jordan blocks and satisfy $m_0(0) = 1$, $m_1(0) = b_1(\Sigma) = 2g$, $m_2(0) = 1$, giving $\operatorname{ord}_{s=0}\zeta_R = m_1(0) - m_0(0) - m_2(0) = 2g - 2$ (Dyatlov–Zworski 2017).

## Depends on

- [Meromorphic continuation of the Ruelle zeta function](meromorphic-continuation-of-ruelle-zeta-function.md)
- [Ray–Singer analytic torsion](ray-singer-analytic-torsion.md)
- [Geodesic flows on negatively curved manifolds are contact Anosov](../anosov-and-contact-flows/geodesic-flow-negative-curvature-is-contact-anosov.md)

## Proof depends on

- [Meromorphic continuation of the Ruelle zeta function](meromorphic-continuation-of-ruelle-zeta-function.md)
- [Ray–Singer analytic torsion](ray-singer-analytic-torsion.md)
- [Selberg zeta function, entire continuation, and functional equation](selberg-zeta-function-and-functional-equation.md)
- [Zero resonance, ergodicity, and the invariant volume measure](../pollicott-ruelle-resonances-and-mixing/zero-resonance-and-srb-measure.md)

## Sources

- D. Fried, *Analytic torsion and closed geodesics on hyperbolic manifolds*, Invent. Math. 84 (1986), no. 3, 523–540, Theorem 1, [DOI: 10.1007/BF01388745](https://doi.org/10.1007/BF01388745).
- D. Fried, *Fuchsian groups and Reidemeister torsion*, Contemp. Math. 53 (1986), 141–163, Theorems 1 and 3, [DOI: 10.1090/conm/053/853556](https://doi.org/10.1090/conm/053/853556).
- S. Dyatlov and M. Zworski, *Ruelle zeta function at zero for surfaces*, Invent. Math. 210 (2017), no. 1, 211–229, Theorem 1, [DOI: 10.1007/s00222-017-0727-3](https://doi.org/10.1007/s00222-017-0727-3).
- S. Shen, *Analytic torsion, dynamical zeta functions, and the Fried conjecture*, Anal. PDE 11 (2018), no. 1, 1–74, Theorem 1.1, [DOI: 10.2140/apde.2018.11.1](https://doi.org/10.2140/apde.2018.11.1).
