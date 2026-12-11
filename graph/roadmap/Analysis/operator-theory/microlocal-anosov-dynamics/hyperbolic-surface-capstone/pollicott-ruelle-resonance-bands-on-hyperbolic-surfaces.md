# Exact Pollicott–Ruelle resonance bands on compact hyperbolic surfaces

On $SM \cong \Gamma \backslash \mathrm{PSL}(2, \mathbb{R})$ for a compact oriented hyperbolic surface $M = \Gamma \backslash \mathbb{H}^2$ of genus $g \ge 2$, the Pollicott–Ruelle resonances of $-i X$ on functions are $\lambda = 0$, the bands $\pm r_j - i(\frac{1}{2} + n)$ from the Laplacian eigenvalues $\mu_j = s_j(1 - s_j) = \frac{1}{4} + r_j^2$, and the discrete series $-i k$.

Let $M = \Gamma \backslash \mathbb{H}^2$ be a compact oriented hyperbolic surface of constant curvature $K = -1$ and genus $g \ge 2$, let $0 = \mu_0 < \mu_1 \le \mu_2 \le \cdots$ be the eigenvalues of $-\Delta_g$ on $L^2(M)$ written as $\mu_j = s_j(1 - s_j) = \frac{1}{4} + r_j^2$ ($s_j^\pm = \frac{1}{2} \pm i r_j$), and let $P = -i X$ be the geodesic flow generator on $C^\infty(SM; \mathbb{C})$.

**Theorem (Worked capstone: Dyatlov–Faure–Guillarmou resonance spectrum).** The complete set of Pollicott–Ruelle resonances of $P = -i X$ on $C^\infty(SM; \mathbb{C})$ (counted with algebraic multiplicity) consists of:

**Leading resonance.** $\lambda = 0$ is simple (multiplicity $1$, spanned by constant functions).

**Principal and complementary series bands.** For every integer $n \in \mathbb{Z}_{\ge 0}$ and every positive eigenvalue $\mu_j = s_j(1 - s_j) > 0$ of $-\Delta_g$, there are resonances at

$$
\lambda_{j,n}^\pm = -i(s_j^\pm + n) = \pm r_j - i\!\left(\frac{1}{2} + n\right),
$$

generated from first-band unstable-horocycle-invariant states ($U_- u = 0$, $\Omega u = -\mu_j u$) by applying $U_+^n$. For $\mu_j \ge \frac{1}{4}$ ($r_j \in \mathbb{R}$), these form discrete horizontal lines $\{\operatorname{Im}\lambda = -\frac{1}{2} - n\}$ (with multiplicity $m(\mu_j)$ for $r_j > 0$, and $2m(\frac{1}{4})$ with a Jordan block of size $2$ when $\mu_j = \frac{1}{4}$); for finitely many small eigenvalues $0 < \mu_j < \frac{1}{4}$, they lie on the negative imaginary segments $-i(n, n + 1)$.

**Discrete series resonances.** For every positive integer $k \in \mathbb{Z}_{\ge 1}$, there is a resonance at $\lambda = -i k$ of algebraic multiplicity

$$
m_P(-i k) = 2g + (k^2 - 1)(2g - 2) = 2(g - 1)k^2 + 2,
$$

arising from holomorphic and antiholomorphic $m$-differentials ($1 \le m \le k$) raised by $U_+^{k - m}$.

Equivalently, under $s = -i\lambda$, the $0$-form flat-trace Laplace transform equals $\sum_{n=0}^\infty Z_S'(s + n + 1)/Z_S(s + n + 1)$, whose poles and residues match these three families identically.

## Depends on

- [Hyperbolic geodesic flow as a homogeneous flow on $\Gamma \backslash \mathrm{PSL}(2, \mathbb{R})$](hyperbolic-geodesic-flow-as-homogeneous-flow.md)
- [Pollicott–Ruelle resonant states and wavefront sets](../pollicott-ruelle-resonances-and-mixing/pollicott-ruelle-resonant-states-and-wavefront-set.md)
- [Selberg zeta function, entire continuation, and functional equation](../dynamical-zeta-functions-and-torsion/selberg-zeta-function-and-functional-equation.md)

## Proof depends on

- [Hyperbolic geodesic flow as a homogeneous flow on $\Gamma \backslash \mathrm{PSL}(2, \mathbb{R})$](hyperbolic-geodesic-flow-as-homogeneous-flow.md)
- [Pollicott–Ruelle resonant states and wavefront sets](../pollicott-ruelle-resonances-and-mixing/pollicott-ruelle-resonant-states-and-wavefront-set.md)
- [Atiyah–Bott–Guillemin flat-trace formula for Anosov flows](../dynamical-zeta-functions-and-torsion/guillemin-flat-trace-formula.md)
- [Selberg zeta function, entire continuation, and functional equation](../dynamical-zeta-functions-and-torsion/selberg-zeta-function-and-functional-equation.md)

## Sources

- S. Dyatlov, F. Faure, and C. Guillarmou, *Power spectrum of the geodesic flow on hyperbolic manifolds*, Anal. PDE 8 (2015), no. 4, 923–986, Theorem 1 and §4, [DOI: 10.2140/apde.2015.8.923](https://doi.org/10.2140/apde.2015.8.923).
- C. Guillarmou, J. Hilgert, and T. Weich, *Classical and quantum resonances for hyperbolic surfaces*, Math. Ann. 370 (2018), no. 3–4, 1231–1275, Theorem 1.1, [DOI: 10.1007/s00208-017-1576-5](https://doi.org/10.1007/s00208-017-1576-5).
