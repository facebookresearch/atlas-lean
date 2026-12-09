# Selberg zeta function, entire continuation, and functional equation

For a compact oriented hyperbolic surface $M = \Gamma \backslash \mathbb{H}^2$ of genus $g \ge 2$, the Selberg zeta function $Z_S(s) = \prod_{\gamma \in \mathcal{P}} \prod_{k=0}^\infty (1 - e^{-(s+k)\ell(\gamma)})$ extends to an entire function of order $2$ obeying an explicit functional equation whose zeros encode the Laplacian eigenvalues and Euler characteristic.

Let $M = \Gamma \backslash \mathbb{H}^2$ be a compact oriented hyperbolic surface of constant curvature $K = -1$, genus $g \ge 2$, and area $\operatorname{Area}(M) = 4\pi(g - 1)$. For $\operatorname{Re} s > 1$, define the **Selberg zeta function** by the absolutely convergent product over primitive oriented closed geodesics $\gamma \in \mathcal{P}$:

$$
Z_S(s) := \prod_{\gamma \in \mathcal{P}} \prod_{k=0}^\infty \bigl(1 - e^{-(s + k)\ell(\gamma)}\bigr) \qquad (\operatorname{Re} s > 1).
$$

**Theorem (Selberg, Hejhal).**

**Entire continuation and functional equation.** $Z_S(s)$ extends analytically to an entire function of order $2$ on $\mathbb{C}$ satisfying

$$
Z_S(1 - s) = Z_S(s) \exp\!\left( -\operatorname{Area}(M) \int_0^{s - 1/2} t \tan(\pi t)\,dt \right),
$$

equivalently $Z_S'(s)/Z_S(s) + Z_S'(1 - s)/Z_S(1 - s) = -\operatorname{Area}(M)(s - \frac{1}{2})\cot(\pi s)$.

**Complete zero locus and multiplicities.** Writing $\mu_j = s_j(1 - s_j) = \frac{1}{4} + r_j^2$ with $r_j \in [0, \infty) \cup i(0, \frac{1}{2}]$ and $s_j^\pm = \frac{1}{2} \pm i r_j$ (so for $\mu_0 = 0$, $r_0 = i/2$ gives $s_0^- = 1$ and $s_0^+ = 0$), the zeros of $Z_S(s)$ are precisely:

- a **simple zero at $s = 1$** (from $s_0^- = 1$, corresponding to the constant eigenfunction $\mu_0 = 0$);
- **spectral zeros** at $s_j^\pm = \frac{1}{2} \pm i r_j$ for each positive eigenvalue $\mu_j > 0$ of $-\Delta_g$, of multiplicity $m(\mu_j)$ each (and $2 m(\frac{1}{4})$ at $s = \frac{1}{2}$ if $\mu_j = \frac{1}{4}$);
- a zero of exact order **$2g - 1 = 1 + |\chi(M)|$ at $s = 0$** (combining the spectral zero $s_0^+ = 0$ of order $1$ and the topological zero of order $2g - 2$);
- **topological zeros** at every negative integer $s = -k$ ($k \in \mathbb{Z}_{\ge 1}$) of exact order $(2k + 1)(2g - 2) = (2k + 1)|\chi(M)|$.

## Depends on

- [Selberg trace formula on compact hyperbolic surfaces](selberg-trace-formula-hyperbolic-surfaces.md)

## Proof depends on

- [Selberg trace formula on compact hyperbolic surfaces](selberg-trace-formula-hyperbolic-surfaces.md)

## Sources

- D. A. Hejhal, *The Selberg Trace Formula for $\mathrm{PSL}(2, \mathbb{R})$, Volume I*, Lecture Notes in Mathematics 548, Springer, 1976, Chapter 2, Theorem 4.11 and Proposition 4.13, [DOI: 10.1007/BFb0079608](https://doi.org/10.1007/BFb0079608).
- D. Fried, *Fuchsian groups and Reidemeister torsion*, Contemp. Math. 53 (1986), 141–163, §1, [DOI: 10.1090/conm/053/853556](https://doi.org/10.1090/conm/053/853556).
