# Gluing validated continuation segments into smooth solution curves

Two consecutive validated continuation steps each enclose a smooth piece of the solution branch; a single nesting test between an enclosure from the first step and an enclosure from the second at the common parameter value proves that the two pieces are parts of one continuous, and in fact smooth, curve. Iterating the test along a chain of steps yields a global smooth solution curve.

**(a) Parameter continuation (van den Berg–Lessard–Mischaikow, Proposition 8).** Work in the setting of [Uniform radii polynomials for rigorous parameter continuation](uniform-radii-polynomials-for-parameter-continuation.md), with $f$ and $T(\nu, x) := T_\nu(x)$ of class $C^\ell$. Let $\nu_0 < \nu_1 < \nu_2$. Suppose the radii polynomials built at the base point $(\nu_0, \bar{x}_0)$ with tangent $\dot{x}_0$ are negative at $(r_0, \nu_1 - \nu_0)$, and those built at $(\nu_1, \bar{x}_1)$ with tangent $\dot{x}_1$, written $p_k(r, t)$, are negative at $(r_1, \nu_2 - \nu_1)$. This gives $C^\ell$ branches $x^0$ on $[\nu_0, \nu_1]$ and $x^1$ on $[\nu_1, \nu_2]$ of zeros of $f$, and the solution graphs $C_0 := \{(\nu, x^0(\nu)) : \nu \in [\nu_0, \nu_1]\}$ and $C_1 := \{(\nu, x^1(\nu)) : \nu \in [\nu_1, \nu_2]\}$. Let $0 < r_1^- \le r_1 \le r_1^+$ be such that the defect and derivative bounds of the second step hold at $\nu = \nu_1$ for every radius $r \in [r_1^-, r_1^+]$ (as they do when $Z_k(r, t)$ is a polynomial bound valid for all $r > 0$) and $p_k(r, 0) < 0$ for all $k$ and all $r \in [r_1^-, r_1^+]$, and put

$$
B_0 := \bar{x}_0 + (\nu_1 - \nu_0)\dot{x}_0 + B(r_0), \qquad B_1^{\pm} := \bar{x}_1 + B(r_1^{\pm}).
$$

If $B_0 \subseteq B_1^+$ or $B_1^- \subseteq B_0$, then $x^0(\nu_1) = x^1(\nu_1)$, $C_0 \cap C_1 = \{(\nu_1, x^0(\nu_1))\}$, and $C_0 \cup C_1$ is a $C^\ell$ curve of zeros of $f$.

**(b) Pseudo-arclength continuation (van den Berg–Lessard–Mischaikow, Proposition 11).** Work in the setting of [Validated pseudo-arclength continuation segments](validated-pseudo-arclength-continuation-segments.md). Let $\mathcal{C}^0 = \{\tilde{X}^0(s) : s \in [0, 1]\}$ and $\mathcal{C}^1 = \{\tilde{X}^1(s) : s \in [0, 1]\}$ be smooth pieces of zeros of $F$ obtained in two consecutive steps. The first step ends on the plane $\Pi^0_1 = \{X : (X - \hat{X}_1) \cdot \dot{X}_0 = 0\}$, where $\hat{X}_1$ is its predictor at $s = 1$ and $\dot{X}_0$ its final direction vector, and it encloses $\tilde{X}^0(1)$ in $\hat{X}_1 + B(r_0)$. The second step is based at $\bar{X}_1$ with initial direction $\dot{X}_0$, so that it starts on the plane $\Pi^1_0 = \{X : (X - \bar{X}_1) \cdot \dot{X}_0 = 0\}$; it uses the approximate inverse $A$ and the radii polynomials $p_k(r, t)$, and encloses $\tilde{X}^1(0)$ in $\bar{X}_1 + B(r_1)$. Put $\delta := |(\bar{X}_1 - \hat{X}_1) \cdot \dot{X}_0|$ and, for $|\tau| \le \delta$,

$$
\tilde{E}(\tau, X) := (X - \bar{X}_1) \cdot \dot{X}_0 + \tau, \qquad \tilde{\mathcal{F}}(\tau, X) := \bigl(\tilde{E}(\tau, X),\ F(X)\bigr), \qquad \tilde{p}_k(r, |\tau|) := p_k(r, 0) + |\tau|\,|A_{1,k}|,
$$

where $A_{1,k}$ is the $k$-th component of $Ae_0$, the image under $A$ of the unit vector $e_0$ of the first (scalar) equation. Assume that $(Ae_0)_k = 0$ for every $k \ge M$, as holds for the usual approximate inverses made of a finite matrix acting on finitely many components and a diagonal operator on the tail, so that the correction $|\tau|\,|A_{1,k}|$ vanishes on the whole tail $k \ge M$. Suppose $0 < r_1^- < r_1^+$ are radii at which the derivative bounds $Z_k(r, 0)$ of the second step are valid (the defect bounds $Y_k(0)$ do not depend on $r$), and $\tilde{p}_k(r_1^{\pm}, \delta) < 0$ for every $k = k_0, \dots, M$, and put $B_0 := \hat{X}_1 + B(r_0)$ and $B_1^{\pm} := \bar{X}_1 + B(r_1^{\pm})$. Then, for each $\tau \in [-\delta, \delta]$, the map $\tilde{\mathcal{F}}(\tau, \cdot)$ has exactly one zero $\tilde{X}^{0,1}(\tau)$ in $B_1^-$ and the same one in $B_1^+$, and $\mathcal{C}^{0,1} := \{\tilde{X}^{0,1}(\tau) : |\tau| \le \delta\}$ is a smooth curve. If $B_0 \subseteq B_1^+$ or $B_1^- \subseteq B_0$, then $\mathcal{C}^0 \cup \mathcal{C}^{0,1} \cup \mathcal{C}^1$ is a smooth curve of zeros of $F$.

In practice the nesting of $B_0$ and $B_1^{\pm}$ is checked on finitely many components and on the radii of the tails, which is possible because the centres are finitely supported.

## Depends on

- [Uniform radii polynomials for rigorous parameter continuation](uniform-radii-polynomials-for-parameter-continuation.md)
- [Validated pseudo-arclength continuation segments](validated-pseudo-arclength-continuation-segments.md)

## Proof depends on

- [Uniform radii polynomials for rigorous parameter continuation](uniform-radii-polynomials-for-parameter-continuation.md)
- [Validated pseudo-arclength continuation segments](validated-pseudo-arclength-continuation-segments.md)

## Sources

- J. B. van den Berg, J.-P. Lessard, and K. Mischaikow, *Global smooth solution curves using rigorous branch following*, Math. Comp. 79(271) (2010), 1565–1584, Section 2, Proposition 8 with its proof and the paragraph after it, and Section 3.3, (27)–(33) and Proposition 11 with its proof, with the block structure of the approximate inverse from Example 4, [DOI:10.1090/S0025-5718-10-02325-2](https://doi.org/10.1090/S0025-5718-10-02325-2). Numbering follows the authors' version of the article.
