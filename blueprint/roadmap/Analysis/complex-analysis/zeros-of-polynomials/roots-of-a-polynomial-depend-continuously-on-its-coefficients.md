# Roots of a polynomial depend continuously on its coefficients

Let $f(z) = \sum_{i=0}^{n} a_i z^i$ be a complex polynomial of degree $n \ge 1$ with distinct roots $\zeta_1, \dots, \zeta_\ell$ of multiplicities $\mu_1, \dots, \mu_\ell$, and let $\varepsilon > 0$ with $\varepsilon \le \frac12 \min_{j \ne k} |\zeta_j - \zeta_k|$ when $\ell \ge 2$. Then there is $\delta > 0$ such that every complex polynomial $g(z) = \sum_{i=0}^{n} b_i z^i$ of degree $n$ with $|b_i - a_i| < \delta$ for $i = 0, \dots, n$ has exactly $\mu_j$ roots, counted with multiplicity, in the open disc $\{z : |z - \zeta_j| < \varepsilon\}$, for each $j = 1, \dots, \ell$.

## Remarks

Nathanson and Ross (Section 1) state this classical theorem for an algebraically closed field with an absolute value: a polynomial $g$ of degree $n$ whose coefficients are within $\delta$ of those of $f$ is $\varepsilon$-aligned to $f$, its roots counted with multiplicity lying $\mu_j$ in each disc of radius $\varepsilon$ about $\zeta_j$; for $\varepsilon$ at most half the least distance between distinct roots the discs are disjoint, so each holds exactly $\mu_j$ of them. They prove it for $f = a_n z^n$ (Theorem 3) and for $f$ with a nonzero root (Theorem 6), and cite Marden's *Geometry of Polynomials* and Rahman and Schmeisser's *Analytic Theory of Polynomials* for earlier proofs (not read here). Every complex polynomial of degree $n$ has $n$ roots counted with multiplicity because $\mathbb C$ is algebraically closed.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. B. Nathanson and D. A. Ross, Continuity of the roots of a polynomial, Comm. Algebra 52 (2024), no. 6, 2509–2518, Section 1 and Theorems 3 and 6; section and theorem numbers as in the arXiv version, arXiv:2206.13013v3. <https://doi.org/10.1080/00927872.2023.2301540>
