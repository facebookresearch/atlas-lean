# Interior smoothness of carrying simplices of competitive maps

Open problem recorded by Mierczyński, Niu and Ruiz-Herrera: for competitive maps of Kolmogorov form satisfying the hypotheses of their Lemma 5.1, decide whether C¹ smoothness of the carrying simplex holds at every point of the open orthant, or fails for some map; no interior counterexample is known.

Let $n \ge 2$ and $\mathbb R^n_+ = [0, \infty)^n$, with interior $\operatorname{Int}\mathbb R^n_+ = (0, \infty)^n$. Following Section 5 of Mierczyński, Niu and Ruiz-Herrera, consider a map $T : \mathbb R^n_+ \to \mathbb R^n_+$ of class $C^1$ (the restriction of a $C^1$ map defined on an open neighborhood of $\mathbb R^n_+$) of the form

$$T(x) = \big(x_1 F_1(x), \dots, x_n F_n(x)\big), \qquad F_i(x) > 0 \text{ for all } x \in \mathbb R^n_+,$$

satisfying the three conditions of their Lemma 5.1 (taken from Jiang and Niu): (A1) $\partial F_i/\partial x_j < 0$ on $\mathbb R^n_+$ for all $i, j$; (A2) for each $i$, the restriction of $T$ to the $i$-th positive coordinate axis has a fixed point $w_i e_i$ with $w_i > 0$; (A3) for every $x \in [0, w] \setminus \{0\}$, with $w = (w_1, \dots, w_n)$, and every $i$ in the support $\kappa(x) = \{j : x_j > 0\}$, either $F_i(x) + \sum_{j \in \kappa(x)} x_j\, \partial F_i/\partial x_j(x) > 0$ or $F_i(x) + \sum_{j \in \kappa(x)} x_i\, \partial F_i/\partial x_j(x) > 0$. By Lemma 5.1, such a $T$ admits a carrying simplex $S \subset [0, w]$ in the sense of the source's Definition 2.1: an invariant set no two of whose points are related by $<$, homeomorphic by radial projection to the standard probability simplex, asymptotically attracting the orbit of every $x \in \mathbb R^n_+ \setminus \{0\}$, on which $T$ restricts to a homeomorphism, and which bounds the global attractor.

Say that $S$ is $C^1$ at an interior point $p \in S \cap \operatorname{Int}\mathbb R^n_+$ if, in some neighborhood of $p$, $S$ is an embedded $C^1$ hypersurface. The source (Section 1) recalls that Hirsch posed the problem of conditions under which the carrying simplex is smooth, states that smoothness is still unknown when the carrying simplex is not convex, and notes that no examples are known of the lack of smoothness in the interior. Smoothness can fail at boundary points: examples of carrying simplices that are far from smooth at a boundary fixed point are known (for maps, Jiang, Mierczyński and Wang), so the global question of whether every carrying simplex is a $C^1$ submanifold-with-corners already has a negative answer. The open problem is the interior question: is $S$ $C^1$ at every point of $S \cap \operatorname{Int}\mathbb R^n_+$, for every map $T$ in the class above?

## What would settle it

A proof that, for every $n \ge 2$ and every map $T$ in the class above, the carrying simplex is $C^1$ at every point of $S \cap \operatorname{Int}\mathbb R^n_+$; or an explicit map in the class whose carrying simplex is not $C^1$ at some point of $S \cap \operatorname{Int}\mathbb R^n_+$.

## Status

Status (as of 2026-12-12): Open problem as posed by Mierczyński, Niu and Ruiz-Herrera (2019, Section 1, for maps of the class in their Section 5, Lemma 5.1), recording a problem posed by Hirsch (1988). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Jiang, Mierczyński and Wang characterize, by inequalities between Lyapunov exponents, when the carrying simplex of a competitive map is a $C^1$ submanifold-with-corners neatly embedded in $\mathbb R^n_+$, and give examples where it is far from smooth at a boundary fixed point. Mierczyński proves that a convex carrying simplex of a competitive map is a $C^1$ neatly embedded submanifold-with-corners, first in dimension three and then in general, and proves $C^1$ regularity for a class of competitive ODE systems. In the same work as the posing statement, Mierczyński, Niu and Ruiz-Herrera show that the carrying simplex is $C^1$ near an interior fixed point satisfying their condition (C1) when the second smallest modulus $\nu$ of the eigenvalues of the Jacobian there exceeds one (their Corollary 4.8). For competitive Lotka–Volterra ODEs, Zeeman and Zeeman relate the position of the carrying simplex relative to its tangent hyperplane at an interior equilibrium to the global dynamics, Tineo and Baigent show that planar carrying simplices are convex, concave or straight, and Baigent gives three-species examples whose curvature changes sign.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines $C^1$ maps of the Kolmogorov form above on $[0, \infty)^n$, conditions (A1) to (A3), and the carrying simplex through properties (H1) to (H5) of the source's Definition 2.1 (its existence is Lemma 5.1, taken as a cited input), together with the predicate `IsC1HypersurfaceNear S p`. The open problem is the proposition `∀ n ≥ 2, ∀ T satisfying (A1)–(A3), ∀ p ∈ S T ∩ interior, IsC1HypersurfaceNear (S T) p`, or its negation by an explicit map.

## Sources

- J. Mierczyński, L. Niu and A. Ruiz-Herrera, *Linearization and invariant manifolds on the carrying simplex for competitive maps*, Journal of Differential Equations 267 (2019), 7385–7410, <https://doi.org/10.1016/j.jde.2019.08.001>; locators (Section 1, Definition 2.1, Corollary 4.8, Section 5 with Lemma 5.1) follows arXiv:1902.08914v2 <https://arxiv.org/abs/1902.08914v2>.
- J. Jiang and L. Niu, *On the equivalent classification of three-dimensional competitive Leslie/Gower models via the boundary dynamics on the carrying simplex*, Journal of Mathematical Biology 74 (2017), 1223–1261, cited in the posing source as the origin of its Lemma 5.1. <https://doi.org/10.1007/s00285-016-1052-y>
- M. W. Hirsch, *Systems of differential equations which are competitive or cooperative: III. Competing species*, Nonlinearity 1 (1988), 51–71. <https://doi.org/10.1088/0951-7715/1/1/003>
- J. Jiang, J. Mierczyński and Y. Wang, *Smoothness of the carrying simplex for discrete-time competitive dynamical systems: a characterization of neat embedding*, Journal of Differential Equations 246 (2009), 1623–1672. <https://doi.org/10.1016/j.jde.2008.10.008>
- J. Mierczyński, *The C1 property of carrying simplices for a class of competitive systems of ODEs*, Journal of Differential Equations 111 (1994), 385–409. <https://doi.org/10.1006/jdeq.1994.1087>
- J. Mierczyński, *The C1 property of convex carrying simplices for three-dimensional competitive maps*, Journal of Difference Equations and Applications 24 (2018), 1199–1209. <https://doi.org/10.1080/10236198.2018.1428964>
- J. Mierczyński, *The property of convex carrying simplices for competitive maps*, Ergodic Theory and Dynamical Systems 40 (2020), 1335–1350. <https://doi.org/10.1017/etds.2018.85>
- E. C. Zeeman and M. L. Zeeman, *From local to global behavior in competitive Lotka–Volterra systems*, Transactions of the American Mathematical Society 355 (2003), 713–734. <https://doi.org/10.1090/s0002-9947-02-03103-3>
- A. Tineo, *On the convexity of the carrying simplex of planar Lotka–Volterra competitive systems*, Applied Mathematics and Computation 123 (2001), 93–108. <https://doi.org/10.1016/s0096-3003(00)00063-1>
- S. Baigent, *Geometry of carrying simplices of 3-species competitive Lotka–Volterra systems*, Nonlinearity 26 (2013), 1001–1029. <https://doi.org/10.1088/0951-7715/26/4/1001>
