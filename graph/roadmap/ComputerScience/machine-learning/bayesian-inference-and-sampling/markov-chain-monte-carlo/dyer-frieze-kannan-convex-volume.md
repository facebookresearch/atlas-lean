# Dyer–Frieze–Kannan theorem: randomized polynomial-time volume approximation of convex bodies

While any deterministic polynomial-query membership-oracle algorithm for the volume of a convex body in $\mathbb{R}^n$ incurs an exponential approximation ratio (Bárány and Füredi, 1987), a randomized Markov-chain algorithm approximates the volume of any well-guaranteed convex body in $\mathbb{R}^n$ to relative error $1 \pm \varepsilon$ in polynomial time.

**Theorem (Dyer, Frieze, and Kannan, 1991).** Let $K \subset \mathbb{R}^n$ be a convex body accessed via a weak membership oracle and containing and contained in concentric Euclidean balls $r B_2^n \subseteq K \subseteq R B_2^n$ ($0 < r \le R$). For every $\varepsilon, \delta \in (0, 1)$, there exists a randomized algorithm that outputs a value $\tilde{V}$ satisfying

$$
(1 - \varepsilon) \operatorname{vol}_n(K) \le \tilde{V} \le (1 + \varepsilon) \operatorname{vol}_n(K)
$$

with probability at least $1 - \delta$, using a number of membership oracle queries and arithmetic operations polynomial in $n$, $\varepsilon^{-1}$, $\log(\delta^{-1})$, and $\log(R/r)$.

## Depends on

- [Well-described polyhedra, centered convex bodies and the strong and weak oracle problems](../../../../GraphTheory/graph-invariants-and-labelings/theta-sandwich-and-perfect-graph-optimization/well-described-polyhedra-and-oracle-problems.md)
- [Uniform distribution on a convex body](../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-law.md)

## Proof depends on

- [Cheeger's inequality, hard direction](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/conductance-and-cheeger-s-inequality/exists-threshold-cut-le-sqrt.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

Formalize the Dyer–Frieze–Kannan pipeline (JACM 38(1), 1991, Sections 1–4 and Remark 2): (1) using the Grötschel–Lovász–Schrijver shallow-cut ellipsoid rounding (§1.1), compute an affine transformation placing $K$ in a *well-rounded ball sandwich* $B_2^n \subseteq K \subseteq \sqrt{n}(n + 1) B_2^n$ (not an isotropy guarantee); (2) express $\operatorname{vol}(K) / \operatorname{vol}(B_2^n)$ as a telescoping product $\prod_{i=0}^{m-1} \operatorname{vol}(K_{i+1}) / \operatorname{vol}(K_i)$ over $m = O(n \log n)$ nested intersections $K_i = K \cap 2^{i/n} B_2^n$ with consecutive volume ratios bounded in $[1, 2]$; and (3) estimate each ratio by sampling almost-uniformly from the grid cubes weakly intersecting a smoothed enlargement $K_{i+1}(\alpha)$ via the lazy technical grid walk (§2), proving polynomial conductance (§4) via the Bérard–Besson–Gallot / Lévy–Gromov Riemannian isoperimetric inequality and Sinclair–Jerrum / Cheeger mixing bounds ([Cheeger's inequality, hard direction](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/conductance-and-cheeger-s-inequality/exists-threshold-cut-le-sqrt.md)).

## Sources

- M. Dyer, A. Frieze, and R. Kannan, "A random polynomial-time algorithm for approximating the volume of convex bodies", *Journal of the ACM* 38(1) (1991), 1–17, Sections 1–4 and Remark 2 (conference version: *STOC 1989*, 375–381).
- I. Bárány and Z. Füredi, "Computing the volume is difficult", *Discrete & Computational Geometry* 2(4) (1987), 319–326.
