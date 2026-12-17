# Edmonds' submodular function minimization duality theorem

The minimum value of any submodular function $f$ with $f(\emptyset) = 0$ equals the maximum of the sum of negative coordinates $x^-(E) = \sum_{e \in E} \min(x_e, 0)$ over the base polyhedron $B(f)$, with an integral dual maximizer whenever $f$ is integer-valued.

Let $E$ be a finite set and let $f : 2^E \to \mathbb{R}$ be submodular with $f(\emptyset) = 0$. For $x \in \mathbb{R}^E$, define its negative part $x^- \in \mathbb{R}_{\le 0}^E$ by $x^-(e) = \min(x_e, 0)$ and write $x^-(E) = \sum_{e \in E} \min(x_e, 0)$. Then

$$
\min_{S \subseteq E} f(S) = \max_{x \in B(f)} x^-(E) = \max \bigl\{ y(E) : y \in P(f),\; y \le 0 \bigr\}.
$$

Moreover, if $f$ is integer-valued, then the maximum over $B(f)$ is attained by an integral vector $x^* \in B(f) \cap \mathbb{Z}^E$.

## Proof idea

Bilmes (Lecture 17, frames 12–14) obtains the maximum over nonpositive $y\in P(f)$ by setting the upper bound on $y$ to zero in the rank formula (17.1). For the base formula, the argument minimises the Lovász extension over the unit cube. At $w\in[0,1]^E$ the extension equals $\max_{x\in B(f)}w^\top x$. Bilinear minimax interchanges the two extrema, and for fixed $x$ the minimum of $w^\top x$ over the cube is $x^-(E)$.

For nonempty $E$, the integral maximiser is the additional conclusion of Iwata, Fleischer and Fujishige’s Lemma 2.2. If $E$ is empty, the only vector is the empty integral vector and all three optima are zero.

## Depends on

- [Polymatroids and submodular base polyhedra](../matroid-polytopes-and-polymatroids/polymatroid-and-base-polyhedron.md)

## Proof depends on

- [Lovász's convexity characterization of submodularity](lovasz-extension-convexity-theorem.md)
- [Edmonds' polymatroid greedy theorem](../matroid-polytopes-and-polymatroids/edmonds-polymatroid-greedy-theorem.md)
- [Edmonds' polymatroid intersection theorem](../matroid-polytopes-and-polymatroids/edmonds-polymatroid-intersection-theorem.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- Jeff Bilmes, [*Submodular Functions, Optimization, and Applications to Machine Learning*, Lecture 17](https://people.ece.uw.edu/bilmes/classes/ee596b_spring_2016/lecture17_print.pdf), University of Washington, 25 May 2016. Corollary 17.4.2 and Theorem 17.4.3 (frames 12–13) give the two maxima in the displayed identity; equations (17.9)–(17.15) give the Lovász-extension argument.
- Satoru Iwata, Lisa Fleischer and Satoru Fujishige, [*A Combinatorial, Strongly Polynomial-Time Algorithm for Minimizing Submodular Functions*, arXiv:math/0004089v1](https://arxiv.org/pdf/math/0004089v1), §2, pp. 4–5, Lemma 2.2: for a nonempty finite ground set, the base formula has an integral maximiser when $f$ is integer-valued. Journal version: *Journal of the ACM* 48 (2001), pp. 761–777.
- Historical citation: J. Edmonds, “Submodular functions, matroids, and certain polyhedra”, in *Combinatorial Structures and Their Applications*, Gordon and Breach, 1970, pp. 69–87; reprinted in *Combinatorial Optimization — Eureka, You Shrink!*, LNCS 2570, Springer, 2003, pp. 11–26 (not read; unverified).
