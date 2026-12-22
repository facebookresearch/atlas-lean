# Coding an expanding two-branch interval survivor

Let $F:I\to I$ be $C^1$ on a real interval and let $I_0,I_1$ be two disjoint compact subintervals. Assume that $F(I_i)$ contains $I_0\cup I_1$ for each $i=0,1$, and that $1<\alpha\le |F'(x)|\le\beta$ on $I_0\cup I_1$. The forward survivor $K$ is a Cantor set: a nonempty compact subset of $\mathbb R$ with no isolated points and no interval of positive length. Its binary itinerary map $h$ is a homeomorphism onto $\{0,1\}^{\mathbb N_0}$, with the product topology, and satisfies

$$
h(F(x))=\sigma(h(x)),\qquad (\sigma s)_j=s_{j+1}.
$$

## Depends on

- [Perfect sets of real numbers](../../../../Analysis/real-functions/continuity-and-functional-equations/smooth-functions-and-analytic-functions-on-perfe/is-perfect-set.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Binary itinerary on a two-branch interval survivor](two-branch-survivor-and-binary-itinerary.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)
- [The Cantor space $\{0,1\}^{\mathbb{N}}$](../../../topological-symbolic-dynamics/orbit-equivalence-of-cantor-minimal-systems/cantor-space.md)
- [The one-sided left shift](../../../ergodic-theory/mixing/shift.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): in a fixed compact branch interval the nested nonempty closed itinerary intervals have nonempty intersection, by applying the finite-subcover property to their complements.

## Expansion

- Prove that $F|_{I_i}:I_i\to F(I_i)$ is invertible for each $i\in\{0,1\}$ (stated without proof in Teschl, 2012, Section 11.7, Theorem 11.23).
- Define the inverse-branch cylinders $I_{s_0,\ldots,s_n}$ for $n\in\mathbb N_0$ and $s_0,\ldots,s_n\in\{0,1\}$ recursively from the given intervals $I_0,I_1$ by $I_{i,s_0,\ldots,s_n}=g_i(I_{s_0,\ldots,s_n})$, where $g_i:F(I_i)\to I_i$ is the inverse of $F|_{I_i}$ for $i\in\{0,1\}$ (Teschl, 2012, Section 11.7, Theorem 11.23).
- Prove that for each $s\in\{0,1\}^{\mathbb N_0}$ the cylinders $I_{s_0,\ldots,s_n}$ form a nested sequence of nonempty compact intervals (stated without proof in Teschl, 2012, Section 11.7, Theorem 11.23).
- Prove that for each $s\in\{0,1\}^{\mathbb N_0}$ the lengths $|I_{s_0,\ldots,s_n}|$ tend to zero as $n\to\infty$ (stated without proof in Teschl, 2012, Section 11.7, proof of Theorem 11.23).
- Prove that every nested sequence of nonempty closed subintervals of a fixed compact interval has nonempty intersection (used without proof in Teschl, 2012, Section 11.4, p. 301).
- Prove that for every $s\in\{0,1\}^{\mathbb N_0}$ the intersection $\bigcap_{n\in\mathbb N_0}I_{s_0,\ldots,s_n}$ contains exactly one point (Teschl, 2012, Section 11.4, (11.26)).
- Prove that for $x\in K$, $n\in\mathbb N_0$ and $s_0,\ldots,s_n\in\{0,1\}$, membership $x\in I_{s_0,\ldots,s_n}$ is equivalent to $h(x)_j=s_j$ for every $0\le j\le n$ (Teschl, 2012, Section 11.4, (11.26)).
- Prove that for each $x\in K$ and $n\in\mathbb N_0$ there is $\delta>0$ such that $h(y)_j=h(x)_j$ for every $y\in K$ with $|x-y|<\delta$ and every $0\le j\le n$ (Teschl, 2012, Section 11.4, p. 301, before Theorem 11.5).
- Prove that for every $\varepsilon>0$ there is $n\in\mathbb N_0$ such that any $x,y\in K$ with $h(x)_j=h(y)_j$ for $0\le j\le n$ satisfy $|x-y|<\varepsilon$ (Teschl, 2012, Section 11.4, p. 301, before Theorem 11.5).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=323), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.7, pp. 312–313, Theorem 11.23, symbolic conclusion after (11.58)–(11.59) and the inverse-branch proof; §11.5, p. 303, (11.29).
