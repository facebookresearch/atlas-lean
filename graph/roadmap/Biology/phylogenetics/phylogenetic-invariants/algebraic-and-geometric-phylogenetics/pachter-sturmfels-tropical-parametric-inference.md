# Pachter-Sturmfels tropical geometry and polytope propagation for parametric inference

For statistical models with polynomial parametrization, such as hidden Markov models and alignment models, maximum a posteriori inference is the tropicalization of the marginal likelihood, and all parameter-dependent optimal explanations are read off the Newton polytope.

Let $f_\sigma(\theta)=\sum_{h}\prod_i\theta_i^{a_i(h,\sigma)}$ be the marginal probability of observation $\sigma$ in a model with parameters $\theta\in\mathbb R_{>0}^d$, summing over hidden explanations $h$ with exponent vectors $a(h,\sigma)\in\mathbb Z_{\ge0}^d$. Put $w=-\log\theta$ and let $\mathrm{NP}(f_\sigma)$ be the Newton polytope of $f_\sigma$.

**Theorem (Pachter–Sturmfels, 2004).** Under the hypotheses above, the score of a most likely explanation is the tropical polynomial obtained from $f_\sigma$; for $w$ in the interior of the normal cone of a vertex $a$ of $\mathrm{NP}(f_\sigma)$, the optimal explanations are exactly those with exponent vector $a$, while for $w$ on lower-dimensional cones the optimal exponent vectors are the exponent vectors of explanations lying on a face of $\mathrm{NP}(f_\sigma)$:

$$
-\log\max_{h}\prod_i\theta_i^{a_i(h,\sigma)}=\min_{h}\ \langle a(h,\sigma),w\rangle ,\qquad \Big\{a(h,\sigma):\ h\in\operatorname*{arg\,min}_h\langle a(h,\sigma),w\rangle\Big\}=\mathrm{NP}(f_\sigma)^{w}\cap\{a(h,\sigma)\},
$$

where $\mathrm{NP}(f_\sigma)^{w}$ is the face minimizing $\langle\cdot,w\rangle$; several explanations may share one exponent vector, and at ties non-vertex exponents can be optimal. The polytope is computed by polytope propagation, replacing sums by convex hulls of unions and products by Minkowski sums; for a fixed number $d$ of parameters and exponents bounded by a polynomial in the size of the recursion, this runs in polynomial time.

## Depends on

- [Newton polytope of a Laurent polynomial](../../../../AlgebraicGeometry/nonarchimedean-geometry/tropical-geometry/newton-polytope.md)

## Proof depends on

- [Newton polytope of a Laurent polynomial](../../../../AlgebraicGeometry/nonarchimedean-geometry/tropical-geometry/newton-polytope.md)
- [Duality between tropical hypersurfaces and regular Newton subdivisions](../../../../AlgebraicGeometry/nonarchimedean-geometry/tropical-geometry/duality-of-tropical-hypersurfaces-and-newton-subdivisions.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Marginal probabilities as polynomials and the tropical semiring.
2. Newton polytopes of likelihood polynomials and normal fans as parameter regions.
3. Polytope propagation algorithm and bounds on the number of vertices.

## Sources

- [L. Pachter and B. Sturmfels, *Tropical geometry of statistical models*, Proceedings of the National Academy of Sciences (2004)](https://doi.org/10.1073/pnas.0406010101)
- [L. Pachter and B. Sturmfels, *Parametric inference for biological sequence analysis*, Proceedings of the National Academy of Sciences (2004)](https://doi.org/10.1073/pnas.0406011101)
