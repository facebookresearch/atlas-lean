# Error estimate for the weakly penalized elasticity problem

Let $\Omega \subset \mathbb{R}^d$, $d \ge 1$, be a bounded Lipschitz domain with boundary $\Gamma$. Let $X_0 = \{ u \in [H^1(\Omega)]^d : u = 0 \text{ on } \Gamma \}$,
with norm $\lVert \cdot \rVert_1$ and $L^2(\Omega)$ norm $\lVert \cdot \rVert$. Write $D(u)$ for the symmetric gradient of $u$.

The linear elasticity tensor $\mathbb{E}$ is assumed symmetric positive definite, with constants $0 < \alpha \le \gamma$ such that
for all $v, w \in X_0$

$$\alpha \lVert v \rVert_1^2 \le \int_\Omega \mathbb{E} D v : D v \, dV, \qquad \int_\Omega \mathbb{E} D v : D w \, dV \le \gamma \lVert v \rVert_1 \lVert w \rVert_1 .$$

Fix a bulk modulus $k > 0$ and a load $f \in [L^2(\Omega)]^d$.

**Continuous problem.** The **weakly penalized problem** seeks $u_k \in X_0$ such that

$$\int_\Omega \mathbb{E} D u_k : D w \, dV + \int_\Omega k \, (\nabla \cdot u_k) \, \nabla \cdot w \, dV = \int_\Omega f \cdot w \, dV \qquad \text{for all } w \in X_0 .$$

**Discrete problem.** Let $X_0^h \subset X_0$ be a conforming finite-dimensional space, $S \subseteq L^2(\Omega)$ a closed subspace,
and $\pi^h$ the $L^2$-orthogonal projection onto $S$. With the same $k$, the discrete problem seeks $u^h \in X_0^h$ such
that

$$\int_\Omega \mathbb{E} D u^h : D w^h \, dV + \int_\Omega k \, \pi^h(\nabla \cdot u^h) \, \nabla \cdot w^h \, dV = \int_\Omega f \cdot w^h \, dV \qquad \text{for all } w^h \in X_0^h .$$

Both problems have unique solutions. The left-hand sides are symmetric, bounded and coercive bilinear forms: on the
discrete side, $\int k \, \pi^h(\nabla \cdot u) \, \nabla \cdot w = \int k \, \pi^h(\nabla \cdot u) \, \pi^h(\nabla \cdot w)$ since $\pi^h$ is an
orthogonal projection. Each problem is therefore an instance of the
[abstract Poisson problem](../../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/exists-unique-weak-solution.md),
with the space normed by its form and $D$ the identity.

**Decompositions.** Split $X_0 = X_{0,\mathrm{div}} \oplus (X_{0,\mathrm{div}})^\perp$, where $X_{0,\mathrm{div}}$ is the subspace of
divergence-free fields, and write $u_k = u_k^* + \tfrac{1}{k} u_k^\perp$ with $u_k^* \in X_{0,\mathrm{div}}$ and
$u_k^\perp \in (X_{0,\mathrm{div}})^\perp$. Split
$X_0^h = X_{0,\mathrm{div}}^h \oplus (X_{0,\mathrm{div}}^h)^\perp$ in the same way, with the discrete projected null space

$$X_{0,\mathrm{div}}^h = \{ v^h \in X_0^h : \pi^h(\nabla \cdot v^h) = 0 \}.$$

**Error estimate.** There is a constant $C > 0$, depending only on $\alpha$, $\gamma$ and $d$, such that

$$\lVert u_k - u^h \rVert_1 \le C \inf_{\substack{y^h \in X_{0,\mathrm{div}}^h \\ z^h \in (X_{0,\mathrm{div}}^h)^\perp}} \Bigl( \lVert \pi^h(\nabla \cdot u_k^\perp) - \nabla \cdot u_k^\perp \rVert + \lVert u_k^* - y^h \rVert_1 + \Bigl( \frac{1}{k} + 1 \Bigr) \lVert u_k^\perp - z^h \rVert_1 \Bigr).$$

For the penalty method, $S = L^2(\Omega)$ and $\pi^h$ is the identity. The first term then vanishes, and the null
space is the restrictive $\{ v^h \in X_0^h : \nabla \cdot v^h = 0 \}$. Choosing $S$ as a discrete pressure space gives
the perturbed Lagrangian method.

## Depends on

## Proof depends on

- [Existence and uniqueness of weak solutions of the abstract Poisson problem](../../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/exists-unique-weak-solution.md), for the unique solvability of both problems

## Sources

- M. Hadjicharalambous, J. Lee, N. P. Smith and D. A. Nordsletten, "A displacement-based finite element formulation for incompressible and nearly-incompressible cardiac mechanics", *Computer Methods in Applied Mechanics and Engineering* 274 (2014), 213–236, <https://doi.org/10.1016/j.cma.2014.02.009>. Read in the open-access published version in PubMed Central (PMC4026127, MathML), Appendix B:
    - the continuous problem (B.1), in which the projection $\pi$ onto $L^2(\Omega)$ acts as the identity, as that appendix states;
    - the coercivity and continuity (B.2), and the decomposition (B.3);
    - the discrete problem (B.4)–(B.7);
    - Lemma 1, first estimate (B.8), with $k = k_h$, and its proof (B.10)–(B.15), which gives $C$ in terms of $\alpha$, $\gamma$ and $d$;
    - Corollary 2 (B.21).

    The complements are written as orthogonal complements without naming the inner product; the proof uses only the decompositions. The proof's constant is printed as $\max\{d/\alpha, (\gamma + \alpha)/\alpha\}$, while the step before it carries $\sqrt{d}$. Either way $C$ depends only on $\alpha$, $\gamma$ and $d$, which is all this page states. The lemma's second estimate (B.9), for a discrete modulus $k_h \ne k$, rests on a bound cited from another paper and is not stated here. The paper's cardiac-mechanics results are numerical and are not stated.
