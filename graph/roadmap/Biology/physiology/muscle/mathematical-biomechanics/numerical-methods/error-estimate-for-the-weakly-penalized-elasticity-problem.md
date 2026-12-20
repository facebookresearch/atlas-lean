# Error estimate for the weakly penalized elasticity problem

Let $\Omega \subset \mathbb{R}^d$ be a bounded Lipschitz domain. Let
$X_0 = [H^1_0(\Omega)]^d$, the displacement fields vanishing on the boundary, with the norm $\lVert \cdot \rVert_1$ and the
inner product of $[H^1(\Omega)]^d$; write $\lVert \cdot \rVert$ for the $L^2(\Omega)$ norm and $D(u) = \tfrac{1}{2} (\nabla u + (\nabla u)^{\mathrm{T}})$
for the symmetric gradient. The elasticity tensor $\mathbb{E}$ is symmetric positive definite, with constants
$0 < \alpha \le \gamma$ such that for all $v, w \in X_0$

$$\alpha \lVert v \rVert_1^2 \le \int_\Omega \mathbb{E} D v : D v \, dV, \qquad \int_\Omega \mathbb{E} D v : D w \, dV \le \gamma \lVert v \rVert_1 \lVert w \rVert_1 .$$

Fix a bulk modulus $k > 0$ and a load $f \in [L^2(\Omega)]^d$.

**Continuous problem.** The **weakly penalized problem** seeks $u_k \in X_0$ such that

$$\int_\Omega \mathbb{E} D u_k : D w \, dV + \int_\Omega k \, (\nabla \cdot u_k) \, \nabla \cdot w \, dV = \int_\Omega f \cdot w \, dV \qquad \text{for all } w \in X_0 .$$

By the coercivity and continuity bounds, it has exactly one solution. Let $X_{0,\mathrm{div}} \subset X_0$ be the subspace of
divergence-free fields and $(X_{0,\mathrm{div}})^\perp$ its orthogonal complement in $X_0$, and write
$u_k = u_k^* + \tfrac{1}{k} u_k^\perp$ with $u_k^* \in X_{0,\mathrm{div}}$ and $u_k^\perp \in (X_{0,\mathrm{div}})^\perp$.

**Discrete problem.** Let $h > 0$ index a family of discretizations. For each $h$, let $X_0^h \subset X_0$ be a
finite-dimensional subspace, $S^h \subseteq L^2(\Omega)$ a closed subspace and $\pi^h$ the $L^2$-orthogonal projection onto $S^h$. With the same modulus $k$,
the discrete problem seeks $u^h \in X_0^h$ such that

$$\int_\Omega \mathbb{E} D u^h : D w^h \, dV + \int_\Omega k \, \pi^h(\nabla \cdot u^h) \, \nabla \cdot w^h \, dV = \int_\Omega f \cdot w^h \, dV \qquad \text{for all } w^h \in X_0^h ,$$

and it also has exactly one solution. Let $X_{0,\mathrm{div}}^h = \{ v^h \in X_0^h : \pi^h(\nabla \cdot v^h) = 0 \}$, the discrete
projected null space, and $(X_{0,\mathrm{div}}^h)^\perp$ its orthogonal complement in $X_0^h$.

**Error estimate.** There is a constant $C > 0$, independent of $h$, such that for every $h$

$$\lVert u_k - u^h \rVert_1 \le C \inf_{\substack{y^h \in X_{0,\mathrm{div}}^h \\ z^h \in (X_{0,\mathrm{div}}^h)^\perp}} \Bigl( \lVert \pi^h(\nabla \cdot u_k^\perp) - \nabla \cdot u_k^\perp \rVert + \lVert u_k^* - y^h \rVert_1 + \Bigl( \frac{1}{k} + 1 \Bigr) \lVert u_k^\perp - z^h \rVert_1 \Bigr).$$

For the penalty method, $S^h = L^2(\Omega)$ for every $h$; then the bound holds without the first term, with
$X_{0,\mathrm{div}}^h = \{ v^h \in X_0^h : \nabla \cdot v^h = 0 \}$, a space that can be quite restrictive. A discrete pressure
space as $S^h$ gives the perturbed Lagrangian method.

## Expansion

Statement prerequisites:

- [Bounded Lipschitz domain](../../../../../Analysis/partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md), for the domain $\Omega$
- [Sobolev space $H^1(U)$](../../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md), for $H^1(\Omega)$ and its norm
- [Sobolev space $H^1_0(U)$](../../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md), for the space $X_0$

Proof prerequisites:

- [Existence and uniqueness of weak solutions of the abstract Poisson problem](../../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/exists-unique-weak-solution.md), the Lax–Milgram argument for the unique solvability of both problems

## Sources

- M. Hadjicharalambous, J. Lee, N. P. Smith and D. A. Nordsletten, "A displacement-based finite element formulation for incompressible and nearly-incompressible cardiac mechanics", *Computer Methods in Applied Mechanics and Engineering* 274 (2014), 213–236, <https://doi.org/10.1016/j.cma.2014.02.009>, cited from the open-access published version (PubMed Central, PMC4026127), Appendix B:
    - the continuous problem (B.1), in which the projection onto $L^2(\Omega)$ acts as the identity, the bounds (B.2), unique solvability by the Lax–Milgram lemma, and the decomposition (B.3);
    - the discrete problem (B.4)–(B.7) and its unique solvability;
    - Lemma 1, estimate (B.8), for $k = k_h$, with $C > 0$ independent of $h$;
    - the correspondence of $(S, k_h)$ with the penalty and perturbed Lagrangian methods, and Corollary 2, (B.21).

    The source writes the domain and the boundary condition without regularity assumptions; the bounded Lipschitz domain, the choice of $[H^1_0(\Omega)]^d$ for the fields vanishing on the boundary, the $[H^1(\Omega)]^d$ inner product for the orthogonal complements, the closedness of $S^h$, the finite dimension of $X_0^h$ and the superscript $h$ on $S^h$ are this page's. The source writes $S$ for the range of $\pi_h$ and takes a discrete pressure space $W_h$ for it in the perturbed Lagrangian case; the superscript marks that this space may change with $h$. The lemma's second estimate (B.9), for a discrete modulus $k_h \ne k$, and the paper's numerical results are not stated.
