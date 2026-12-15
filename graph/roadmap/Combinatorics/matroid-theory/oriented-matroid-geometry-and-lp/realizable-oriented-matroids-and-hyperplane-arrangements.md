# Realizable oriented matroids, hyperplane arrangements, and realization spaces

A finite oriented matroid is realizable if its chirotope records the signs of maximal minors of a real vector configuration, equivalently the face sign vectors of a central oriented hyperplane arrangement; its realization space parametrizes all such real matrices up to positive linear equivalence.

Let $E$ be a finite set of cardinality $n$ and let $r$ be an integer with $0 \le r \le n$. A rank-$r$ oriented matroid $M$ on $E$ with [chirotope](../oriented-matroid-axioms-and-duality/chirotope-and-grassmann-plucker-axioms.md) $\{\chi, -\chi\}$ is **realizable** (or **representable over $\mathbb{R}$**) if there exists a family of vectors $V = (v_e)_{e \in E}$ spanning $\mathbb{R}^r$ such that, after possibly replacing $\chi$ by $-\chi$,

$$
\chi(x_1, \dots, x_r) = \operatorname{sgn}\det(v_{x_1}, \dots, v_{x_r}) \qquad \text{for all } x_1, \dots, x_r \in E.
$$

Equivalently, for a loop-free configuration ($v_e \neq 0$ for all $e \in E$), each vector $v_e$ defines an oriented central [hyperplane](../../partially-ordered-sets/m-bius-algebras-and-flag-vectors/is-hyperplane-arrangement.md) $H_e = \{\ell \in (\mathbb{R}^r)^* : \ell(v_e) = 0\}$ with open positive half-space $H_e^+ = \{\ell \in (\mathbb{R}^r)^* : \ell(v_e) > 0\}$ and negative half-space $H_e^- = \{\ell \in (\mathbb{R}^r)^* : \ell(v_e) < 0\}$. The [covectors](../oriented-matroid-axioms-and-duality/covector-and-tope-axioms.md) of $M$ are precisely the sign vectors

$$
\mathcal{L}(M) = \{(\operatorname{sgn} \ell(v_e))_{e \in E} : \ell \in (\mathbb{R}^r)^*\},
$$

which index the faces of the induced spherical cell decomposition of $S^{r-1} \subset (\mathbb{R}^r)^*$ (for $r \ge 1$), while the signed circuits of $M$ are the sign vectors of support-minimal nonzero linear dependences $\sum_{e \in E} \lambda_e v_e = 0$.

Fix an ordered basis $B = (b_1, \dots, b_r)$ of $M$ with $\chi(b_1, \dots, b_r) = +1$. The **realization space** $\mathcal{R}(M, B)$ is defined as the set of real $r \times n$ matrices $V = (v_e)_{e \in E} \in \mathbb{R}^{r \times n}$ whose $B$-submatrix equals $I_r$ and whose $r \times r$ minors satisfy

$$
\operatorname{sgn}\det(v_{x_1}, \dots, v_{x_r}) = \chi(x_1, \dots, x_r) \qquad \text{for all } x_1, \dots, x_r \in E.
$$

Because fixing $V_B = I_r$ mods out the free action of $\mathrm{GL}_r^+(\mathbb{R})$, $\mathcal{R}(M, B)$ is a primary basic semialgebraic subset of $\mathbb{R}^{r(n - r)}$ whose homeomorphism and stable-equivalence type is independent of the choice of basis $B$ (denoted $\mathcal{R}(M)$).

## Depends on

- [Chirotope and Grassmann–Plücker axioms](../oriented-matroid-axioms-and-duality/chirotope-and-grassmann-plucker-axioms.md)
- [Covector, vector, and tope axioms for oriented matroids](../oriented-matroid-axioms-and-duality/covector-and-tope-axioms.md)
- [Hyperplane arrangement](../../partially-ordered-sets/m-bius-algebras-and-flag-vectors/is-hyperplane-arrangement.md)

## Proof depends on

None.

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §§1.2, 2.1, and 8.1, <https://doi.org/10.1017/CBO9780511586507>.
- Günter M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995, Ch. 6–7, <https://doi.org/10.1007/978-1-4613-8431-1>.
