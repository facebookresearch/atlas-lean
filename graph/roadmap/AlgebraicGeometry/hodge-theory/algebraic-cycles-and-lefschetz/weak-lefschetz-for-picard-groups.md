# Lefschetz hyperplane theorem for Picard groups

For a smooth ample divisor $Y$ on a smooth complex projective variety $X$ of dimension $n$, the restriction map $\mathrm{Pic}(X) \to \mathrm{Pic}(Y)$ is injective with torsion-free cokernel when $n = 3$ and an isomorphism when $n \ge 4$.

Let $X$ be a smooth connected complex projective variety of complex dimension $n \ge 3$, and let $i : Y \hookrightarrow X$ be a smooth divisor representing an ample line bundle on $X$. Compare the exponential sheaf sequences on $X$ and $Y$ via the restriction morphism $i^*$:

$$0 \to H^1(X, \mathbb{Z}) \to H^1(X, \mathcal{O}_X) \to \mathrm{Pic}(X) \xrightarrow{c_1} \mathrm{Hdg}^2(X, \mathbb{Z}) \to 0.$$

By the Lefschetz hyperplane theorem, $i^* : H^k(X, \mathbb{Z}) \to H^k(Y, \mathbb{Z})$ is an isomorphism of Hodge structures for $k = 1$ (since $1 < n - 1$ for $n \ge 3$), hence also induces an isomorphism $H^1(X, \mathcal{O}_X) \xrightarrow{\sim} H^1(Y, \mathcal{O}_Y)$ and therefore $\mathrm{Pic}^0(X) \xrightarrow{\sim} \mathrm{Pic}^0(Y)$. In degree $k = 2$:

1. For $n = 3$, $i^* : H^2(X, \mathbb{Z}) \to H^2(Y, \mathbb{Z})$ is injective with torsion-free cokernel and is a morphism of Hodge structures; thus $i^* : \mathrm{NS}(X) \to \mathrm{NS}(Y)$ and $i^* : \mathrm{Pic}(X) \to \mathrm{Pic}(Y)$ are injective with torsion-free cokernel (note that $\rho(Y)$ can strictly exceed $\rho(X)$, as for quadric and cubic surfaces in $\mathbb{CP}^3$).
2. For $n \ge 4$, $2 < n - 1$, so $i^* : H^2(X, \mathbb{Z}) \to H^2(Y, \mathbb{Z})$ is an isomorphism of Hodge structures, inducing isomorphisms $\mathrm{NS}(X) \xrightarrow{\sim} \mathrm{NS}(Y)$ and

$$i^* : \mathrm{Pic}(X) \xrightarrow{\;\sim\;} \mathrm{Pic}(Y).$$

In particular, every smooth hypersurface $Y \subset \mathbb{CP}^n$ with $n \ge 4$ satisfies $\mathrm{Pic}(Y) = \mathbb{Z} \cdot [\mathcal{O}_Y(1)]$.

## Depends on

- [Lefschetz hyperplane theorem](lefschetz-hyperplane-theorem.md)
- [Lefschetz $(1,1)$ theorem](lefschetz-one-one-theorem.md)
- [Exponential sheaf sequence and the first Chern class](exponential-sheaf-sequence-and-first-chern-class.md)

## Proof depends on

- [Lefschetz hyperplane theorem](lefschetz-hyperplane-theorem.md)
- [Lefschetz $(1,1)$ theorem](lefschetz-one-one-theorem.md)
- [Exponential sheaf sequence and the first Chern class](exponential-sheaf-sequence-and-first-chern-class.md)

## Sources

- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, II*](https://doi.org/10.1017/CBO9780511615177), Cambridge Studies in Advanced Mathematics 77, Cambridge University Press, 2003, §1.2, Corollary 1.28.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 1, §2, pp. 156–164.
- R. Hartshorne, [*Ample Subvarieties of Algebraic Varieties*](https://doi.org/10.1007/BFb0067839), Lecture Notes in Mathematics 156, Springer, 1970, Ch. IV, Corollary 3.2.
