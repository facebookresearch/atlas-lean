# Basis theorem for Schubert classes

Let $0 \le k \le n$ and let $\mathrm{Gr}(n, k)$ be the Grassmannian of $k$-dimensional subspaces of $\mathbb{C}^n$, a smooth complex projective variety of dimension $k(n - k)$. A *complete flag* $F_\bullet$ in $\mathbb{C}^n$ is a chain of subspaces $0 = F_0 \subset F_1 \subset \dots \subset F_n = \mathbb{C}^n$ with $\dim F_i = i$. Let $\lambda = (\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_k \ge 0)$ be a partition with $\lambda_1 \le n - k$, that is, one whose Young diagram fits in a rectangle with $k$ rows and $n - k$ columns, and write $|\lambda| = \lambda_1 + \dots + \lambda_k$. The *Schubert variety* of $\lambda$ with respect to $F_\bullet$ is

$$\Omega_\lambda(F_\bullet) = \{\, V \in \mathrm{Gr}(n, k) : \dim (V \cap F_{n - k + i - \lambda_i}) \ge i \ \text{for } 1 \le i \le k \,\}.$$

It is a closed subvariety of $\mathrm{Gr}(n, k)$ of dimension $k(n - k) - |\lambda|$. Two complete flags $F_\bullet$ and $E_\bullet$ are *transverse* when $\dim (F_i \cap E_j) = \max(0, i + j - n)$ for all $i$ and $j$.

**Theorem.**

1. The class $\sigma_\lambda = [\Omega_\lambda(F_\bullet)] \in H^{2|\lambda|}(\mathrm{Gr}(n, k); \mathbb{Z})$ does not depend on the flag $F_\bullet$, and the classes $\sigma_\lambda$, for the partitions $\lambda$ that fit in the rectangle, form a basis of the abelian group $H^*(\mathrm{Gr}(n, k); \mathbb{Z})$.
2. If $F_\bullet$ and $E_\bullet$ are transverse flags, then $\sigma_\lambda \cdot \sigma_\mu = [\Omega_\lambda(F_\bullet) \cap \Omega_\mu(E_\bullet)]$.
3. (Duality.) Let $|\lambda| + |\mu| = k(n - k)$ and let $F_\bullet$ and $E_\bullet$ be transverse. Then $\Omega_\lambda(F_\bullet) \cap \Omega_\mu(E_\bullet)$ is a single point if $\lambda_i + \mu_{k + 1 - i} = n - k$ for all $i$, and it is empty otherwise.

Here $[Z] \in H^{2c}(X; \mathbb{Z})$ is the cohomology class of a closed subvariety $Z$ of codimension $c$ in a smooth projective variety $X$, the Poincaré dual of its fundamental class. By parts 1 and 3 the class of a point is $\sigma_\rho$ for the full rectangle $\rho = (n - k, \dots, n - k)$, and the coefficient of $\sigma_\rho$ in a product of Schubert classes of total degree $2k(n - k)$ is the number of points in which the corresponding Schubert varieties meet when their flags are chosen in a suitable dense open set of tuples of flags.

The same statements hold in the Chow ring of $\mathrm{Gr}(n, k)$, in which the classes are those of subvarieties up to rational equivalence; for the Grassmannian it is isomorphic to the cohomology ring.

## Expansion

This page is still to be broken down. A good expansion has definition pages for the Grassmannian as a projective variety through the Plücker embedding, for complete flags and Schubert cells and varieties, and for the cohomology class of a subvariety; a statement page for the decomposition of the Grassmannian into Schubert cells, which gives the basis; and separate statement pages for the product of classes for transverse flags and for the duality theorem.

## Sources

- M. Gillespie, *Variations on a theme of Schubert calculus*, in *Recent Trends in Algebraic Combinatorics*, Association for Women in Mathematics Series 16, Springer, 2019, pp. 115–158: Definitions 3.1 and 3.9 (Grassmannian, Schubert varieties, dimension), Definition 4.1 with the lines after it (transverse flags), Theorem 4.6 (duality), Theorem 4.13 (basis and products) and Theorem 4.28 (counting points); Section 4.4 for the Chow ring (numbering read in arXiv:1804.08164v3).
- W. Fulton, *Young Tableaux*, London Mathematical Society Student Texts 35, Cambridge University Press, 1997; Gillespie refers to its Section 9.4 for the proofs.
- S. L. Kleiman and D. Laksov, *Schubert calculus*, Amer. Math. Monthly 79 (1972), 1061–1082.
