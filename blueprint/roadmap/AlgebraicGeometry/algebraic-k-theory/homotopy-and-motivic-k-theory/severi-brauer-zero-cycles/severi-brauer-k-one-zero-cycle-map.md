# The Severi–Brauer zero-cycle map to $K_1$

Let $D$ be a central simple $F$-algebra of degree $r$, $X=\operatorname{SB}(D)$ its left-ideal variety, and $J$ its tautological bundle. The map $\rho_1:A_0(X,K_1)\to K_1(D)$ is induced by tensoring with $J$ and taking global sections on the acyclic coherent-sheaf category. On a closed point $x$ with residue field $E=F(x)$, it sends $[x,a]$ by the Morita isomorphism $K_1(E)\cong K_1(D\otimes_F E)$ and then by transfer to $K_1(D)$. If $D$ is a division algebra and $[E:F]=r$, the map on this point is the map induced by an embedding of $E$ as a maximal subfield of $D$.

## Construction

Use the coherent sheaves $G$ for which $H^i(X,J\otimes G)=0$ for $i>0$. Their inclusion computes $G$-theory by resolution; $G\mapsto H^0(X,J\otimes G)$ is exact into left $D$-modules on this subcategory. Compose its map on $K$-groups with the coniveau zero-cycle map. At a closed point the projection formula identifies the functor with $M\mapsto J(x)\otimes_E M$, followed by restriction of scalars along $D\to D\otimes_F E$; the first functor is the Morita equivalence and the second gives transfer.

## Depends on

- [The Severi–Brauer variety of a central simple algebra](severi-brauer-variety.md)
- [The Severi–Brauer tautological bundle](severi-brauer-tautological-bundle.md)
- [$K_1$ zero-cycles](k-one-zero-cycle-group.md)

## Sources

- Merkurjev–Suslin, “The group of $K_1$-zero-cycles on Severi-Brauer varieties,” *Nova Journal of Algebra and Geometry* 1, no. 3 (1992), 297–315 — [journal scan](https://www.math.ucla.edu/~merkurev/papers/blue_paper.pdf), § 2, pp. 302–304: the exact functor into left modules, the closed-point diagram, and the division-algebra case at a point of degree $r$.
