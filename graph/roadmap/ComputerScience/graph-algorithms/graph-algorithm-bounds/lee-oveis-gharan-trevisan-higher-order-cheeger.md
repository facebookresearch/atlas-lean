# Lee–Oveis Gharan–Trevisan higher-order Cheeger inequality

The higher-order Cheeger inequality of Lee, Oveis Gharan and Trevisan relates the $k$-th smallest eigenvalue of the normalized Laplacian to the best way of finding $k$ disjoint sets of small conductance, with a polynomial-time spectral algorithm producing the sets.

**Theorem (Lee, Oveis Gharan and Trevisan, 2014).** Let $G = (V, E, w)$ be a finite undirected graph with positive edge weights and no isolated vertices, let $d(v) = \sum_{u} w(uv)$, $\operatorname{vol}(S) = \sum_{v \in S} d(v)$, and for nonempty $S \subseteq V$ let $\phi_G(S) = w(E(S, V \setminus S)) / \operatorname{vol}(S)$. Let $0 = \lambda_1 \le \lambda_2 \le \dots \le \lambda_n \le 2$ be the eigenvalues of the normalized Laplacian $I - D^{-1/2} W D^{-1/2}$, and for $1 \le k \le n$ let

$$
\rho_G(k) = \min \big\{ \max_{1 \le i \le k} \phi_G(S_i) : S_1, \dots, S_k \subseteq V \text{ nonempty and pairwise disjoint} \big\}.
$$

Then there is an absolute constant $C$ such that, for every such $G$ and every $k \in \{1, \dots, n\}$,

$$
\frac{\lambda_k}{2} \le \rho_G(k) \le C\, k^{2} \sqrt{\lambda_k},
$$

and disjoint nonempty sets $S_1, \dots, S_k$ with $\max_i \phi_G(S_i) \le C k^2 \sqrt{\lambda_k}$ can be computed in time polynomial in the size of $G$.

## Expansion

The lower bound follows from the Courant–Fischer characterization applied to the indicator vectors of the $k$ disjoint sets. For the upper bound, the first $k$ eigenvectors define a spectral embedding $F \colon V \to \mathbb{R}^{k}$ whose Rayleigh quotient is at most $\lambda_k$. The proof normalizes the embedding radially and shows that the resulting points are spread out: no small ball contains much of the total mass. A random partition of $\mathbb{R}^{k}$ (or of the sphere) into pieces of small diameter, combined with a smooth localization of $F$ to each piece, yields $k$ disjointly supported vectors each with Rayleigh quotient $O(k^4 \lambda_k)$, and Cheeger's sweep-cut rounding turns each into a set of conductance $O(k^2 \sqrt{\lambda_k})$.

The main formal ingredients are the spreading lemma for the radial projection, the random-partition localization lemma, and the sweep-cut rounding of a single vector.

Key unstated prerequisites needed before this node is ready for formalization:

- The Courant–Fischer min-max characterization of normalized Laplacian eigenvalues.
- Cheeger's sweep-cut lemma: a vector with Rayleigh quotient $R$ yields a level set of conductance at most $\sqrt{2R}$.
- Spreading of the radially projected spectral embedding: bounded mass in every ball of small radius.
- Random padded partitions of $\mathbb{R}^{k}$ and the localization lemma producing disjointly supported test vectors.

## Depends on

- [Volume of a vertex set](../../../GraphTheory/algebraic-graph-theory/part-02/conductance-and-cheeger-s-inequality/volume.md)

## Proof depends on

- [Volume of a vertex set](../../../GraphTheory/algebraic-graph-theory/part-02/conductance-and-cheeger-s-inequality/volume.md)
- [Cheeger's inequality, hard direction](../../../GraphTheory/algebraic-graph-theory/part-02/conductance-and-cheeger-s-inequality/exists-threshold-cut-le-sqrt.md)

## Sources

- J. R. Lee, S. Oveis Gharan and L. Trevisan, "Multiway spectral partitioning and higher-order Cheeger inequalities", Journal of the ACM 61(6) (2014), Art. 37, 1–30, [https://doi.org/10.1145/2665063](https://doi.org/10.1145/2665063) (Theorem 1.1).
