# Berkovich $k$-analytic space

A Berkovich $k$-analytic space is a locally Hausdorff topological space equipped with a quasi-net of compact subsets carrying a compatible atlas of $k$-affinoid algebras, inducing a $G$-topology and structure sheaf.

Let $(k, |\cdot|)$ be a complete non-Archimedean valued field. A family $\tau$ of subsets of a locally Hausdorff topological space $X$ is a **quasi-net** if every point $x \in X$ admits a neighborhood of the form $V_1 \cup \cdots \cup V_m$ with $V_i \in \tau$ and $x \in V_i$, and a **net** if in addition every $U, V \in \tau$ has $U \cap V$ covered by a quasi-net of elements of $\tau|_{U \cap V}$.

A **$k$-affinoid atlas** $\mathcal{A}$ on $(X, \tau)$ assigns to each $V \in \tau$ a $k$-affinoid algebra $\mathcal{A}_V$ with a homeomorphism $V \xrightarrow{\sim} \mathcal{M}(\mathcal{A}_V)$, and to each inclusion $W \subseteq V$ in $\tau$ a bounded homomorphism $\mathcal{A}_V \to \mathcal{A}_W$ identifying $W$ as an affinoid domain of $V$, subject to cocycle compatibility. A **Berkovich $k$-analytic space** is a triple $(X, \mathcal{A}, \tau)$ up to maximal-atlas equivalence (a space is **strictly $k$-analytic** if all $\mathcal{A}_V$ are strictly $k$-affinoid, and **good** if every point admits an affinoid neighborhood).

By Tate acyclicity, the affinoid domains form a basis for a Grothendieck topology $X_G$ on which $V \mapsto \mathcal{A}_V$ extends uniquely to a sheaf of local rings $\mathcal{O}_{X_G}$, and its restriction to the underlying topology yields a locally ringed space $(X, \mathcal{O}_X)$ when $X$ is good.

## Depends on

- [$k$-affinoid algebra and Berkovich affinoid space](k-affinoid-algebra-and-strictly-affinoid-spectrum.md)
- [Affinoid domains and rational subdomains](affinoid-domains-and-rational-subdomains.md)
- [Tate's acyclicity theorem](tate-acyclicity-theorem.md)

## Proof depends on

None.

## Sources

- Vladimir G. Berkovich, *Étale cohomology for non-Archimedean analytic spaces*, Publications Mathématiques de l'IHÉS 78 (1993), 5–161 ([doi:10.1007/BF02712916](https://doi.org/10.1007/BF02712916)), Section 1.2, pp. 18–24.
- Michael Temkin, *Introduction to Berkovich Analytic Spaces*, in *Berkovich Spaces and Applications*, Lecture Notes in Mathematics 2119, Springer, 2015, pp. 3–66 ([doi:10.1007/978-3-319-11029-5_1](https://doi.org/10.1007/978-3-319-11029-5_1)), Section 4.1, pp. 29–34.
