# Conic closedness, base support, and triangle inequality for microsupport

For every $F \in D^b(\mathbf{k}_X)$ on a $C^\infty$ manifold $X$, the microsupport $\operatorname{SS}(F)$ is a closed $\mathbb{R}_{\ge 0}$-conic subset of $T^*X$ meeting the zero section in $\operatorname{supp}(F)$ and satisfying the triangle inequality on distinguished triangles.

Let $T^*_X X \subseteq T^*X$ denote the zero section (identified with $X$), and define the cohomological support of $F$ by

$$
\operatorname{supp}(F) = \overline{\bigcup_{j \in \mathbb{Z}} \operatorname{supp}(\mathcal{H}^j(F))}.
$$

**Theorem (Kashiwara–Schapira).** Let $F \in D^b(\mathbf{k}_X)$.

1. **Closed conic subset.** $\operatorname{SS}(F)$ is closed in $T^*X$ and $\mathbb{R}_{\ge 0}$-conic: $(x, \xi) \in \operatorname{SS}(F)$ implies $(x, t\xi) \in \operatorname{SS}(F)$ for all $t \ge 0$ (in particular, $\pi(\operatorname{SS}(F)) = \operatorname{SS}(F) \cap T^*_X X$).
2. **Zero-section intersection.**

$$
\operatorname{SS}(F) \cap T^*_X X = \operatorname{supp}(F).
$$

3. **Distinguished-triangle inclusion.** For every distinguished triangle $F' \to F \to F'' \xrightarrow{+1}$ in $D^b(\mathbf{k}_X)$,

$$
\operatorname{SS}(F) \subseteq \operatorname{SS}(F') \cup \operatorname{SS}(F''), \qquad \operatorname{SS}(F') \setminus \operatorname{SS}(F'') \subseteq \operatorname{SS}(F).
$$

Moreover, $\operatorname{SS}(F[k]) = \operatorname{SS}(F)$ for every shift $k \in \mathbb{Z}$.

## Depends on

- [Kashiwara–Schapira microsupport $\operatorname{SS}(F)$](kashiwara-schapira-microsupport.md)

## Proof depends on

- [Kashiwara–Schapira microsupport $\operatorname{SS}(F)$](kashiwara-schapira-microsupport.md)

## Sources

- Masaki Kashiwara and Pierre Schapira, *Sheaves on Manifolds*, Grundlehren der mathematischen Wissenschaften 292, Springer, 1990, Proposition 5.1.3, [DOI: 10.1007/978-3-662-02661-8](https://doi.org/10.1007/978-3-662-02661-8).
