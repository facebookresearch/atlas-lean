# Weak and strong matroids over tracts

Given a Baker–Bowler tract $F = (G, N_G)$ and a nonempty finite set $E$, weak and strong $F$-matroids generalize linear subspaces, ordinary matroids, oriented matroids, and valuated matroids through modular-pair or modular-family $F$-circuit elimination, Grassmann–Plücker functions, and $F$-vectors.

Let $E$ be a nonempty finite set and let $F = (G, N_G)$ be a [tract](hyperfields-tracts-and-sign-hyperfield.md) equipped with an involution $x \mapsto \bar{x}$ preserving $N_G$ (by default the identity on $F$). For vectors $X, Y \in F^E$, the support is $\underline{X} = \{e \in E : X(e) \neq 0\}$, and **$F$-orthogonality** $X \perp Y$ holds if

$$
\sum_{e \in E} X(e)\,\overline{Y(e)} \in N_G \qquad (\text{as a sum in } \mathbb{N}[G]).
$$

**Weak $F$-matroids.** A subset $\mathcal{C} \subseteq F^E$ is the **$F$-circuit set of a weak $F$-matroid** $M$ on $E$ (generalizing the modular-pair circuit axioms of Delucchi 2011 and Anderson–Delucchi 2012) if it satisfies:

- **(C0)** $0 \notin \mathcal{C}$.
- **(C1)** $X \in \mathcal{C}$ and $\alpha \in G \implies \alpha \cdot X \in \mathcal{C}$.
- **(C2)** $X, Y \in \mathcal{C}$ and $\underline{X} \subseteq \underline{Y} \implies X = \alpha \cdot Y$ for some $\alpha \in G$.
- **(C3)' Modular elimination:** whenever $X, Y \in \mathcal{C}$ form a modular pair (meaning $S = \underline{X} \cup \underline{Y}$ has nullity $2$, i.e., $r(S) = |S| - 2$ in the underlying matroid of supports) and $e \in E$ satisfies $X(e) = -Y(e) \neq 0$, there exists $Z \in \mathcal{C}$ with $Z(e) = 0$ and $X(f) + Y(f) - Z(f) \in N_G$ for every $f \in E$.

A **weak Grassmann–Plücker function** of rank $r$ on $E$ over $F$ is a nonzero alternating map $\varphi \colon E^r \to F$ whose nonzero $r$-subsets form the bases of a rank-$r$ [matroid](../representability-of-matroids/matroids-given-by-rank-functions.md) on $E$ and which satisfies Baker–Bowler's 3-term $F$-Plücker relation (GP3)' (Definition 3.20)

$$
\varphi(z, a, b)\,\varphi(z, c, d) - \varphi(z, a, c)\,\varphi(z, b, d) + \varphi(z, a, d)\,\varphi(z, b, c) \in N_G
$$

for all $z \in E^{r-2}$ and $a, b, c, d \in E$ (for $r \ge 2$; vacuous for $r \le 1$).

**Strong $F$-matroids.** A subset $\mathcal{C} \subseteq F^E$ is the **$F$-circuit set of a strong $F$-matroid** $M$ on $E$ if it satisfies (C0)–(C2) together with **strong modular elimination** (C3) over arbitrary modular families of $F$-circuits (Baker–Bowler 2019, §3.4). A **strong Grassmann–Plücker function** of rank $r$ over $F$ satisfies the full $(r + 1)$-term $F$-Plücker relations (for $r \ge 1$).

**$F$-vectors and perfect tracts.** For a strong $F$-matroid $M$ with $F$-circuits $\mathcal{C}$ and dual $F$-cocircuits $\mathcal{C}^*$, its **$F$-covector set** is $\mathcal{V}^*(M) := \mathcal{C}^\perp$ and its **$F$-vector set** is $\mathcal{V}(M) := (\mathcal{C}^*)^\perp$ (Anderson 2019). A tract $F$ is called **perfect** if $\mathcal{V}(M)^\perp = \mathcal{V}^*(M)$ for every strong $F$-matroid $M$ (Baker–Bowler 2019, §3.13; Anderson 2019, §4.1).

## Depends on

- [Hyperfields, tracts, and the sign hyperfield](hyperfields-tracts-and-sign-hyperfield.md)
- [Matroids](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Proof depends on

None.

## Sources

- Matthew Baker and Nathan Bowler, "Matroids over partial hyperstructures", *Advances in Mathematics* 343 (2019), 821–863, <https://doi.org/10.1016/j.aim.2018.12.004>; read as arXiv:1709.09707v2, §§3.1–3.10 and 3.13, <https://arxiv.org/abs/1709.09707v2>.
- Laura Anderson, "Vectors of matroids over tracts", *Journal of Combinatorial Theory, Series A* 161 (2019), 236–270, <https://doi.org/10.1016/j.jcta.2018.08.002>; read as arXiv:1607.04868v4, §§1.2, 2, and 4.1, <https://arxiv.org/abs/1607.04868v4>.
- Emanuele Delucchi, "Modular elimination in matroids and oriented matroids", *European Journal of Combinatorics* 32(3) (2011), 339–343, <https://doi.org/10.1016/j.ejc.2010.10.013>.
- Laura Anderson and Emanuele Delucchi, "Foundations for a Theory of Complex Matroids", *Discrete & Computational Geometry* 48(4) (2012), 807–846, <https://doi.org/10.1007/s00454-012-9458-9>.
