# Chosen-zero S-stage categories

Fix a category $\mathcal C$ with cofibrations and a chosen zero object $0$.
For $n\geq 0$, the **chosen-zero S-stage category** $S_n^{\mathrm{str}}(\mathcal C)$
is the full subcategory of $\operatorname{Fun}(\operatorname{Ar}[n],\mathcal C)$
on diagrams $A$ with $A_{ii}=0$ for every $i$ and the following property for
all $i\leq j\leq k$: the map $A_{ij}\to A_{ik}$ is a cofibration and the
square

$$
\begin{matrix}
A_{ij}&\longrightarrow&A_{ik}\\
\downarrow&&\downarrow\\
A_{jj}&\longrightarrow&A_{jk}
\end{matrix}
$$

is a pushout. Here $\operatorname{Ar}[n]$ is the interval category and the
arrows are the maps of the diagram. In the **zero-object diagonal stage
category** $S_n^z(\mathcal C)$ the same square condition holds, but each
$A_{ii}$ need only be a zero object. This is the finite-stage condition:
the universal property of the square is unchanged when $A_{jj}$ is
identified with $0$ by the unique isomorphism of zero objects. In both
categories the arrows are all natural transformations between those diagrams.
The distinguished zero stage in either category is the constant diagram at $0$.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [The interval category](../../../not-yet-classified/stable-infinity-sconstruction/interval-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, LNM 1126, Springer (1985), 318–419 — [§1.3, p. 328, chosen zero and cofiber squares](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [IV Definition 8.3, interval subquotients and diagonal convention](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
