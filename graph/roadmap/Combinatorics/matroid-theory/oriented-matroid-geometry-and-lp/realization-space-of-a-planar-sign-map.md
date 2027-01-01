# Realization space of a planar sign map

A planar point configuration realizes a sign map on triples if every triple of its points has the orientation the map prescribes; the realization space relative to a positively oriented basis triple is the set of realizations that place the basis at $(0, 0)$, $(1, 0)$ and $(0, 1)$.

Let $X = \{1, \dots, n\}$ with $n \ge 1$, and let $\chi \colon X^3 \to \{-1, 0, +1\}$ be a map. A point configuration $P = (p_1, \dots, p_n) \in (\mathbb{R}^2)^n$, with $p_a = (x_a, y_a)$, has the sign map

$$
\chi^P(a, b, c) = \operatorname{sgn} \det \begin{pmatrix} 1 & x_a & y_a \\ 1 & x_b & y_b \\ 1 & x_c & y_c \end{pmatrix} \qquad (a, b, c \in X),
$$

which records for every triple of points whether it is oriented one way or the other, or collinear; the source calls $\chi^P$ the chirotope of $P$. When all points of $P$ are collinear, $\chi^P$ is identically zero, so it violates axiom (B0) of [chirotopes](../oriented-matroid-axioms-and-duality/chirotope-and-grassmann-plucker-axioms.md) and is not a chirotope of rank 3 in that page's sense. The configuration $P$ is a **realization** of $\chi$ if $\chi^P = \chi$, and $\chi$ is **non-realizable** if it has no realization. A map $\chi$ is **alternating** if it satisfies axiom (B1) of [chirotopes](../oriented-matroid-axioms-and-duality/chirotope-and-grassmann-plucker-axioms.md): permuting the arguments multiplies its value by the sign of the permutation, and it vanishes when two arguments coincide. A triple $(i, j, k) \in X^3$ is a **basis** of $\chi$ if $\chi(i, j, k) \neq 0$.

If $\chi(i, j, k) = +1$, so that $\chi$ is not identically zero, the **realization space** of $\chi$ relative to $(i, j, k)$ is

$$
\mathcal{R}(\chi, (i, j, k)) = \{P \in (\mathbb{R}^2)^n : \chi^P = \chi,\ p_i = (0, 0),\ p_j = (1, 0),\ p_k = (0, 1)\},
$$

a subset of $\mathbb{R}^{2n}$. In particular, it is empty when $\chi$ is non-realizable.

## Remarks

The source's claims beyond the statement above. The source calls an alternating sign map a chirotope when it also satisfies the Grassmann–Plücker relations, says that these relations hold for the sign map of every point configuration, and states that all sign maps in its arguments are chirotopes (Richter-Gebert 1995, §2.1, p. 3); the axioms on the linked chirotope page also require a nonzero value (B0). The realization space of a chirotope is a primary semialgebraic set (Richter-Gebert 1995, §2.2, p. 4). The source works only with two-dimensional affine point configurations (Richter-Gebert 1995, §2.1, p. 3).

Other pages state related notions. [Chirotope and Grassmann–Plücker axioms](../oriented-matroid-axioms-and-duality/chirotope-and-grassmann-plucker-axioms.md) gives the full axioms of a chirotope, and [Realizable oriented matroids, hyperplane arrangements, and realization spaces](realizable-oriented-matroids-and-hyperplane-arrangements.md) defines realizability and realization spaces of vector configurations with a different normalization.

## Depends on

- [Chirotope and Grassmann–Plücker axioms](../oriented-matroid-axioms-and-duality/chirotope-and-grassmann-plucker-axioms.md)

## Proof depends on

None.

## Sources

- Jürgen Richter-Gebert, "Mnëv's universality theorem revisited", *Séminaire Lotharingien de Combinatoire* 34 (1995), Article B34h, §2.1, Definition 2.1, p. 3, <https://www.mat.univie.ac.at/~slc/s/s34berlin.html>.
